import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s35321 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195229) (lf 8707773006888699510796) (lf 57349)) (node (lf 303139) (lf 1080943082922999824) (lf 7969885260326791331908) (lf 303139)) (node (lf 50033081294923) (lf 119858847760436) (lf 50033081294923) (lf 50033081294923)) (node (lf 7181262891) (lf 860290894329774122) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476770955) (lf 105564055535640) (lf 7748515297854340235284) (lf 11476770955)) (node (lf 131954281660560) (lf 1116998268757737496) (lf 131954281660560) (lf 131954281660560)) (node (lf 1071970524325265550) (lf 131954281152576) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 112434528969722038816768052) (lf 972892981051457618) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 12013707411) (lf 1080971125167358006) (lf 990899676335603748) (lf 12013707411)) (node (lf 135252682399894) (lf 109961632350236) (lf 135252682399894) (lf 135252682399894)) (node (lf 1108004270019068102) (lf 14630469716) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2023615) (lf 120952453382152) (lf 2023615) (lf 2023615))) (node (node (lf 18143888187405) (lf 16107462768) (lf 9002902914162754109482) (lf 18143888187405)) (node (lf 96718788228421268288241696) (lf 1117004865827602476) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 17181638816) (lf 972882532268441612) (lf 17181638816) (lf 17181638816)) (node (lf 3391789) (lf 666609714423037964) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1204363) (lf 3441009) (lf 882786895388770324) (lf 1204363)) (node (lf 10847144907794593103878) (lf 927827290380009496) (lf 9003002007648207601732) (lf 10847144907794593103878)) (node (lf 8634004080183119200394) (lf 7896107283534492270646) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13429720636300764741676) (lf 1062954527366152242) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 81000834017453136196747268) (lf 878304192388087836) (lf 9002983966861419020308) (lf 81000834017453136196747268)) (node (lf 133602810945683) (lf 113255335444504) (lf 133602810945683) (lf 133602810945683)) (node (lf 50033618231379) (lf 1080973869248577608) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130775) (lf 1099008059235991647) (lf 16712130775) (lf 16712130775))) (node (node (lf 83418980840616371656237074) (lf 1080971125838446656) (lf 846770192460890150) (lf 83418980840616371656237074)) (node (lf 32439015923739) (lf 136349911810076) (lf 32439015923739) (lf 32439015923739)) (node (lf 12691760790363645214744) (lf 12818571300) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3285391) (lf 891810587452260360) (lf 3285391) (lf 3285391))) (node (node (lf 88521223348365) (lf 7084252365015470014480) (lf 9002983983354093436978) (lf 88521223348365)) (node (lf 46734412161093) (lf 16107044908) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990887) (lf 909832138022010900) (lf 1990887) (lf 1990887)) (node (lf 3506491) (lf 891789696731217932) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630814725) (lf 3416479) (lf 6936741465019331723284) (lf 4630814725)) (node (lf 8633913991695749628042) (lf 360472) (lf 9003002018643323879512) (lf 8633913991695749628042)) (node (lf 5167947789) (lf 105565599039546) (lf 5167947789) (lf 5167947789)) (node (lf 16040943791) (lf 972882535489667132) (lf 16040943791) (lf 16040943791))) (node (node (lf 3154255887) (lf 109962102112300) (lf 909820588183601188) (lf 3154255887)) (node (lf 64325524299827) (lf 1117024657037197336) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327403610195) (lf 1080976068271833164) (lf 64327403610195) (lf 64327403610195)) (node (lf 13872528070710125068344) (lf 81366276538376) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 12282159251) (lf 13423370312) (lf 972885277557686310) (lf 12282159251)) (node (lf 35738222026781) (lf 864791188308672556) (lf 35738222026781) (lf 35738222026781)) (node (lf 138003542139083) (lf 12818251784) (lf 138003542139083) (lf 138003542139083)) (node (lf 3490065) (lf 909830483788398600) (lf 3490065) (lf 3490065))) (node (node (lf 270363) (lf 7379508356586416799760) (lf 945864778902454328) (lf 270363)) (node (lf 98531217821735768226848834) (lf 11677630510) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1941733) (lf 105015977410596) (lf 1941733) (lf 1941733)) (node (lf 3162439) (lf 7305676342096147333132) (lf 3162439) (lf 3162439)))) (node (node (node (lf 40133852274697) (lf 900827137522073616) (lf 909808493555810324) (lf 40133852274697)) (node (lf 11142328850567594852366) (lf 900819985864507416) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 130306960629901) (lf 927847081992372288) (lf 130306960629901) (lf 130306960629901)) (node (lf 8255332435) (lf 1062957277017636932) (lf 8255332435) (lf 8255332435))) (node (node (lf 1140973577) (lf 11678277678) (lf 118753161838628) (lf 1140973577)) (node (lf 134702322573461) (lf 7084369465202851627036) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327672045589) (lf 13825114190) (lf 64327672045589) (lf 64327672045589)) (node (lf 1130536563082215610) (lf 97859890610184) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 1269787) (lf 117660831105108) (lf 909820588183715882) (lf 1269787)) (node (lf 105565801365660) (lf 105558753935404) (lf 105565801365660) (lf 105565801365660)) (node (lf 1567303803253391388) (lf 134148203995144) (lf 1567303803253391388) (lf 1567303803253391388)) (node (lf 3473695) (lf 1098987168514752520) (lf 3473695) (lf 3473695))) (node (node (lf 1237135) (lf 7600959357463881646096) (lf 1099008059235991608) (lf 1237135)) (node (lf 4899528773) (lf 8855301945472603127860) (lf 4899528773) (lf 4899528773)) (node (lf 2040039) (lf 105015306240038) (lf 2040039) (lf 2040039)) (node (lf 3162451) (lf 990868890009927692) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 155655) (lf 3342685) (lf 8707809035685718540300) (lf 155655)) (node (lf 1400995) (lf 9150548910053085855760) (lf 7748542345840383574084) (lf 1400995)) (node (lf 99740291233316286277107722) (lf 837769591886659638) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 15906726059) (lf 945860936517435434) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476885643) (lf 13086916632) (lf 9002893894868871446548) (lf 11476885643)) (node (lf 63225878454323) (lf 109956800512024) (lf 63225878454323) (lf 63225878454323)) (node (lf 7583948873) (lf 7896125307828606435400) (lf 7583948873) (lf 7583948873)) (node (lf 136355885498596) (lf 1062964968028889170) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 12013756563) (lf 900827140340645946) (lf 1062958370958917668) (lf 12013756563)) (node (lf 35737953558553) (lf 7896134290838605381660) (lf 35737953558553) (lf 35737953558553)) (node (lf 1108003719927611542) (lf 8855419057754612645974) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8658034801) (lf 846770192460890120) (lf 8658034801) (lf 8658034801))) (node (node (lf 51131384569869) (lf 702640708586242064) (lf 9003074050948594499626) (lf 51131384569869)) (node (lf 17248559293) (lf 1117005965339246636) (lf 17248559293) (lf 17248559293)) (node (lf 827459) (lf 1062926485121916940) (lf 827459) (lf 827459)) (node (lf 3506479) (lf 7453151215494289850380) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1597587) (lf 3178869) (lf 972858889278357524) (lf 1597587)) (node (lf 58827831894059) (lf 10469212184) (lf 8707836089169320017990) (lf 58827831894059)) (node (lf 5167996997) (lf 9150503894947532996662) (lf 5167996997) (lf 5167996997)) (node (lf 131957302051020) (lf 107758515421240) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 112710479093899) (lf 981891931620196380) (lf 3758407716) (lf 112710479093899)) (node (lf 6863008549520194945170) (lf 1117005965339246616) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 102158438020455122562727954) (lf 9150548940839411433544) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577781975) (lf 765688905285599240) (lf 16577781975) (lf 16577781975))) (node (node (lf 99516339626131) (lf 918844286085726280) (lf 1098976173398310950) (lf 99516339626131)) (node (lf 103916399648923) (lf 95663149137964) (lf 103916399648923) (lf 103916399648923)) (node (lf 16711885001) (lf 115461539487826) (lf 16711885001) (lf 16711885001)) (node (lf 3350935) (lf 1098976173398310920) (lf 3350935) (lf 3350935))) (node (node (lf 121506840682637) (lf 85771570872336) (lf 909830483788398648) (lf 121506840682637)) (node (lf 97926090784102505085681668) (lf 7084369475098456277038) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1925315) (lf 972882532805312532) (lf 1925315) (lf 1925315)) (node (lf 3408193) (lf 1098955282677268492) (lf 3408193) (lf 3408193)))) (node (node (node (lf 107762072780933) (lf 3441023) (lf 8707628896098669903892) (lf 107762072780933)) (node (lf 33538124898317) (lf 11677319192) (lf 33538124898317) (lf 33538124898317)) (node (lf 59929625468997) (lf 12482936890) (lf 59929625468997) (lf 59929625468997)) (node (lf 8855513644349823500462) (lf 1098983325056270396) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9731956871) (lf 119859854393388) (lf 1098971775351734308) (lf 9731956871)) (node (lf 33538930286629) (lf 819740897712635932) (lf 33538930286629) (lf 33538930286629)) (node (lf 51132995624981) (lf 8855401037858544992332) (lf 51132995624981) (lf 51132995624981)) (node (lf 17249018101) (lf 81367618715656) (lf 17249018101) (lf 17249018101))) (node (node (lf 14429905047) (lf 963882481382768716) (lf 1098993765584617510) (lf 14429905047)) (node (lf 35738221977645) (lf 963870381587218476) (lf 35738221977645) (lf 35738221977645)) (node (lf 1126020867820241098) (lf 108858027065352) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3326229) (lf 1062952873400696840) (lf 3326229) (lf 3326229))) (node (node (lf 221199) (lf 7084369458605781860368) (lf 972888576092618808) (lf 221199)) (node (lf 118211393167559) (lf 7084369478396991160372) (lf 118211393167559) (lf 118211393167559)) (node (lf 15906676933) (lf 111063492804644) (lf 15906676933) (lf 15906676933)) (node (lf 3293511) (lf 9002776796880513089548) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9740205143286557491204) (lf 107212048072720) (lf 1062930883168108564) (lf 9740205143286557491204)) (node (lf 16040452239) (lf 963870381587218456) (lf 16040452239) (lf 16040452239)) (node (lf 1062970472097464460) (lf 9150512907644345892928) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16443662547) (lf 909835989198389318) (lf 16443662547) (lf 16443662547))) (node (node (lf 10035172900632860393480) (lf 1080962877555081268) (lf 882808885621522468) (lf 10035172900632860393480)) (node (lf 134152566751380) (lf 7379535384781250838556) (lf 134152566751380) (lf 134152566751380)) (node (lf 103366625961301253300994070) (lf 117661569302606) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1007727) (lf 108856349065224) (lf 1007727) (lf 1007727))) (node (node (lf 6107389979) (lf 136352529055828) (lf 1062942977796014122) (lf 6107389979)) (node (lf 532543) (lf 918844280247222316) (lf 532543) (lf 532543)) (node (lf 14832738461) (lf 76972189581324) (lf 14832738461) (lf 14832738461)) (node (lf 3195173) (lf 1098989367538040840) (lf 3195173) (lf 3195173))) (node (node (lf 1318945) (lf 7600977371862391160848) (lf 8117450201319434911804) (lf 1318945)) (node (lf 4899528713) (lf 900818887158333492) (lf 4899528713) (lf 4899528713)) (node (lf 2040037) (lf 107758515421222) (lf 2040037) (lf 2040037)) (node (lf 3293523) (lf 7969840193544191967244) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1138821) (lf 3309923) (lf 8707854071681992327180) (lf 1138821)) (node (lf 10773348923200854310916) (lf 9150666003643397701648) (lf 7969939303522319876164) (lf 10773348923200854310916)) (node (lf 113813212455051) (lf 7527136373262611120182) (lf 113813212455051) (lf 113813212455051)) (node (lf 16846250155) (lf 1098971775352168490) (lf 16846250155) (lf 16846250155))) (node (node (lf 15944059559947) (lf 131954482479128) (lf 8707773011286746021908) (lf 15944059559947)) (node (lf 92487031319406406334308386) (lf 1117002666804314136) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 5167980561) (lf 112163608428616) (lf 5167980561) (lf 5167980561)) (node (lf 134706416615604) (lf 990910671653404760) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1220629) (lf 1116994973108994106) (lf 972892974139195428) (lf 1220629)) (node (lf 66524816023605) (lf 113260167282716) (lf 66524816023605) (lf 66524816023605)) (node (lf 48934106603545) (lf 136353804124246) (lf 48934106603545) (lf 48934106603545)) (node (lf 17249018049) (lf 945849385739436040) (lf 17249018049) (lf 17249018049))) (node (node (lf 85837127663781805736280076) (lf 864770297587499024) (lf 1062947375842525234) (lf 85837127663781805736280076)) (node (lf 581699) (lf 131948912214060) (lf 581699) (lf 581699)) (node (lf 942115) (lf 105013292875796) (lf 942115) (lf 942115)) (node (lf 3277107) (lf 8707529812508821061644) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1409359877) (lf 3342709) (lf 81367618863124) (lf 1409359877)) (node (lf 90068884532267569981440010) (lf 105557411594264) (lf 9002983996548232970314) (lf 90068884532267569981440010)) (node (lf 51132458688581) (lf 117659958689846) (lf 51132458688581) (lf 51132458688581)) (node (lf 7584211047) (lf 120959097602104) (lf 7584211047) (lf 7584211047))) (node (node (lf 112710479093893) (lf 98966985670700) (lf 111055640772644) (lf 112710479093893)) (node (lf 8929061901273685835922) (lf 131948912214040) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 133605092909203) (lf 136352864600136) (lf 133605092909203) (lf 133605092909203)) (node (lf 2039929) (lf 882782497342062600) (lf 2039929) (lf 2039929))) (node (node (lf 98966516703378) (lf 109962102210632) (lf 120952453529638) (lf 98966516703378)) (node (lf 7010609527555859234970) (lf 864790088797028396) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 67626072694859) (lf 76972189384712) (lf 67626072694859) (lf 67626072694859)) (node (lf 3293449) (lf 111055640920072) (lf 3293449) (lf 3293449))) (node (node (lf 121508719730837) (lf 900799095143497744) (lf 1098981670956531768) (lf 121508719730837)) (node (lf 112713432342661) (lf 864786791604420654) (lf 112713432342661) (lf 112713432342661)) (node (lf 8929278100447367282850) (lf 1062954525352886292) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522881) (lf 882782497342275596) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4764852231) (lf 702640711203520528) (lf 7231925398996240449556) (lf 4764852231)) (node (lf 59927477723173) (lf 918833285130780696) (lf 59927477723173) (lf 59927477723173)) (node (lf 130305886871749) (lf 9150485886046581620800) (lf 130305886871749) (lf 130305886871749)) (node (lf 1974511) (lf 909834889686761540) (lf 1974511) (lf 1974511))) (node (node (lf 13892706443) (lf 136352529055788) (lf 891810587452260388) (lf 13892706443)) (node (lf 64325255864357) (lf 10469343260) (lf 64325255864357) (lf 64325255864357)) (node (lf 51133264076869) (lf 119860458373196) (lf 51133264076869) (lf 51133264076869)) (node (lf 1153058410315284696) (lf 909808493555515400) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 48929945329673) (lf 1117004868713644108) (lf 801734195918815274) (lf 48929945329673)) (node (lf 11658617006051033448476) (lf 900822184887795756) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 1126020317460381850) (lf 115455096930312) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3490073) (lf 945863679390810120) (lf 3490073) (lf 3490073))) (node (node (lf 86441664369572614215221262) (lf 102264245534736) (lf 972892974139195448) (lf 86441664369572614215221262)) (node (lf 118210990497927) (lf 9150404814656219037748) (lf 118210990497927) (lf 118210990497927)) (node (lf 6912794663) (lf 118760074313764) (lf 6912794663) (lf 6912794663)) (node (lf 3244363) (lf 8707664920497642422284) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1006739467) (lf 1080971122617221136) (lf 7453331363877431509012) (lf 1006739467)) (node (lf 1433745) (lf 864793387331960856) (lf 1433745) (lf 1433745)) (node (lf 131405532717255) (lf 1116998268757901376) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846315731) (lf 1062958370959122502) (lf 16846315731) (lf 16846315731))) (node (node (lf 1204243) (lf 837769597188259894) (lf 972880879511109668) (lf 1204243)) (node (lf 31339772796967) (lf 7527136358968959959068) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804250415315) (lf 131955220676686) (lf 135804250415315) (lf 135804250415315)) (node (lf 2105595) (lf 120952453365768) (lf 2105595) (lf 2105595))) (node (node (lf 14698127515) (lf 1080981571400237142) (lf 8707709972986590625834) (lf 14698127515)) (node (lf 1581247) (lf 981894675969933356) (lf 1581247) (lf 1581247)) (node (lf 778319) (lf 860290892316508172) (lf 778319) (lf 778319)) (node (lf 3326245) (lf 990910671452045320) (lf 3326245) (lf 3326245))) (node (node (lf 2214797329) (lf 112159850332176) (lf 7969939299124273365052) (lf 2214797329)) (node (lf 48933166948361) (lf 927840484922605620) (lf 48933166948361) (lf 48933166948361)) (node (lf 1974473) (lf 118760074313766) (lf 1974473) (lf 1974473)) (node (lf 3490135) (lf 7453367388276404027404) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1138823) (lf 3309933) (lf 765693303332306964) (lf 1138823)) (node (lf 56628540203047) (lf 810733698323546136) (lf 8117540277710028996676) (lf 56628540203047)) (node (lf 129206509461643) (lf 8855301946572114755638) (lf 129206509461643) (lf 129206509461643)) (node (lf 62129722662957) (lf 882803389875388466) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 42334217805837) (lf 1597464) (lf 8707809040083765051412) (lf 42334217805837)) (node (lf 100617462112403) (lf 963882476215304216) (lf 100617462112403) (lf 100617462112403)) (node (lf 1513252360850833424) (lf 9150512912042392404040) (lf 1513252360850833424) (lf 1513252360850833424)) (node (lf 8121147447) (lf 1098997064119607384) (lf 8121147447) (lf 8121147447))) (node (node (lf 46731190542357) (lf 918841539252813888) (lf 1062968266563715108) (lf 46731190542357)) (node (lf 11511308769138242404404) (lf 117658213859356) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 66526426865737) (lf 136355548954736) (lf 66526426865737) (lf 66526426865737)) (node (lf 3187075) (lf 1098971775351734280) (lf 3187075) (lf 3187075))) (node (node (lf 121506572230805) (lf 79170474541072) (lf 9002893911361545863218) (lf 121506572230805)) (node (lf 1630403) (lf 1117010363385823276) (lf 1630403) (lf 1630403)) (node (lf 1990885) (lf 105013293023252) (lf 1990885) (lf 1990885)) (node (lf 3522871) (lf 801717702841630732) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2483134469) (lf 3506553) (lf 972858889278373908) (lf 2483134469)) (node (lf 837765199679471754) (lf 5637505048) (lf 8707836095766389784658) (lf 837765199679471754)) (node (lf 51132458688525) (lf 136351656640566) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175194347) (lf 882810542942093372) (lf 16175194347) (lf 16175194347))) (node (node (lf 918820095555379338) (lf 100060054863916) (lf 93462246801444) (lf 918820095555379338)) (node (lf 31339638579221) (lf 1117010363385823256) (lf 31339638579221) (lf 31339638579221)) (node (lf 1089990970752647314) (lf 9150512914241415659596) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 13872528070710259515448) (lf 972854491231649800) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1237015) (lf 981894683016511560) (lf 1062952873400696870) (lf 1237015)) (node (lf 9224227823600260169882) (lf 963869282075574316) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 104576584825608357357895706) (lf 6375637000) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3244301) (lf 129749620293640) (lf 3244301) (lf 3244301))) (node (node (lf 8117414157133615939732) (lf 1116971880478507024) (lf 972885277557686328) (lf 8117414157133615939732)) (node (lf 1026930679425286276) (lf 109962840309806) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315693605) (lf 12818104356) (lf 7315693605) (lf 7315693605)) (node (lf 3227973) (lf 6567806579146423091212) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13355901063) (lf 878301992559493136) (lf 9002812830075578630164) (lf 13355901063)) (node (lf 11068532865973856059404) (lf 1116991671687872536) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 130305886871693) (lf 8043699256020504772672) (lf 130305886871693) (lf 130305886871693)) (node (lf 1990771) (lf 972885284470063172) (lf 1990771) (lf 1990771))) (node (node (lf 7600842263877932630150) (lf 878304193596047406) (lf 107756703383588) (lf 7600842263877932630150)) (node (lf 64325524299797) (lf 7379508363183486566428) (lf 64325524299797) (lf 64325524299797)) (node (lf 48933972254741) (lf 963883575726997582) (lf 48933972254741) (lf 48933972254741)) (node (lf 16846315707) (lf 1062930883167813640) (lf 16846315707) (lf 16846315707))) (node (node (lf 48932092846089) (lf 1080977173353726030) (lf 9002812842170206535722) (lf 48932092846089)) (node (lf 106115557138589) (lf 12482723884) (lf 106115557138589) (lf 106115557138589)) (node (lf 51132995575837) (lf 120952655151112) (lf 51132995575837) (lf 51132995575837)) (node (lf 3490077) (lf 945864778902454280) (lf 3490077) (lf 3490077))) (node (node (lf 1564833) (lf 8855301925681393827856) (lf 1062968266563715128) (lf 1564833)) (node (lf 8486430125394151096454) (lf 7379562419573154644020) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911047) (lf 129749620613156) (lf 16040911047) (lf 16040911047)) (node (lf 3211601) (lf 891789696731381772) (lf 3211601) (lf 3211601)))) (node (node (node (lf 5033287691) (lf 10939105304) (lf 8707709960891962720276) (lf 5033287691)) (node (lf 1581201) (lf 918839882200645656) (lf 1581201) (lf 1581201)) (node (lf 130855776895174) (lf 117660629778496) (lf 130855776895174) (lf 130855776895174)) (node (lf 2007157) (lf 990902975072010314) (lf 2007157) (lf 2007157))) (node (node (lf 3422740499) (lf 107214598209590) (lf 891820483057057828) (lf 3422740499)) (node (lf 135801968418967) (lf 7600959364060951412764) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804250415255) (lf 1117010363385823316) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056439) (lf 3758407688) (lf 2056439) (lf 2056439))) (node (node (lf 14698373275) (lf 1117012565295038554) (lf 8707746001783609655338) (lf 14698373275)) (node (lf 1581121) (lf 927853678659469356) (lf 1581121) (lf 1581121)) (node (lf 17181671640) (lf 891789698409218060) (lf 17181671640) (lf 17181671640)) (node (lf 3309863) (lf 1099008059235991560) (lf 3309863) (lf 3309863))) (node (node (lf 12953329821) (lf 9150512881256066826256) (lf 9002983988851651575868) (lf 12953329821)) (node (lf 14564270279) (lf 1080962874132299828) (lf 14564270279) (lf 14564270279)) (node (lf 7315742795) (lf 134153237332006) (lf 7315742795) (lf 7315742795)) (node (lf 3277145) (lf 8707745985290935238668) (lf 3277145) (lf 3277145)))))) (node (node (node (node (node (lf 90117) (lf 3244381) (lf 9002920912068589207564) (lf 90117)) (node (lf 319523) (lf 1116971880478834704) (lf 8117459212916736180292) (lf 319523)) (node (lf 99740291233317385855918146) (lf 131953475846196) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040960235) (lf 882810541734133802) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624254603) (lf 109964249595928) (lf 7969876226739257507860) (lf 13624254603)) (node (lf 1466419) (lf 12885426200) (lf 1466419) (lf 1466419)) (node (lf 5302231113) (lf 136352327729216) (lf 5302231113) (lf 5302231113)) (node (lf 13724904574675183108148) (lf 972892974609006674) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 14161191059) (lf 1116992774085738550) (lf 1062957271447273508) (lf 14161191059)) (node (lf 35737953558581) (lf 7600977378459460927516) (lf 35737953558581) (lf 35737953558581)) (node (lf 972895731106496662) (lf 1117024657037197396) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1958079) (lf 134148203528200) (lf 1958079) (lf 1958079))) (node (node (lf 33537050976269) (lf 16107724912) (lf 8707809052178392956970) (lf 33537050976269)) (node (lf 11806492703664705601568) (lf 13690830892) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 843877) (lf 972854491702034444) (lf 843877) (lf 843877)) (node (lf 3359023) (lf 6936642381429482881036) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1335435) (lf 3457393) (lf 891794094777729044) (lf 1335435)) (node (lf 10847144912192639614982) (lf 85767544340504) (lf 9003074065242245660740) (lf 10847144912192639614982)) (node (lf 8634058123378647646346) (lf 9150485880549023481910) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1080994218402152652) (lf 1098983324385181746) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 81000834017453136398098436) (lf 900827138327379996) (lf 9003001981259928535060) (lf 81000834017453136398098436)) (node (lf 102816619585683) (lf 963883575726948376) (lf 102816619585683) (lf 102816619585683)) (node (lf 102158438020456222141603906) (lf 1117002666804412488) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712130743) (lf 666609712007053320) (lf 16712130743) (lf 16712130743))) (node (node (lf 83418980840614172431630340) (lf 1116998271643877440) (lf 882798990016725030) (lf 83418980840614172431630340)) (node (lf 67623924949035) (lf 810743593928343596) (lf 67623924949035) (lf 67623924949035)) (node (lf 14564384969) (lf 105015306608690) (lf 14564384969) (lf 14564384969)) (node (lf 3293443) (lf 909824986230177800) (lf 3293443) (lf 3293443))) (node (node (lf 103914654638229) (lf 7600761199080276983824) (lf 9003001997752602951730) (lf 103914654638229)) (node (lf 55531042054213) (lf 16643981356) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892547) (lf 909808494965243924) (lf 1892547) (lf 1892547)) (node (lf 3277117) (lf 945832893064970252) (lf 3277117) (lf 3277117)))) (node (node (node (lf 10000375941) (lf 3359103) (lf 7231889370199221420052) (lf 10000375941)) (node (lf 33538124898341) (lf 819750793317302296) (lf 9003074076237361938520) (lf 33538124898341)) (node (lf 7315628109) (lf 109963645616186) (lf 7315628109) (lf 7315628109)) (node (lf 16040911055) (lf 990896933999181884) (lf 16040911055) (lf 16040911055))) (node (node (lf 5301739535) (lf 109964249595948) (lf 945849385739436068) (lf 5301739535)) (node (lf 29140480991253) (lf 16107044888) (lf 29140480991253) (lf 29140480991253)) (node (lf 48933972369429) (lf 1117004865827668044) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712130805) (lf 81366410756104) (lf 16712130805) (lf 16712130805))) (node (node (lf 14429642899) (lf 927853684363739212) (lf 1062957271447273510) (lf 14429642899)) (node (lf 33539064504365) (lf 900819985864507436) (lf 33539064504365) (lf 33539064504365)) (node (lf 121510733373595) (lf 105015977410568) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178773) (lf 945859281344233480) (lf 3178773) (lf 3178773))) (node (node (lf 270351) (lf 7600869285471334072336) (lf 972886377069330488) (lf 270351)) (node (lf 98530627489893313900199942) (lf 131953073193006) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2007269) (lf 107764957872164) (lf 2007269) (lf 2007269)) (node (lf 3211591) (lf 7748398199865981878284) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9739988966106397196292) (lf 918823943845543952) (lf 945837291111645204) (lf 9739988966106397196292)) (node (lf 11142328850567594819598) (lf 918834384642424856) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1062970472097464516) (lf 7896134310629814681664) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7718199347) (lf 1062957271447494724) (lf 7718199347) (lf 7718199347))) (node (node (lf 1140957193) (lf 13087653934) (lf 120952453529636) (lf 1140957193)) (node (lf 134702859460757) (lf 819740899725983772) (lf 134702859460757) (lf 134702859460757)) (node (lf 64327135043605) (lf 8043744299713359953998) (lf 64327135043605) (lf 64327135043605)) (node (lf 1056891) (lf 3758391304) (lf 1056891) (lf 1056891))) (node (node (lf 3959660571) (lf 119857706909780) (lf 945849385739550762) (lf 3959660571)) (node (lf 103916332548252) (lf 1080969471201902636) (lf 103916332548252) (lf 103916332548252)) (node (lf 14832853197) (lf 860268902083624972) (lf 14832853197) (lf 14832853197)) (node (lf 3490079) (lf 945866977925742600) (lf 3490079) (lf 3490079))) (node (node (lf 1564823) (lf 900799095949033488) (lf 7305793462074738245692) (lf 1564823)) (node (lf 48933166964805) (lf 9150449850652492824628) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892553) (lf 12818251814) (lf 1892553) (lf 1892553)) (node (lf 3195219) (lf 1062926485121597452) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 155659) (lf 3318163) (lf 9002956940865608237068) (lf 155659)) (node (lf 1466531) (lf 117657408552976) (lf 8117477227315245695044) (lf 1466531)) (node (lf 99740291233317385788735498) (lf 9150422830154240180278) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943819) (lf 972882534281707562) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624369291) (lf 117658683621400) (lf 7748524305053594992660) (lf 13624369291)) (node (lf 32439284424723) (lf 963880277192015896) (lf 32439284424723) (lf 32439284424723)) (node (lf 5302198289) (lf 8043699260418551283784) (lf 5302198289) (lf 5302198289)) (node (lf 1117027414004498612) (lf 1098993770618060882) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 14161240211) (lf 918841538850160698) (lf 1098987168514752548) (lf 14161240211)) (node (lf 66524816023607) (lf 8043708243428550230044) (lf 66524816023607) (lf 66524816023607)) (node (lf 1777753) (lf 9150566962934502342742) (lf 1777753) (lf 1777753)) (node (lf 8658034753) (lf 882798990016725000) (lf 8658034753) (lf 8658034753))) (node (node (lf 85835946946058649289785356) (lf 79167790186512) (lf 846774590507515954) (lf 85835946946058649289785356)) (node (lf 1153027620231151776) (lf 13825065004) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 876647) (lf 1098983321835044876) (lf 876647) (lf 876647)) (node (lf 3162419) (lf 7748299120674179547148) (lf 3162419) (lf 3162419)))) (node (node (node (lf 7158066364012550996100) (lf 3228021) (lf 990873288056274964) (lf 7158066364012550996100)) (node (lf 90068884532267570048622626) (lf 98959536521240) (lf 9003074066341757288518) (lf 90068884532267570048622626)) (node (lf 6241755211) (lf 112162400469046) (lf 6241755211) (lf 6241755211)) (node (lf 130307833233612) (lf 111063492804664) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 86321394720901) (lf 10940022812) (lf 103358119854116) (lf 86321394720901)) (node (lf 8929061901273753084066) (lf 13825064984) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 102158438020456222074355730) (lf 117661166649416) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577781943) (lf 801717702841434120) (lf 16577781943) (lf 16577781943))) (node (node (lf 99516339626117) (lf 918844288233209928) (lf 103358120001574) (lf 99516339626117)) (node (lf 138001394393267) (lf 11677319212) (lf 138001394393267) (lf 138001394393267)) (node (lf 136354006221000) (lf 129755190755423) (lf 136354006221000) (lf 136354006221000)) (node (lf 3178761) (lf 103358120001544) (lf 3178761) (lf 3178761))) (node (node (lf 121508719763613) (lf 810727101253910544) (lf 945859281344233528) (lf 121508719763613)) (node (lf 97926681079912863791333380) (lf 819750795330633774) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925283) (lf 972858889748545556) (lf 1925283) (lf 1925283)) (node (lf 3440961) (lf 765688905285812236) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1105927) (lf 3506559) (lf 9002776801278559600660) (lf 1105927)) (node (lf 59927477723179) (lf 819754091852234776) (lf 59927477723179) (lf 59927477723179)) (node (lf 51132458639373) (lf 131953878499386) (lf 51132458639373) (lf 51132458639373)) (node (lf 1974385) (lf 1098981670956818492) (lf 1974385) (lf 1974385))) (node (node (lf 11745239183) (lf 131952334995500) (lf 97860293378084) (lf 11745239183)) (node (lf 33538930286613) (lf 900805692213264412) (lf 33538930286613) (lf 33538930286613)) (node (lf 64327135158341) (lf 9150548943038434689100) (lf 64327135158341) (lf 64327135158341)) (node (lf 141303956283609) (lf 846758097832804360) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 963870385950048390) (lf 963882483530252364) (lf 1062968266563715110) (lf 963870385950048390)) (node (lf 35738221977629) (lf 1116992771199516716) (lf 35738221977629) (lf 35738221977629)) (node (lf 990912328639266970) (lf 111063492804616) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3375385) (lf 1098981670956531720) (lf 3375385) (lf 3375385))) (node (node (lf 778267) (lf 7527091316375616405520) (lf 990902974870536248) (lf 778267)) (node (lf 127007486189767) (lf 7379517383576880857140) (lf 127007486189767) (lf 127007486189767)) (node (lf 16443547845) (lf 111057050353700) (lf 16443547845) (lf 16443547845)) (node (lf 3342663) (lf 801717703244398604) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9740205143287027277830) (lf 963877532305375248) (lf 1098959680723943444) (lf 9740205143287027277830)) (node (lf 131403384971407) (lf 1080963973643681816) (lf 131403384971407) (lf 131403384971407)) (node (lf 1062970472097415308) (lf 113262583201856) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16443662515) (lf 945864779774967878) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731956877) (lf 12080930868) (lf 891816085010481188) (lf 9731956877)) (node (lf 1098981675319574676) (lf 9150422815860589019164) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 103367511432038939215151126) (lf 9150566958536455831630) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 974943) (lf 111055640756232) (lf 974943) (lf 974943))) (node (node (lf 10537361555) (lf 1335380) (lf 1098971775351849002) (lf 10537361555)) (node (lf 516155) (lf 927851479636181036) (lf 516155) (lf 516155)) (node (lf 121510666272924) (lf 105012756004876) (lf 121510666272924) (lf 121510666272924)) (node (lf 3227941) (lf 972892974139195400) (lf 3227941) (lf 3227941))) (node (node (lf 2214830105) (lf 918813494458548240) (lf 8707746011679214305340) (lf 2214830105)) (node (lf 48933166964745) (lf 8855337974269622157364) (lf 48933166964745) (lf 48933166964745)) (node (lf 1876169) (lf 108864469516326) (lf 1876169) (lf 1876169)) (node (lf 3342675) (lf 8707709956493916209164) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1204357) (lf 3342691) (lf 9003001976861882023948) (lf 1204357)) (node (lf 10773348927598900822020) (lf 131951059927056) (lf 8117513256112264724548) (lf 10773348927598900822020)) (node (lf 129207314784459) (lf 7600923349557583544374) (lf 129207314784459) (lf 129207314784459)) (node (lf 15772246187) (lf 105015306289202) (lf 15772246187) (lf 15772246187))) (node (node (lf 24740957921293) (lf 136350381572120) (lf 9002920916466635718676) (lf 24740957921293)) (node (lf 92487031301390908245950482) (lf 13422362648) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 7583932433) (lf 927851480038883400) (lf 7583932433) (lf 7583932433)) (node (lf 136355885383860) (lf 1062968272133914712) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 29138736029715) (lf 12483584058) (lf 990907372917112868) (lf 29138736029715)) (node (lf 66524279119897) (lf 1080949679992766492) (lf 66524279119897) (lf 66524279119897)) (node (lf 66526426882121) (lf 9150666044325327929434) (lf 66526426882121) (lf 66526426882121)) (node (lf 2105585) (lf 972870983906312200) (lf 2105585) (lf 2105585))) (node (node (lf 85837127663780156267462668) (lf 900799095143333904) (lf 1098976173398360114) (lf 85837127663780156267462668)) (node (lf 614467) (lf 136347495596076) (lf 614467) (lf 614467)) (node (lf 106994141370981130044981282) (lf 860280997248581652) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326259) (lf 9002677717688710758412) (lf 3326259) (lf 3326259)))) (node (node (node (lf 2483101701) (lf 3252619) (lf 846758097832951828) (lf 2483101701)) (node (lf 102816082649227) (lf 109955994976280) (lf 9003002010946742485066) (lf 102816082649227)) (node (lf 59928551710789) (lf 9150566945342316298294) (lf 59928551710789) (lf 59928551710789)) (node (lf 7584211023) (lf 129755190755384) (lf 7584211023) (lf 7584211023))) (node (node (lf 702640716170477700) (lf 98960543219756) (lf 129749620146212) (lf 702640716170477700)) (node (lf 1482805) (lf 136347495596056) (lf 1482805) (lf 1482805)) (node (lf 1089990970954113218) (lf 927853679062138956) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 66528440393785) (lf 891789696731021320) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 98966046916740) (lf 109964249694280) (lf 129749620293670) (lf 98966046916740)) (node (lf 9224227824150620029098) (lf 900818886352863276) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 50033349713947) (lf 105013292728328) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326217) (lf 115454224302088) (lf 3326217) (lf 3326217))) (node (node (lf 121508719730829) (lf 918813493921415184) (lf 891820483057057848) (lf 121508719730829)) (node (lf 1026932878649893058) (lf 9150449847353957941294) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1876069) (lf 1062930883168428052) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 891789696731234316) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764917767) (lf 89619861700624) (lf 7305712375291212873748) (lf 4764917767)) (node (lf 59926403915789) (lf 927840484519739416) (lf 59926403915789) (lf 59926403915789)) (node (lf 112713566560397) (lf 109964048269376) (lf 112713566560397) (lf 112713566560397)) (node (lf 17248952557) (lf 909834883244310596) (lf 17248952557) (lf 17248952557))) (node (node (lf 11745222791) (lf 1335340) (lf 1062947375842476068) (lf 11745222791)) (node (lf 64325255864341) (lf 6715425576528734748700) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327672078421) (lf 9150666036628746534988) (lf 64327672078421) (lf 64327672078421)) (node (lf 2056315) (lf 945837291111350280) (lf 2056315) (lf 2056315))) (node (node (lf 48932092846101) (lf 13691805772) (lf 6936777505910978658346) (lf 48932092846101)) (node (lf 106115557187765) (lf 102260219002924) (lf 106115557187765) (lf 106115557187765)) (node (lf 1810525) (lf 118760074313736) (lf 1810525) (lf 1810525)) (node (lf 3522841) (lf 972885277557686280) (lf 3522841) (lf 3522841))) (node (node (lf 1319067) (lf 7600923328666862616592) (lf 990907372917112888) (lf 1319067)) (node (lf 127008023109831) (lf 100067638165556) (lf 127008023109831) (lf 127008023109831)) (node (lf 1958119) (lf 120959097602084) (lf 1958119) (lf 1958119)) (node (lf 3260747) (lf 9002812825677532119052) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1812045835) (lf 10939924496) (lf 7748479269057321205780) (lf 1812045835)) (node (lf 1974447) (lf 1116994970222805016) (lf 1974447) (lf 1974447)) (node (lf 113813078204559) (lf 12885590080) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846315699) (lf 1098987168514957382) (lf 16846315699) (lf 16846315699))) (node (node (lf 1812111379) (lf 864791194952532022) (lf 990895278289027108) (lf 1812111379)) (node (lf 30239992635415) (lf 9150449837458353291292) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441748119) (lf 136353267253326) (lf 119311441748119) (lf 119311441748119)) (node (lf 2105591) (lf 129749620129800) (lf 2105591) (lf 2105591))) (node (node (lf 12550627475) (lf 1117010368419266646) (lf 7305793452179133595690) (lf 12550627475)) (node (lf 1564859) (lf 1080973869248479276) (lf 1564859) (lf 1564859)) (node (lf 17248788697) (lf 882810539720867852) (lf 17248788697) (lf 17248788697)) (node (lf 3162407) (lf 1062968266563715080) (lf 3162407) (lf 3162407))) (node (node (lf 4362346521) (lf 927820693713305616) (lf 8707809062073997606972) (lf 4362346521)) (node (lf 5973286921) (lf 7896134304032744914996) (lf 5973286921) (lf 5973286921)) (node (lf 2040009) (lf 120959097602086) (lf 2040009) (lf 2040009)) (node (lf 3539287) (lf 7748515293456293724172) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1204359) (lf 3342701) (lf 801722100888141844) (lf 1204359)) (node (lf 56628003266567) (lf 819740897712504856) (lf 8707836088069808390212) (lf 56628003266567)) (node (lf 129207314768011) (lf 9150449851752004452406) (lf 129207314768011) (lf 129207314768011)) (node (lf 62129722466349) (lf 909832140035276850) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 81000833945388945089052676) (lf 878297595318222876) (lf 9002956945263654748180) (lf 81000833945388945089052676)) (node (lf 133602945179827) (lf 1080976068271767576) (lf 133602945179827) (lf 133602945179827)) (node (lf 12396716463577138528272) (lf 113263120072776) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 7986667575) (lf 1062970465587028060) (lf 7986667575) (lf 7986667575))) (node (node (lf 46732801155093) (lf 927847087293972544) (lf 1098997064119549988) (lf 46732801155093)) (node (lf 11511308765289750364184) (lf 9150566931048665137180) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 48933972287513) (lf 12818571272) (lf 48933972287513) (lf 48933972287513)) (node (lf 3195139) (lf 97860293378056) (lf 3195139) (lf 3195139))) (node (node (lf 103914386186381) (lf 1080943082922508304) (lf 9002902918560800620594) (lf 103914386186381)) (node (lf 1663171) (lf 14362001452) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 860290892853379092) (lf 1876163) (lf 1876163)) (node (lf 3277113) (lf 76969572335628) (lf 3277113) (lf 3277113)))) (node (node (node (lf 4630618117) (lf 3539321) (lf 1098959680723795988) (lf 4630618117)) (node (lf 1053944579064422562) (lf 117653515894808) (lf 9002984000946279481426) (lf 1053944579064422562)) (node (lf 59928551710733) (lf 7379562422871689527354) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175194343) (lf 882808887433527356) (lf 16175194343) (lf 16175194343))) (node (node (lf 918820095354028164) (lf 102265520603180) (lf 846770192460890148) (lf 918820095354028164)) (node (lf 64325255864371) (lf 14362001432) (lf 64325255864371) (lf 64325255864371)) (node (lf 8929206034056095482002) (lf 113263388508236) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 113643749955258445950812216) (lf 990868890009567240) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 3691192343) (lf 1080973872671359048) (lf 1098981670956531750) (lf 3691192343)) (node (lf 1548349) (lf 981883680853491756) (lf 1548349) (lf 1548349)) (node (lf 121510733439179) (lf 12818104328) (lf 121510733439179) (lf 121510733439179)) (node (lf 3293453) (lf 134148203675656) (lf 3293453) (lf 3293453))) (node (node (lf 8117414157133615939724) (lf 9664036880) (lf 990899676335603768) (lf 8117414157133615939724)) (node (lf 1026932878448541828) (lf 9150503890549486485550) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7852564549) (lf 105014769303588) (lf 7852564549) (lf 7852564549)) (node (lf 3260741) (lf 765688906225369100) (lf 3260741) (lf 3260741)))) (node (node (node (lf 108861718642823) (lf 878304191582781456) (lf 846758097833099284) (lf 108861718642823)) (node (lf 1433647) (lf 12080021528) (lf 1433647) (lf 1433647)) (node (lf 130306960629957) (lf 8855355995265201438784) (lf 130306960629957) (lf 130306960629957)) (node (lf 7852679251) (lf 972885278027612228) (lf 7852679251) (lf 7852679251))) (node (node (lf 1187857) (lf 900827139535339566) (lf 108856349229092) (lf 1187857)) (node (lf 64324987297813) (lf 7600869292068403839004) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327403610133) (lf 981897974504915022) (lf 64327403610133) (lf 64327403610133)) (node (lf 16846250203) (lf 1098959680723648520) (lf 16846250203) (lf 16846250203))) (node (node (lf 84628054144109948558278664) (lf 1117005968225271886) (lf 846770192461004842) (lf 84628054144109948558278664)) (node (lf 864795044787683484) (lf 900825483422728236) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1567303803656110156) (lf 129755190755336) (lf 1567303803656110156) (lf 1567303803656110156)) (node (lf 3359007) (lf 972886377069330440) (lf 3359007) (lf 3359007))) (node (node (lf 1269911) (lf 9150449830861283524624) (lf 1098997064119550008) (lf 1269911)) (node (lf 8486466154191170060422) (lf 7527136372163099492404) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781959) (lf 134153237332004) (lf 16577781959) (lf 16577781959)) (node (lf 3244369) (lf 909804095509299212) (lf 3244369) (lf 3244369)))) (node (node (node (lf 5033517067) (lf 100066497314840) (lf 9002857866071852417044) (lf 5033517067)) (node (lf 1974465) (lf 927847081589604376) (lf 1974465) (lf 1974465)) (node (lf 113813011087502) (lf 9150566950839874437184) (lf 113813011087502) (lf 113813011087502)) (node (lf 66528305913909) (lf 1062960575552520266) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 5570453523) (lf 963877534855512118) (lf 909834881834975268) (lf 5570453523)) (node (lf 104465887019158) (lf 900805693018800156) (lf 104465887019158) (lf 104465887019158)) (node (lf 135804116164807) (lf 14362001492) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056431) (lf 107756703236104) (lf 2056431) (lf 2056431))) (node (node (lf 8043618171440365453450) (lf 14631067738) (lf 9002893906963499352106) (lf 8043618171440365453450)) (node (lf 70922862534689) (lf 112155823800364) (lf 70922862534689) (lf 70922862534689)) (node (lf 14765719712) (lf 909804096918732812) (lf 14765719712) (lf 14765719712)) (node (lf 3326247) (lf 666609713080860684) (lf 3326247) (lf 3326247))) (node (node (lf 1319069) (lf 113259361976336) (lf 9003002003250161090620) (lf 1319069)) (node (lf 14564270277) (lf 12080283700) (lf 14564270277) (lf 14564270277)) (node (lf 7315742763) (lf 134148203995174) (lf 7315742763) (lf 7315742763)) (node (lf 3391835) (lf 9002893890470824935436) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 155653) (lf 3277149) (lf 7969939272735994298380) (lf 155653)) (node (lf 352291) (lf 9664364560) (lf 8707755023276515573828) (lf 352291)) (node (lf 99739700883462732043010058) (lf 136351522422836) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16846266603) (lf 882798991828877354) (lf 16846266603) (lf 16846266603))) (node (node (lf 11476787339) (lf 113262784528408) (lf 8117450179329202356244) (lf 11476787339)) (node (lf 32439284441139) (lf 918844280247222296) (lf 32439284441139) (lf 32439284441139)) (node (lf 7583948877) (lf 7600977402648716738632) (lf 7583948877) (lf 7583948877)) (node (lf 136905641320629) (lf 990907379560972370) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 12013723795) (lf 12215148598) (lf 1098986069003108388) (lf 12013723795)) (node (lf 31339772813337) (lf 8855355975473992138780) (lf 31339772813337) (lf 31339772813337)) (node (lf 1108004270019068054) (lf 16107044948) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1153058960071049406) (lf 801734195516096520) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 51129237020685) (lf 16644333688) (lf 8707836073776157229098) (lf 51129237020685)) (node (lf 11806492703664705568800) (lf 113255335444524) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 876645) (lf 990868890211549196) (lf 876645) (lf 876645)) (node (lf 3408175) (lf 7231790286609372577804) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1597579) (lf 3482023) (lf 909808493555646484) (lf 1597579)) (node (lf 1400875) (lf 1080949679992307736) (lf 9002920943954426413126) (lf 1400875)) (node (lf 8634058124478159274122) (lf 109963377180726) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131957302051044) (lf 105015977410616) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 86321394720907) (lf 107212853379100) (lf 9003074038853966594068) (lf 86321394720907)) (node (lf 133603213631667) (lf 981897974504865816) (lf 133603213631667) (lf 133603213631667)) (node (lf 102157552558725185994768402) (lf 13422461000) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577880279) (lf 76968229961736) (lf 16577880279) (lf 16577880279))) (node (node (lf 83418980840616371454885892) (lf 12886237248) (lf 891806189405683750) (lf 83418980840616371454885892)) (node (lf 94905178124558541550600218) (lf 819750793317302316) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16711885015) (lf 12818571320) (lf 16711885015) (lf 16711885015)) (node (lf 3318163) (lf 945853783786012680) (lf 3318163) (lf 3318163))) (node (node (lf 121506840682645) (lf 702640712344371216) (lf 9003074055346641010738) (lf 121506840682645)) (node (lf 46734143692805) (lf 810743596075876398) (lf 46734143692805) (lf 46734143692805)) (node (lf 1892515) (lf 945860935041040404) (lf 1892515) (lf 1892515)) (node (lf 3350935) (lf 972854491231846412) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221601413) (lf 3383707) (lf 7305676346494193844244) (lf 13221601413)) (node (lf 24741897609229) (lf 864786790262095896) (lf 24741897609229) (lf 24741897609229)) (node (lf 6241755149) (lf 112162668904506) (lf 6241755149) (lf 6241755149)) (node (lf 16040911023) (lf 990895278490615868) (lf 16040911023) (lf 16040911023))) (node (node (lf 5301985295) (lf 113260637044780) (lf 972870983906312228) (lf 5301985295)) (node (lf 64324987412517) (lf 16643981336) (lf 64324987412517) (lf 64324987412517)) (node (lf 51132995625029) (lf 13690896460) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905775554777) (lf 765693303332175880) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 12282159239) (lf 112161125466188) (lf 1098986069003108390) (lf 12282159239)) (node (lf 33539064504349) (lf 918834384642424876) (lf 33539064504349) (lf 33539064504349)) (node (lf 138003407855819) (lf 107764957872136) (lf 138003407855819) (lf 138003407855819)) (node (lf 3277077) (lf 972880879511109640) (lf 3277077) (lf 3277077))) (node (node (lf 778273) (lf 8855247882485865283600) (lf 1062958370958917688) (lf 778273)) (node (lf 98531217785703672605851654) (lf 136351119769646) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876165) (lf 107758515421220) (lf 1876165) (lf 1876165)) (node (lf 3227975) (lf 7969759128750899150860) (lf 3227975) (lf 3227975)))) (node (node (node (lf 79791760533807327459983364) (lf 927848735286345744) (lf 972858889278521364) (lf 79791760533807327459983364)) (node (lf 11745452175) (lf 927841584031383576) (lf 11745452175) (lf 11745452175)) (node (lf 990904631520952460) (lf 8043708263219759530048) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16577896691) (lf 1098986074036666436) (lf 16577896691) (lf 16577896691))) (node (node (lf 2214731789) (lf 878304193998700596) (lf 129749620293668) (lf 2214731789)) (node (lf 103366241173652) (lf 9150404801462079504412) (lf 103366241173652) (lf 103366241173652)) (node (lf 1761367) (lf 8855401038958056620110) (lf 1761367) (lf 1761367)) (node (lf 1056887) (lf 103358119837704) (lf 1056887) (lf 1056887))) (node (node (lf 6107144219) (lf 131954482479188) (lf 972870983906426922) (lf 6107144219)) (node (lf 105565801316508) (lf 1116998268757737516) (lf 105565801316508) (lf 105565801316508)) (node (lf 14832853149) (lf 666609717040283660) (lf 14832853149) (lf 14832853149)) (node (lf 3522847) (lf 990902974870536200) (lf 3522847) (lf 3522847))) (node (node (lf 1564815) (lf 7896107262643771342864) (lf 7748515319844572790844) (lf 1564815)) (node (lf 40136939708425) (lf 105565196386356) (lf 40136939708425) (lf 40136939708425)) (node (lf 16712081637) (lf 105015977410598) (lf 16712081637) (lf 16712081637)) (node (lf 3227987) (lf 1098955282677432332) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 8707836057283482812428) (lf 77978150488493595035746308)) (node (lf 10773132750418740527108) (lf 9150566924451595370512) (lf 8707773037675025088580) (lf 10773132750418740527108)) (node (lf 120410416455883) (lf 102266795671606) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040943787) (lf 1062954526829281322) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624500363) (lf 117660831105048) (lf 9002902902068126203924) (lf 13624500363)) (node (lf 63225878470707) (lf 981894675969933336) (lf 63225878470707) (lf 63225878470707)) (node (lf 7583948817) (lf 8855355999663247949896) (lf 7583948817) (lf 7583948817)) (node (lf 136355885498548) (lf 1098993765584724050) (lf 136355885498548) (lf 136355885498548))) (node (node (lf 14161436819) (lf 927848738104918074) (lf 1062960569982205988) (lf 14161436819)) (node (lf 66524279136281) (lf 8855364982673246896156) (lf 66524279136281) (lf 66524279136281)) (node (lf 48934106603593) (lf 119861129461846) (lf 48934106603593) (lf 48934106603593)) (node (lf 8657969217) (lf 891806189405683720) (lf 8657969217) (lf 8657969217))) (node (node (lf 85837127537679366701088780) (lf 810727101253746704) (lf 882803388063350834) (lf 85837127537679366701088780)) (node (lf 1597507) (lf 117653516222508) (lf 1597507) (lf 1597507)) (node (lf 942183) (lf 1098955282677751820) (lf 942183) (lf 942183)) (node (lf 3195187) (lf 7969660049559096819724) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1089541) (lf 3277173) (lf 1062930883167944724) (lf 1089541)) (node (lf 90068884478223274941366282) (lf 100059182366744) (lf 8117513259410799607882) (lf 90068884478223274941366282)) (node (lf 7315497035) (lf 9150512902146787754038) (lf 7315497035) (lf 7315497035)) (node (lf 131957302001868) (lf 115461539381304) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 112709673787525) (lf 13087506460) (lf 107756703236132) (lf 112709673787525)) (node (lf 8929043885775664726162) (lf 117653516222488) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 133605361377491) (lf 119860189937736) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577650871) (lf 76969572139016) (lf 16577650871) (lf 16577650871))) (node (node (lf 810733704834072708) (lf 927851485340483656) (lf 107756703383590) (lf 810733704834072708)) (node (lf 103916399583387) (lf 819754091852234796) (lf 103916399583387) (lf 103916399583387)) (node (lf 1794139) (lf 134153237332063) (lf 1794139) (lf 1794139)) (node (lf 3211529) (lf 107756703383560) (lf 3211529) (lf 3211529))) (node (node (lf 103914386137229) (lf 819734300642869264) (lf 972880879511109688) (lf 103914386137229)) (node (lf 97926681115941660810297348) (lf 9150404811357684154414) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990851) (lf 990896931314827284) (lf 1990851) (lf 1990851)) (node (lf 3473729) (lf 76969572352012) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2617319431) (lf 3539327) (lf 801722101290909716) (lf 2617319431)) (node (lf 59926403964941) (lf 864790088797028376) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928551661581) (lf 7527172407557188288576) (lf 59928551661581) (lf 59928551661581)) (node (lf 1657395039200723052) (lf 891820491177246788) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 13892722831) (lf 131954482479148) (lf 846774590507466788) (lf 13892722831)) (node (lf 64325524332597) (lf 85767544471580) (lf 64325524332597) (lf 64325524332597)) (node (lf 46734814781461) (lf 117661435084876) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712114393) (lf 882786895388639240) (lf 16712114393) (lf 16712114393))) (node (node (lf 31337759301641) (lf 981896882039767116) (lf 1098997064119549990) (lf 31337759301641)) (node (lf 35738221912093) (lf 12214255660) (lf 35738221912093) (lf 35738221912093)) (node (lf 1126020867820241050) (lf 111057050353672) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3408153) (lf 891820483057057800) (lf 3408153) (lf 3408153))) (node (node (lf 778263) (lf 9150404794865009737744) (lf 1062960569982206008) (lf 778263)) (node (lf 113812943986823) (lf 819754093865517108) (lf 113812943986823) (lf 113812943986823)) (node (lf 1892455) (lf 115461539381284) (lf 1892455) (lf 1892455)) (node (lf 3162443) (lf 7231925394598193938444) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9740205143287027277828) (lf 981891930814890000) (lf 7231970434992514236436) (lf 9740205143287027277828)) (node (lf 1071961176664260750) (lf 1116992771199516696) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1695823) (lf 963875879145603136) (lf 1695823) (lf 1695823)) (node (lf 16577880275) (lf 990900776048754758) (lf 16577880275) (lf 16577880275))) (node (node (lf 10805715085) (lf 12080144436) (lf 909830483788398628) (lf 10805715085)) (node (lf 134153036538004) (lf 102265050841116) (lf 134153036538004) (lf 134153036538004)) (node (lf 103367511432038939215052822) (lf 119860592590926) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 909407) (lf 115454224138248) (lf 909407) (lf 909407))) (node (node (lf 10537361547) (lf 1597524) (lf 7231970447087142141994) (lf 10537361547)) (node (lf 516151) (lf 109956800512044) (lf 516151) (lf 516151)) (node (lf 778331) (lf 860285394758287372) (lf 778331) (lf 778331)) (node (lf 3260709) (lf 990907372917112840) (lf 3260709) (lf 3260709))) (node (node (lf 2214830097) (lf 7896125277042280857616) (lf 9002893916859104002108) (lf 2214830097)) (node (lf 5973286981) (lf 109963242962996) (lf 5973286981) (lf 5973286981)) (node (lf 16712081609) (lf 111063492804646) (lf 16712081609) (lf 16712081609)) (node (lf 3408215) (lf 9002857861673805905932) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1335429) (lf 3178861) (lf 9003074034455920082956) (lf 1335429)) (node (lf 88255274414894044026257412) (lf 136349106503696) (lf 8707809066472044118084) (lf 88255274414894044026257412)) (node (lf 129207314800843) (lf 864791189650931766) (lf 129207314800843) (lf 129207314800843)) (node (lf 9224444023324234301610) (lf 860290894866645042) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 42333143965709) (lf 136352529055768) (lf 7969939277134040809492) (lf 42333143965709)) (node (lf 92487031319405306755432466) (lf 927853678659469336) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 7583899665) (lf 7896134315027861192776) (lf 7583899665) (lf 7583899665)) (node (lf 2023543) (lf 1062968266563772504) (lf 2023543) (lf 2023543))) (node (node (lf 46730922074131) (lf 13087752250) (lf 1062964968028782628) (lf 46730922074131)) (node (lf 66524816023577) (lf 1116978477548601372) (lf 66524816023577) (lf 66524816023577)) (node (lf 48934106505241) (lf 131956025983066) (lf 48934106505241) (lf 48934106505241)) (node (lf 2105537) (lf 990885382684229640) (lf 2105537) (lf 2105537))) (node (node (lf 85837127663781805736230924) (lf 918813493921251344) (lf 9002857882564526833714) (lf 85837127663781805736230924)) (node (lf 680003) (lf 688172) (lf 680003) (lf 680003)) (node (lf 1892581) (lf 860285395295158292) (lf 1892581) (lf 1892581)) (node (lf 3359031) (lf 76968364376076) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630585349) (lf 3424633) (lf 882786895388786708) (lf 4630585349)) (node (lf 129205167055019) (lf 112155286667288) (lf 9003074068540780544074) (lf 129205167055019)) (node (lf 42336231399437) (lf 119858981978166) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584210991) (lf 134153237332024) (lf 7584210991) (lf 7584210991))) (node (node (lf 7526974222789667537028) (lf 107214463729708) (lf 134148203528228) (lf 7526974222789667537028)) (node (lf 33538930286643) (lf 688152) (lf 33538930286643) (lf 33538930286643)) (node (lf 981902380672499858) (lf 7896134317226884448332) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 70926621122617) (lf 909804095508938760) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 810733704834072708) (lf 963880284506996808) (lf 882808885621522470) (lf 810733704834072708)) (node (lf 9224227824150620029082) (lf 918833285130780716) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 67626072694811) (lf 81370235961352) (lf 67626072694811) (lf 67626072694811)) (node (lf 3178765) (lf 118753161838600) (lf 3178765) (lf 3178765))) (node (node (lf 6936696433977169445004) (lf 79170474704912) (lf 909834881834975288) (lf 6936696433977169445004)) (node (lf 918844288368394372) (lf 7527172397661583638574) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7852630117) (lf 1098983322371915796) (lf 7852630117) (lf 7852630117)) (node (lf 3178821) (lf 972854491231862796) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4765048839) (lf 107212047745040) (lf 7748434233061047418900) (lf 4765048839)) (node (lf 59927477723149) (lf 98961684070424) (lf 59927477723149) (lf 59927477723149)) (node (lf 130306960629963) (lf 918839882737614912) (lf 130306960629963) (lf 130306960629963)) (node (lf 1974509) (lf 945863686705791044) (lf 1974509) (lf 1974509))) (node (node (lf 13892706439) (lf 1597484) (lf 1098976173398310948) (lf 13892706439)) (node (lf 33538661720085) (lf 6862999529118679597084) (lf 33538661720085) (lf 33538661720085)) (node (lf 51133264076821) (lf 131955086458956) (lf 51133264076821) (lf 51133264076821)) (node (lf 8255135803) (lf 972858889278226440) (lf 8255135803) (lf 8255135803))) (node (node (lf 31338296188937) (lf 113260637093966) (lf 7231925411090868355114) (lf 31338296188937)) (node (lf 106115557187741) (lf 981886979388424236) (lf 106115557187741) (lf 106115557187741)) (node (lf 51133398294605) (lf 118753631862792) (lf 51133398294605) (lf 51133398294605)) (node (lf 3375389) (lf 1062957271447273480) (lf 3375389) (lf 3375389))) (node (node (lf 1319063) (lf 864770298930003984) (lf 1062964968028782648) (lf 1319063)) (node (lf 8486466157489772093634) (lf 837768492375031860) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 2023655) (lf 120952655151140) (lf 2023655) (lf 2023655)) (node (lf 3342667) (lf 846753699786588172) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2885787659) (lf 13087408144) (lf 7969840197942238478356) (lf 2885787659)) (node (lf 12953444497) (lf 12482723864) (lf 12953444497) (lf 12953444497)) (node (lf 131405532717199) (lf 8043744292016778559552) (lf 131405532717199) (lf 131405532717199)) (node (lf 16309182643) (lf 945866978798223434) (lf 16309182643) (lf 16309182643))) (node (node (lf 3422724115) (lf 900827140072210486) (lf 1062952873400696868) (lf 3422724115)) (node (lf 65424633258023) (lf 105563585773596) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804250415303) (lf 981902372551442516) (lf 135804250415303) (lf 135804250415303)) (node (lf 2105583) (lf 134148203511816) (lf 2105583) (lf 2105583))) (node (node (lf 14698111123) (lf 14362894422) (lf 7748515309948968140842) (lf 14698111123)) (node (lf 1564855) (lf 1117002666804314156) (lf 1564855) (lf 1564855)) (node (lf 14832836769) (lf 882782499154460684) (lf 14832836769) (lf 14832836769)) (node (lf 3211559) (lf 1098997064119549960) (lf 3211559) (lf 3211559))) (node (node (lf 4362346513) (lf 7896134284241535614992) (lf 9002956967253887303740) (lf 4362346513)) (node (lf 119310502125765) (lf 8855364995867386429492) (lf 119310502125765) (lf 119310502125765)) (node (lf 1117024664420122824) (lf 129755190755366) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3178841) (lf 7969876222341210996748) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1335431) (lf 3285391) (lf 81367618846740) (lf 1335431)) (node (lf 56628540137479) (lf 864776894657298456) (lf 9002983993249698086980) (lf 56628540137479)) (node (lf 8634058124478226456770) (lf 105565330604086) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 13429734148749317144620) (lf 972882534818578482) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 81000834017446539126980612) (lf 878300893853155356) (lf 8117540251321749930004) (lf 81000834017446539126980612)) (node (lf 102816485367955) (lf 1117004865827602456) (lf 102816485367955) (lf 102816485367955)) (node (lf 1513271052682723344) (lf 963880277192114248) (lf 1513271052682723344) (lf 1513271052682723344)) (node (lf 16712130803) (lf 1098999268176199772) (lf 16712130803) (lf 16712130803))) (node (node (lf 46732801187861) (lf 927848738507571264) (lf 1098999263142838308) (lf 46732801187861)) (node (lf 1531963) (lf 119857237147676) (lf 1531963) (lf 1531963)) (node (lf 66526426865689) (lf 105012756471820) (lf 66526426865689) (lf 66526426865689)) (node (lf 3219847) (lf 846774590507466760) (lf 3219847) (lf 3219847))) (node (node (lf 121506572230797) (lf 1116971880478343184) (lf 9002920932959310135346) (lf 121506572230797)) (node (lf 1728707) (lf 1117012562409111596) (lf 1728707) (lf 1728707)) (node (lf 1876131) (lf 882810540257738772) (lf 1876131) (lf 1876131)) (node (lf 3359035) (lf 846753699786424332) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483200005) (lf 3187075) (lf 6567806583544469602324) (lf 2483200005)) (node (lf 1053937981793255562) (lf 119852807585816) (lf 9003002015344788996178) (lf 1053937981793255562)) (node (lf 6241755205) (lf 864793388674187322) (lf 6241755205) (lf 6241755205)) (node (lf 16175194319) (lf 909832140706365500) (lf 16175194319) (lf 16175194319))) (node (node (lf 918820095555379332) (lf 107214866432044) (lf 882798990016725028) (lf 918820095555379332)) (node (lf 33538661834789) (lf 1117012562409111576) (lf 33538661834789) (lf 33538661834789)) (node (lf 51133264076883) (lf 963882476215369804) (lf 51133264076883) (lf 51133264076883)) (node (lf 13872496543863466033208) (lf 1062926485121237000) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 5838675991) (lf 1080973874818842696) (lf 891820483057057830) (lf 5838675991)) (node (lf 35738222026805) (lf 12080021548) (lf 35738222026805) (lf 35738222026805)) (node (lf 138003542139091) (lf 105014769303560) (lf 138003542139091) (lf 138003542139091)) (node (lf 3326221) (lf 882808885621522440) (lf 3326221) (lf 3326221))) (node (node (lf 8117414155484147122316) (lf 95667175669776) (lf 1062957271447273528) (lf 8117414155484147122316)) (node (lf 1630279) (lf 112161863598126) (lf 1630279) (lf 1630279)) (node (lf 7852564517) (lf 105015306240036) (lf 7852564517) (lf 7852564517)) (node (lf 3293509) (lf 6936741460621285212172) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13745036271623) (lf 878307490117713936) (lf 882786895388934164) (lf 13745036271623)) (node (lf 25841409253391) (lf 837769590141796376) (lf 25841409253391) (lf 25841409253391)) (node (lf 121509793800333) (lf 9150503900445091135552) (lf 121509793800333) (lf 121509793800333)) (node (lf 7852679219) (lf 990899682979577924) (lf 7852679219) (lf 7852679219))) (node (node (lf 9346855575561) (lf 927848737299611694) (lf 111055640920100) (lf 9346855575561)) (node (lf 103915996995733) (lf 8855247889082935050268) (lf 103915996995733) (lf 103915996995733)) (node (lf 64327672045637) (lf 1080977167783460942) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846250171) (lf 2550431752) (lf 16846250171) (lf 16846250171))) (node (node (lf 84628054252200188107210772) (lf 13825761358) (lf 882798990016839722) (lf 84628054252200188107210772)) (node (lf 105565801365684) (lf 918839882200645676) (lf 105565801365684) (lf 105565801365684)) (node (lf 12839352759550854397980) (lf 129749620613128) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 3408159) (lf 990900775847247880) (lf 3408159) (lf 3408159))) (node (node (lf 1269903) (lf 105562780467216) (lf 1062970465587003448) (lf 1269903)) (node (lf 8486466157489704943750) (lf 7600923348458071916596) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16712081639) (lf 134148203995172) (lf 16712081639) (lf 16712081639)) (node (lf 3260753) (lf 945832893065134092) (lf 3260753) (lf 3260753)))) (node (node (node (lf 9597722763) (lf 102265520603160) (lf 7305793440084505690132) (lf 9597722763)) (node (lf 1974417) (lf 963875879145439256) (lf 1974417) (lf 1974417)) (node (lf 130855776895118) (lf 119859653066816) (lf 130855776895118) (lf 130855776895118)) (node (lf 13724918087124272316500) (lf 1062960569982378058) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10134659219) (lf 981891933365026870) (lf 945863679390810148) (lf 10134659219)) (node (lf 135252682399922) (lf 7896107269240841109532) (lf 135252682399922) (lf 135252682399922)) (node (lf 118211661586583) (lf 1080983764853276756) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056383) (lf 108856349081608) (lf 2056383) (lf 2056383))) (node (node (lf 1286173) (lf 14631329882) (lf 7748524317148222898218) (lf 1286173)) (node (lf 11806208975238779568160) (lf 963882476215304236) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 140752254075040) (lf 945860934504169484) (lf 140752254075040) (lf 140752254075040)) (node (lf 3162411) (lf 6272559594774731063308) (lf 3162411) (lf 3162411))) (node (node (lf 1319057) (lf 963849490866536464) (lf 9003074060844199149628) (lf 1319057)) (node (lf 118760746303684) (lf 8855401024664405458996) (lf 118760746303684) (lf 118760746303684)) (node (lf 7449960523) (lf 860285396771553322) (lf 7449960523) (lf 7449960523)) (node (lf 3440987) (lf 8707754992490189996044) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 90119) (lf 3293533) (lf 8117513225325939146764) (lf 90119)) (node (lf 417827) (lf 8043744265628499492880) (lf 9002902928456405270596) (lf 417827)) (node (lf 99740291179273090748661770) (lf 7084387493895012302902) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726091) (lf 909820589593149482) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624270987) (lf 10939432984) (lf 8707745989688981749780) (lf 13624270987)) (node (lf 32439150206995) (lf 927851479636181016) (lf 32439150206995) (lf 32439150206995)) (node (lf 5302231057) (lf 918844280784126024) (lf 5302231057) (lf 5302231057)) (node (lf 136905641205941) (lf 990907373118521426) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14161207443) (lf 13087719478) (lf 972886377069330468) (lf 14161207443)) (node (lf 66524279136309) (lf 112160655638556) (lf 66524279136309) (lf 66524279136309)) (node (lf 1108004270018969750) (lf 16643981396) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 2105473) (lf 93462246801416) (lf 2105473) (lf 2105473))) (node (node (lf 51131384569877) (lf 16644595832) (lf 8707854088174666743850) (lf 51131384569877)) (node (lf 12953559201) (lf 981897974504865836) (lf 12953559201) (lf 12953559201)) (node (lf 942181) (lf 1062954524816015372) (lf 942181) (lf 942181)) (node (lf 3457327) (lf 7305577262904345001996) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1335443) (lf 3539313) (lf 945837291111481364) (lf 1335443)) (node (lf 32438747504683) (lf 1116978477548142616) (lf 9002956972751445442630) (lf 32438747504683)) (node (lf 1679437) (lf 8855355989767643299894) (lf 1679437) (lf 1679437)) (node (lf 1080994218402152652) (lf 107764957872184) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 112709673787531) (lf 963877533110681628) (lf 93461307244580) (lf 112709673787531)) (node (lf 133603213598867) (lf 1080977167783411736) (lf 133603213598867) (lf 133603213598867)) (node (lf 102158438002440724053245970) (lf 8043744296414825070664) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880247) (lf 76968364179464) (lf 16577880247) (lf 16577880247))) (node (node (lf 83418980840616371656237060) (lf 13087801408) (lf 1062942977795899430) (lf 83418980840616371656237060)) (node (lf 103916399648939) (lf 864786790262095916) (lf 103916399648939) (lf 103916399648939)) (node (lf 136903762043081) (lf 107764958093380) (lf 136903762043081) (lf 136903762043081)) (node (lf 3326211) (lf 990889780730806280) (lf 3326211) (lf 3326211))) (node (node (lf 103914654638221) (lf 7895909104260166680592) (lf 882808885621522488) (lf 103914654638221)) (node (lf 97926681115943860034904130) (lf 98967723868206) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990891) (lf 945837291984273428) (lf 1990891) (lf 1990891)) (node (lf 3375425) (lf 1062926485121433612) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221666949) (lf 3408255) (lf 7969759133148945661972) (lf 13221666949)) (node (lf 59926403964965) (lf 1116988373152940056) (lf 59926403964965) (lf 59926403964965)) (node (lf 7315496973) (lf 113262180548666) (lf 7315496973) (lf 7315496973)) (node (lf 16040714415) (lf 1062954528037240892) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731956875) (lf 113262784528428) (lf 1062942977795899428) (lf 9731956875)) (node (lf 64324987412501) (lf 810733698323677212) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327672045651) (lf 8043744298613848326220) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130777) (lf 801722100888010760) (lf 16712130777) (lf 16712130777))) (node (node (lf 14429642887) (lf 112163272949836) (lf 1062958370958917670) (lf 14429642887)) (node (lf 33539064438813) (lf 100061195714604) (lf 33539064438813) (lf 33539064438813)) (node (lf 138003407855771) (lf 107758515421192) (lf 138003407855771) (lf 138003407855771)) (node (lf 3293461) (lf 990895278289027080) (lf 3293461) (lf 3293461))) (node (node (lf 221207) (lf 98965710602256) (lf 1098987168514752568) (lf 221207)) (node (lf 98531217821732469624815622) (lf 6863008549512073887796) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443613413) (lf 108864469516324) (lf 16443613413) (lf 16443613413)) (node (lf 3260743) (lf 8707628891700623392780) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9740205138888510980100) (lf 89619862028304) (lf 990873288056438804) (lf 9740205138888510980100)) (node (lf 16040452267) (lf 100061195714584) (lf 16040452267) (lf 16040452267)) (node (lf 1062962225558880396) (lf 8855365002464456196160) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16846332147) (lf 1098986069003329604) (lf 16846332147) (lf 16846332147))) (node (node (lf 2214731785) (lf 900827139937992756) (lf 134148203675684) (lf 2214731785)) (node (lf 134153036538034) (lf 7084387479601361141788) (lf 134153036538034) (lf 134153036538034)) (node (lf 48934106587207) (lf 9150548944137946316878) (lf 48934106587207) (lf 48934106587207)) (node (lf 1056863) (lf 107756703219720) (lf 1056863) (lf 1056863))) (node (node (lf 3959644179) (lf 136350381572180) (lf 990885382684344362) (lf 3959644179)) (node (lf 1564735) (lf 12885426220) (lf 1564735) (lf 1564735)) (node (lf 121510733389981) (lf 105012755988492) (lf 121510733389981) (lf 121510733389981)) (node (lf 3178789) (lf 1062960569982205960) (lf 3178789) (lf 3178789))) (node (node (lf 855771900466610318) (lf 109960827043856) (lf 7969876248729490063420) (lf 855771900466610318)) (node (lf 5973286983) (lf 7600959377255090946100) (lf 5973286983) (lf 5973286983)) (node (lf 1974501) (lf 107764957872166) (lf 1974501) (lf 1974501)) (node (lf 3277139) (lf 7231970430594467725324) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1106053) (lf 3162467) (lf 9002983962463372509196) (lf 1106053)) (node (lf 10773348927599370608674) (lf 119856431841296) (lf 9002920942854914785348) (lf 10773348927599370608674)) (node (lf 129206509478091) (lf 7379562420672666271798) (lf 129206509478091) (lf 129206509478091)) (node (lf 16846250187) (lf 1098983323848310826) (lf 16846250187) (lf 16846250187))) (node (node (lf 1155085) (lf 119859854393368) (lf 7748542319452104507412) (lf 1155085)) (node (lf 92484965266054652776169490) (lf 1080973869248479256) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 7583932489) (lf 9150503904843137646664) (lf 7583932489) (lf 7583932489)) (node (lf 1117027414004498612) (lf 990910678095855704) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 7748434236364146507923) (lf 1080971125435793466) (lf 1098989367538040868) (lf 7748434236364146507923)) (node (lf 35737953542169) (lf 9150512887853136592924) (lf 35737953542169) (lf 35737953542169)) (node (lf 66526426882133) (lf 131955757547606) (lf 66526426882133) (lf 66526426882133)) (node (lf 2105593) (lf 909820588183601160) (lf 2105593) (lf 2105593))) (node (node (lf 85837127663781805736280084) (lf 819734300642705424) (lf 972875381952938034) (lf 85837127663781805736280084)) (node (lf 565315) (lf 119852807913516) (lf 565315) (lf 565315)) (node (lf 942187) (lf 105013292859412) (lf 942187) (lf 942187)) (node (lf 3227955) (lf 8117234002149041668108) (lf 3227955) (lf 3227955)))) (node (node (node (lf 872488965) (lf 3309941) (lf 1098959680723779604) (lf 872488965)) (node (lf 90068884532266470469812234) (lf 102258474057752) (lf 9002956974950468698186) (lf 90068884532266470469812234)) (node (lf 5167996941) (lf 12214501430) (lf 5167996941) (lf 5167996941)) (node (lf 7584211051) (lf 118760074313784) (lf 7584211051) (lf 7584211051))) (node (node (lf 112710479126669) (lf 107214061027372) (lf 108856349081636) (lf 112710479126669)) (node (lf 8929061900174174208146) (lf 119852807913496) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 120410953375891) (lf 131954818023496) (lf 120410953375891) (lf 120410953375891)) (node (lf 9150697582724241866934) (lf 846753699786227720) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 85771907383428) (lf 927851487487967304) (lf 118753161838630) (lf 85771907383428)) (node (lf 138001394393259) (lf 837768490630152236) (lf 138001394393259) (lf 138001394393259)) (node (lf 51133398278219) (lf 105012755791880) (lf 51133398278219) (lf 51133398278219)) (node (lf 3227913) (lf 108856349229064) (lf 3227913) (lf 3227913))) (node (node (lf 121506572181645) (lf 864770297587662864) (lf 1062952873400696888) (lf 121506572181645)) (node (lf 97926681115943859833552900) (lf 100067235512366) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990819) (lf 990873288258060308) (lf 1990819) (lf 1990819)) (node (lf 3506497) (lf 846753699786440716) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4764803079) (lf 107212047581200) (lf 6936777493816350752788) (lf 4764803079)) (node (lf 33538124849165) (lf 900818886352863256) (lf 33538124849165) (lf 33538124849165)) (node (lf 121509793849541) (lf 900825484228100160) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175194349) (lf 891820484734795844) (lf 16175194349) (lf 16175194349))) (node (node (lf 11745222795) (lf 136350381572140) (lf 882803388063301668) (lf 11745222795)) (node (lf 31339638464533) (lf 1116978477548273692) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327135158293) (lf 9150566957436944203852) (lf 64327135158293) (lf 64327135158293)) (node (lf 17249018073) (lf 891794094777597960) (lf 17249018073) (lf 17249018073))) (node (node (lf 31337759285257) (lf 1080976071694614604) (lf 1099008059235991590) (lf 31337759285257)) (node (lf 33538661785629) (lf 864793387331960876) (lf 33538661785629) (lf 33538661785629)) (node (lf 1126020867820175514) (lf 115461539381256) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3424537) (lf 909834881834975240) (lf 3424537) (lf 3424537))) (node (node (lf 778255) (lf 100065222246416) (lf 1098989367538040888) (lf 778255)) (node (lf 127008023060679) (lf 8855256909476329340980) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986798631) (lf 115455096930340) (lf 7986798631) (lf 7986798631)) (node (lf 3195211) (lf 7969795157547918180364) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1138699) (lf 1080953530431176720) (lf 7305757411287486660628) (lf 1138699)) (node (lf 1581231) (lf 12214255640) (lf 1581231) (lf 1581231)) (node (lf 5302214727) (lf 981890277923520576) (lf 5302214727) (lf 5302214727)) (node (lf 16577880243) (lf 1062958376529264710) (lf 16577880243) (lf 16577880243))) (node (node (lf 87970662170764) (lf 13087703092) (lf 945859281344233508) (lf 87970662170764)) (node (lf 1499191) (lf 7379562406379015110684) (lf 1499191) (lf 1499191)) (node (lf 119311441748167) (lf 9150666037728258162766) (lf 119311441748167) (lf 119311441748167)) (node (lf 115457138689183988937637950) (lf 118753161674760) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12550643867) (lf 981902379597906006) (lf 7969840210036866383914) (lf 12550643867)) (node (lf 516143) (lf 963880277192015916) (lf 516143) (lf 516143)) (node (lf 778327) (lf 105012756152332) (lf 778327) (lf 778327)) (node (lf 3309861) (lf 1098993765584617480) (lf 3309861) (lf 3309861))) (node (node (lf 4362346525) (lf 8855355968876922372112) (lf 7969885255928744820796) (lf 4362346525)) (node (lf 4899512329) (lf 112162266251316) (lf 4899512329) (lf 4899512329)) (node (lf 2040049) (lf 115461539381286) (lf 2040049) (lf 2040049)) (node (lf 3424599) (lf 7305793435686459179020) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1597573) (lf 3244397) (lf 81366410887188) (lf 1597573)) (node (lf 30239724199943) (lf 85764859985944) (lf 9002956971651933814852) (lf 30239724199943)) (node (lf 120410416439435) (lf 8043645207327418089526) (lf 120410416439435) (lf 120410416439435)) (node (lf 1941613) (lf 882810542271004722) (lf 1941613) (lf 1941613))) (node (node (lf 42334217707533) (lf 1335320) (lf 8117513229723985657876) (lf 42334217707533)) (node (lf 102816619602099) (lf 112155823800344) (lf 102816619602099) (lf 102816619602099)) (node (lf 1513271052682756168) (lf 8855365006862502707272) (lf 1513271052682756168) (lf 1513271052682756168)) (node (lf 8121147479) (lf 1098997069152944216) (lf 8121147479) (lf 8121147479))) (node (node (lf 29139004497941) (lf 918839888039215168) (lf 1098993765584617508) (lf 29139004497941)) (node (lf 11511056563710617616408) (lf 10469670940) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 66526426882073) (lf 136354072559706) (lf 66526426882073) (lf 66526426882073)) (node (lf 3162371) (lf 1062942977795899400) (lf 3162371) (lf 3162371))) (node (node (lf 86322065875085) (lf 927820693310210064) (lf 8707746006181656166450) (lf 86322065875085)) (node (lf 1614019) (lf 981902372551442476) (lf 1614019) (lf 1614019)) (node (lf 1925349) (lf 81368088772628) (lf 1925349) (lf 1925349)) (node (lf 3424567) (lf 765688905285795852) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1409392645) (lf 3449251) (lf 945837291111497748) (lf 1409392645)) (node (lf 129204361715851) (lf 113254932512792) (lf 8117540285406610391122) (lf 129204361715851)) (node (lf 59929625469003) (lf 9150666024534118629430) (lf 59929625469003) (lf 59929625469003)) (node (lf 7449731119) (lf 134148203995192) (lf 7449731119) (lf 7449731119))) (node (node (lf 918813498284261508) (lf 100066497314860) (lf 801734195516096548) (lf 918813498284261508)) (node (lf 31339638579237) (lf 981902372551442456) (lf 31339638579237) (lf 31339638579237)) (node (lf 1089988771729391762) (lf 8855365009061525962828) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 66528305946681) (lf 945832893064773640) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 98966516703364) (lf 981894680869027912) (lf 891816085010481190) (lf 98966516703364)) (node (lf 9224227824150619963546) (lf 98961684070444) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 104576584825608357357961242) (lf 12818087944) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3195149) (lf 120952453529608) (lf 3195149) (lf 3195149))) (node (node (lf 8117288054694580748428) (lf 963849490866208784) (lf 945863679390810168) (lf 8117288054694580748428)) (node (lf 8412634141899923931268) (lf 7600959373956556062766) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693637) (lf 1098959680724262932) (lf 7315693637) (lf 7315693637)) (node (lf 3195205) (lf 1062926485121449996) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13355835527) (lf 878297594512916496) (lf 7969795161945964691476) (lf 13355835527)) (node (lf 11068532865973856059428) (lf 1080962874132037656) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 121509793849485) (lf 7896125303430559924288) (lf 121509793849485) (lf 121509793849485)) (node (lf 2105585) (lf 945863680263340100) (lf 2105585) (lf 2105585))) (node (node (lf 13892968591) (lf 878300895061114926) (lf 103358120001572) (lf 13892968591)) (node (lf 64325524299813) (lf 7084360458003596869660) (lf 64325524299813) (lf 64325524299813)) (node (lf 64327403610181) (lf 136353133035596) (lf 64327403610181) (lf 64327403610181)) (node (lf 16846315739) (lf 990873288056143880) (lf 16846315739) (lf 16846315739))) (node (node (lf 48930482233353) (lf 1080977171206242382) (lf 7305712387385840779306) (lf 48930482233353)) (node (lf 103916399665309) (lf 1116994970222805036) (lf 103916399665309) (lf 103916399665309)) (node (lf 51133398294557) (lf 120952453586952) (lf 51133398294557) (lf 51133398294557)) (node (lf 3391773) (lf 1098986069003108360) (lf 3391773) (lf 3391773))) (node (node (lf 1319055) (lf 8043645186436697161744) (lf 1098993765584617528) (lf 1319055)) (node (lf 7896134315035445444742) (lf 102266661453876) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1892551) (lf 129755190755364) (lf 1892551) (lf 1892551)) (node (lf 3178833) (lf 882782497342423052) (lf 3178833) (lf 3178833)))) (node (node (node (lf 5033271307) (lf 89620666875928) (lf 8117414150532183326740) (lf 5033271307)) (node (lf 16174669969) (lf 900825483422728216) (lf 16174669969) (lf 16174669969)) (node (lf 131405532684431) (lf 9150548936441364922432) (lf 131405532684431) (lf 131405532684431)) (node (lf 9224480056519836713138) (lf 972888583004946506) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5570207763) (lf 927848737836482614) (lf 1098981670956531748) (lf 5570207763)) (node (lf 93696104730989123407855638) (lf 7527172387765978988572) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441649815) (lf 1080981565829988436) (lf 119311441649815) (lf 119311441649815)) (node (lf 2105535) (lf 93461307244552) (lf 2105535) (lf 2105535))) (node (node (lf 12550627467) (lf 1080983770423492698) (lf 7969876238833885413418) (lf 12550627467)) (node (lf 1564847) (lf 13422362668) (lf 1564847) (lf 1564847)) (node (lf 17248788641) (lf 891817738975625228) (lf 17248788641) (lf 17248788641)) (node (lf 3260711) (lf 1098999263142838280) (lf 3260711) (lf 3260711))) (node (node (lf 10805813393) (lf 8855364976076177129488) (lf 8707836083671761879100) (lf 10805813393)) (node (lf 13490512069) (lf 113261777895476) (lf 13490512069) (lf 13490512069)) (node (lf 1925227) (lf 129749620613158) (lf 1925227) (lf 1925227)) (node (lf 3211609) (lf 8117450174931155845132) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1597575) (lf 3375473) (lf 846758097832935444) (lf 1597575)) (node (lf 10846928735012479320070) (lf 900805692213133336) (lf 8707854102468317904964) (lf 10846928735012479320070)) (node (lf 8043708269824413548682) (lf 7527172402059630149686) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 110016382146554406048989228) (lf 990896933328093234) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 81000834017453136398098442) (lf 819744752848519196) (lf 8707836061681529323540) (lf 81000834017453136398098442)) (node (lf 133603213615283) (lf 13690830872) (lf 133603213615283) (lf 133603213615283)) (node (lf 1728595) (lf 981894675970031688) (lf 1728595) (lf 1728595)) (node (lf 16712130791) (lf 1098999263142862940) (lf 16712130791) (lf 16712130791))) (node (node (lf 83418980732527781374738436) (lf 105564055699520) (lf 1099008059235991588) (lf 83418980732527781374738436)) (node (lf 33539064487979) (lf 131951865233436) (lf 33539064487979) (lf 33539064487979)) (node (lf 66526426767385) (lf 105013293342740) (lf 66526426767385) (lf 66526426767385)) (node (lf 3227907) (lf 882803388063301640) (lf 3227907) (lf 3227907))) (node (node (lf 121508719730843) (lf 9663873040) (lf 9002956961756329164850) (lf 121508719730843)) (node (lf 1613893) (lf 14630469676) (lf 1613893) (lf 1613893)) (node (lf 1925351) (lf 882786897200971796) (lf 1925351) (lf 1925351)) (node (lf 3391803) (lf 882782497342259212) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630683653) (lf 3219847) (lf 765693304271880212) (lf 4630683653)) (node (lf 1053944578863022218) (lf 136347495268376) (lf 9003074072938827055186) (lf 1053944578863022218)) (node (lf 7315497029) (lf 9150449853951027707962) (lf 7315497029) (lf 7315497029)) (node (lf 16040943823) (lf 945860937725395004) (lf 16040943823) (lf 16040943823))) (node (node (lf 1171471) (lf 105564055535660) (lf 891806189405683748) (lf 1171471)) (node (lf 33538661834773) (lf 14630469656) (lf 33538661834773) (lf 33538661834773)) (node (lf 48933972369477) (lf 981896874993287244) (lf 48933972369477) (lf 48933972369477)) (node (lf 13872528070710259286072) (lf 1098955282677071880) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 5838921751) (lf 13423108168) (lf 945863679390810150) (lf 5838921751)) (node (lf 35738222026797) (lf 837769590141796396) (lf 35738222026797) (lf 35738222026797)) (node (lf 121510733439131) (lf 105015306240008) (lf 121510733439131) (lf 121510733439131)) (node (lf 3375377) (lf 891816085010481160) (lf 3375377) (lf 3375377))) (node (node (lf 8117414157133615890572) (lf 7084360451406527102992) (lf 1098986069003108408) (lf 8117414157133615890572)) (node (lf 47834058006599) (lf 113261375242286) (lf 47834058006599) (lf 47834058006599)) (node (lf 6778560549) (lf 12818251812) (lf 6778560549) (lf 6778560549)) (node (lf 3342661) (lf 7231889365801174908940) (lf 3342661) (lf 3342661)))) (node (node (node (lf 40133852209157) (lf 900809545336029200) (lf 891794094777892884) (lf 40133852209157)) (node (lf 61026049810471) (lf 864791188308672536) (lf 61026049810471) (lf 61026049810471)) (node (lf 130305886822541) (lf 112163071557696) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986896947) (lf 990899676537126980) (lf 7986896947) (lf 7986896947))) (node (node (lf 1140973581) (lf 1080971124630487086) (lf 115454224302116) (lf 1140973581)) (node (lf 134702859460787) (lf 98966515908636) (lf 134702859460787) (lf 134702859460787)) (node (lf 51132995510293) (lf 1117005965339295822) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846119099) (lf 93461307228168) (lf 16846119099) (lf 16846119099))) (node (node (lf 84628054252200188107210760) (lf 13826023502) (lf 891806189405798442) (lf 84628054252200188107210760)) (node (lf 864795044787683484) (lf 927847081589604396) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1567303803656044572) (lf 134153237331976) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 3440927) (lf 1062958370958917640) (lf 3440927) (lf 3440927))) (node (node (lf 1564827) (lf 7527172381168909221904) (lf 1098999263142838328) (lf 1564827)) (node (lf 1646665) (lf 864790090139303988) (lf 1646665) (lf 1646665)) (node (lf 1974503) (lf 105014769303590) (lf 1974503) (lf 1974503)) (node (lf 3342673) (lf 972854491232010252) (lf 3342673) (lf 3342673)))) (node (node (node (lf 10403029131) (lf 107214866432024) (lf 7453367392674450538516) (lf 10403029131)) (node (lf 16174817425) (lf 1080969471201902616) (lf 16174817425) (lf 16174817425)) (node (lf 130855776862350) (lf 9150666030031676768320) (lf 130855776862350) (lf 130855776862350)) (node (lf 13724918087124272316468) (lf 1098989367538212938) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 10403094675) (lf 1080963977066709046) (lf 972885277557686308) (lf 10403094675)) (node (lf 1107989974220161174) (lf 8855337961075482624028) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 135804116066455) (lf 1117012562409111636) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023663) (lf 115454224154632) (lf 2023663) (lf 2023663))) (node (node (lf 15944730714125) (lf 1117024659922944112) (lf 8707755008982864412714) (lf 15944730714125)) (node (lf 11806492703664705601592) (lf 1080976068271767596) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 17181671584) (lf 945832893937762316) (lf 17181671584) (lf 17181671584)) (node (lf 3244331) (lf 6567707499954620760076) (lf 3244331) (lf 3244331))) (node (node (lf 1581217) (lf 981863889644453904) (lf 7748524331441874059332) (lf 1581217)) (node (lf 1663051) (lf 117659824472116) (lf 1663051) (lf 1663051)) (node (lf 8255266891) (lf 105014769418282) (lf 8255266891) (lf 8255266891)) (node (lf 3490139) (lf 7748542315054057996300) (lf 3490139) (lf 3490139)))))))
set_option maxRecDepth 524288 in
private def p35321 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xab225dc39d097512d61ce84b487b70e641ed42fb86ea0bea17fc37505fd0ac610582b08557082c15542af84160aba120c20904810f761cc83dc87b30e641ec43d587320f521ebc39907ad10861cd842088470e6c21144b9873a12e21c5c371071549661cd9258a633082498c41bf841606fa952c375254949860239260a67b170c345514d836204c23a7c8370e9d451686c84e321cd1d763ae81d0a07340e481d914d09b2451299dc03f07591fc640687f08f2f20dc3cb5339875a45263de882ea06f40dc8a4533784ca021411e53358e8e20ba3e1c5c90f854cce06980cf00550eb61c783aca27f44fc26084db09ae420289fd13f099e132c841513fa12a138c90844b7873a12da81cd13f2282138c81c513f89b6135c81a5037a66640dc271913ea667133c2659034a663133c909463b82d21b5425085368c7318ec31c85b0906b20dc41a532fa65e4cc40c381891d454cc676b81831d754cbe7658eaf030a3d1a996c433089a400a5abd089243a130c90b4aeba1464884266923c896f19d425b4acf96ae2bcc575833f159d4cae35483cf0a0d452681d9149099a4512994d07b23ea13348f644b7821a12da990c39b0c2616c25abd32116ca0d045ab532780864a1294dc04525350cd61b983348777113c1dd5325820612e2149c20705254c8e26184cd1ea54c861a3834d187d4c7e1ce8103096d3dc698f8f6d09863dc298fc4d509923daa98ec39d096d1cc640587308cbf0e641fc85d707b1173e903846f241d0bd62e7865f05ea164c111872910250cde1b98336a63705bc0dd53198c26023411f53178c8a19042d843a9871e0ea298ac20500ea08ba989c7130b012f8e5ce8b1b012628325e8cbd102b205447c04bd19fbe053c7c64a59888a1104217920a949b1df439a4a4b94be292c5268bc9062a2f42526c309061a2f8a525ca5f14b2292c1858a4ca62300ec986530f840a01ec117530d8b6e0eba3dec80b0f791d1e4058746a617195c32887048e931e943a453098ad215fa983d30709c213247b753079eda133c7bb53058b3e16843705303819a11f2980c3710e2a07fc1c552ff8e2a15fa97ec63506de030413052fb871e10fc2db83aaa59316d401992c8a5f301d496052f78b6a188297ac77d0ecd4bbe38a92eea5e705640a8905ca5e301ec116478b907a1e2a977c1ff0b014bb606680eea5d74bac2de85b924454bae88185b522094ba608684ba85ef0db417b52e78e5a1eda972c03507554b8e041841ea5c305c40b6841e8f0721143c1475783b2079407740bd90821d5a05cc0b9002202f296fc08308414b763078421083a008c96dc6d70b6149c606b9270a5b3020c21152d78b824b563038626a5a7010c939802aa5a30dcc36e86390e0906fe33a810d055906f60de81d3037d4b3e2e88055078d4b3610892cb80ce4a863b4872d907e1cb2392c72525414b2610092a385ae094410a47258b8a46e42e091d9087e1dbc39287bd0b8a46e41c790e1008216cc95152ab82024b1a950c5c52372438402082010b86476c2e091d90b6616742cb82110426091c95092aaa58f010c0d6812ca58b06cc05d52c3902e1daa960c02f088e038c04e52bf8e321ed295ec4e10d054aee100803904a6085295cc17d02494ade10082d70486085295ac5fb049a187a959c3ab25631884957c7b9102f20cc40b52ab84a20b149559164a55b0b5c34152ab847e46b4193918ea5474a8c1d552a98f7a1c94953c76f04211c86390882d0d054a96356814905fd1f363e6883d0f694a8e1f78f34a543091c129916501023f7a1dcc02500220ee294fc1af025d4a762dd803f09c60eba94dc45d0775194e329864f0e094a6633986df055d4a5e26780f702494a562de82db04294a4e09292918eda1d1640e8744a51f1f3441e8734a51b1b0c3648704a51701141db528982be4a1e35f81378ea2203441c4131826e004c0985285810202ca941c6c70d9e1c12940c0830c0e108423f864f0c4549f61cd927ca4ff17e421b8620a4fb184c0468420a4f70e5c1fd83b8a4f31b7419952778b6219243338704a4eb04b4010927301da02ca939c0ff01fa079a938c64708f90ed61cb83b4a4bb0164015477b84160b8492e47298e521dea937c7790f93202c3e4526d907a1f323e0c39707751c6638c87c0a4c30e5c93050c18bf617e4860477d907a1df2935c71d0f9d1f9e39087e68f87116c1dd47918e421e4238ec71d0f8549a63e888330fc9499e1cb83b8a4cb1884931c7cd107a20523bac83f0ee949862e583ba8f1f040409a4773907a1dca3bfc78f10661dfa316c143028e00aa314c62d0b2e18a292fc145028200aa60dc1710a990e0e1b483828d27024c074468d8d2616643464a5fa4be306c189830714bd306e92f8c1b060a2a0292fc31106060c3c5364c3d868630f292ec1010cd60ab292dc1d503b606ea92cc16d02e2108a92bd257239a11348da5257887610d48de525383ae07740dd525189ba13148eb421184020842927d251249e494c87b82b72329494692882cd056a0b2486a52558dee1bc40b78334a4a70aec16890cca49f493c928d25105820b5c8655251a1ce0af48c9524fa1ae462c16291b0a48b0114922524d808604d2925c4bf09a2425a924c38f09b20ea2923d247249200bc0198f7aa493491c76080391d45491e0188037007a3a92922c4530775) (ReplayFast.packedGroup 6 0x501601e812325234a44109540386ee0dc4140540189de4c7a9ffc4ef07f24fee2eb83daa7ef378c9fd93f6a7fb040c09953fb86ea0dc452586cd1be217cc9fd83f31a754fee1ba837117972f2c527830917b14fe60198d3aa7ef378c6fc837506e2292c9f68de10cba16f43588d3b0066084c9fac76d103a19fa9f6c37306ea0dc415581bf274a19ac6f78d911bf2133c16d803d0b7a084c3b6881d27da1ac45258de2a7e720743b653f19bea094c6b553ef8cba1a029f6c37306ea0aac32c866b0d0237e29f5c66926494f2628b93c8a7d312c4284466f8ce619ba9f3c03d04194f9638992f0a7c71bcc28353e183fa4c4a9efc1d708f94f760ed8550a7b7021c03e8466a7b302bc0fb81baa7af00cc2de82d127ab01a49e9d2a1042549760f3810724b94f460bc86df0a994f3e38786d0a79b031c064802aa5ff07fc97f53cb83fa16029e4c13d0d2e13aa9e3c5bf07594f1692f802b05320bfa969c08104124b4a085c1490a11041e085810703cd4f0e30d8ba2a783186c56153bf86e605bc0f353bd8aca15fa9ddc16f066d4dde0309376a71b08f431f938ca293191c06b847e8cfb452433e53b9a4e2035c323931904d94ede19283830f3e1ea29dac0810c1208f29d9c2c522d54ec63d38384a7371b549cd53af8b8e1a2a9d6c04d04454eae030815ea753184411f5299855e4a6433a854ca74f050417d53a582020aa29d1c39d0736152a9cdc22725fa4e6c19253a1844e4bf29cfc40d273b1bc437a854f03ba11f29cdc79f0f091d6e3a7875aa733010c0595397813a1cf43df539583ee4bb29b5c1fb26d54e4e31e83c908fd4e468fc907509c6479a9c7c74f0f560e129c6c61308f94e2e2ed83daa713079423e5387817a06429c2c1710aca06ea9a8c23d0472184c9a8538384fa18a29c0c71503fe11842bf537f83f615a49b5537d870606443ac87aea6f74d741d6537982d605b401553778276057a9bac669263d4dce310873d10354dc635287048cdf19bc382536f8c6e09829b6c6dd066d4dae389857ea6d3182411d53678b96499a9b2c22706494d8e95e87ad104619329a1c17126854d8602283b4a6bf084c9aec7710f7d14e636a84010a714d6e92f8300a6b31b7c2a85357823205729aac69b027e13b29a9c04301690a9e36c8173054e0ce29a8c1790a9d3f167e2825323094d3e2e483b2a69b04f40af534b80320f6a984c1fb26114d262eb8478a68f05c42a7534583ba03ba9a1c40d0a9d4c462dc930d84a64aec97cd2c30c414bc60fe857ea5cb05e436f854ea5bb0f2423f86ff0a0d4b360f792bd8e1a0e0a95bc019047d4ace04180baa55b1ec441352958ea21eba940c7e70f751d8e3918762a4eb074440952498c7a11fa5abc3c90a0d21360868675055d095e3c08256909717049404849808649d2423c38f25650bd610182f4908b00cc9664841a27e2d5a41fc5b5257920f62de92ac8d2707b4349463b8ada18ea41bc44d26210eee1cd83ba90670e3c986482d871e4b92412c60125e1203612692f8901700f494a47ff8b7a4ada147c39b25b9081e103828e841b0804106438586d20e12130c36f04c108ae102822a845f08141174231840a08c2116c2050459102e1c9840a87830e441e043c787220f1a111c203044508861018220843f080c10f426386de098a203c393080d084e1008212841f080410742158402085214ac20705290a46103829087030da41c0437f86d20dfa1bec36906f90eae1c783aa8f6700fc92443a7871e0e9a1d7c38f075d129e1ca84a687870e441e143c587220f12251c395094512ae1ca84aa894b0e5425245398ada14e23afc7b30ebd1ec63d987b08f331ecc3cc47538f661d4a0e8c80d03a11d6640687588f4b20343ff4741901a1d023a8c80d0ea100363d2800c8ee31e943b8473d8f4a1cf2399c7a50e651e4e3d287928e47202c39148079016201a39dc80b0e751fa640587e8904720944114787904a1e1a3f7c8370fdd1fee42087fa8f3f21043cf478190821e02407c845101d1c9e42287268f3b21143ce4795908a1e5240ec81d1059201640e88048ff320743fc47a3903a1e8a3cdc81d0f35200e41988028fb720cc3ed47d190661f4239cc8330e711fde41f87f68fb320fc3ec4593907a164a38bc83d0e2d1f8641e87e08ddf21343774843908e1bba409c84b0ddd204642486ee901f210c3774593901e164a3b2c8130b251d8e408859283a31d8c0e847618ec207423afc76503a11d6e3af81d08e4f1d6c0e8400d8e4e0032391c72300191c7e38f800c8e371c6c00647178e2e0032951c2010b6a4a8a9a0c0470f810c961b583248a6f15b429b44eb8ade13aa274c56f09d113b62b784ec880b0e4c202440987261022201c393080512a61ca84a8a4971364925533784124cda3e1c3970f854a6e1cb929aa64308249905325873a4c92987c601261d4b861cd92e0a5c70e6c97152e98cea4ba296cc39b25b14a761c7929ca57716e495d529984164a6296fc39b25bd4b3e1c892cea5170e5c945533f8b8a49ea93cc37324f109b61bb826c8473082411c423d841208f211dc209047549161cd9244876f0e5c1db43b3872e0eca212c39b0849107e1cd841e883b0e6c20e42fd86ea0bf2180c375060112ce1ce84b286730dcc19c433386e60cca198c373066108fe104823e8553082c15442ad8416)) (q (ReplayFast.packedGroup 6 0xdc4a1082811c06351432582470bf601341098e2728c61dbc0a794590e62124403154ad86ee0dc432a82809b17133c30ec65b0d05087ea1a837306ea1deca3a93a50cb2169c15982dd1b1635cc72a8e651c4e38e49f683951c06090c10787670ede1db43b58731103a205c6a28033043e38e4121837706e20a0432586550c3a398210fcd3b009a1dcc06d8063043e52b418a867ea95b34ec101837306ea0dc45a08b4f295708641148592843f34ec1bb8371043e0c24593461d8bf618726c5c37506e64e9415980411b16523ea2e88309b170dd41b993a505ba51d432c877b286a523c6be8d8b1ae2132c41e54a7875e109c3154a4386160c5452154698b3251a29f6c37306ee4fb294fc043253d523e1ba8373274a0acca3a865902021deca1a948f0cfe529c0218e8b098a4a7c74e54a78082084c3b787bd075a1a041f78d5ea91f1ac4020837506e64e9415994750b3216843bd94351a760dc4109876f0e621ef4a5583ad0756523ca53804d00ce01a41868315181e17c42498c18a95752ac1ef85f50caa01041d7843f07de356aa55c3ef294d52a60268068a94f353c2658d5ea91f50d4141948f099638b26b5c4591ad552961b983770c124fb2a51c253042152862978408a5874b0c30f4df98c3e37e440d549f9ae60914701549d8ebe1fcc9e4549b80660842a4cc73b2581525e39a926d080d49ae9358406a92b003c93352a1a5424f9aa49c6692639524616882db1b31523e1ba8e350ef6384aa46c21326ba0eaaa45c1ad01755226607830d18a1521e36685f4a90b03dc1b98375286a0ac43358e8aa90703d407b8dbd286a3732a40d2e7075951fe03a80771c0637d4728547d806a0eb49738066a8f70c3418a8b40a8f306c41b054778b8e1a242d38622a8eb0dcc1ba947382020ac2a38c48d078951be09b815ca8db181c96f546b8d1251a62d3862aa8cf171c3445465809e01a2a2cc03d029e4f52a0ec5a70d1550669bd8212a82b013c0a78068a7f31ef41d653f186e60dd473294191c2d4fb60408240a76301d404e4df98ee208426fac37306ee37ce309808d048120fe9f9883e9be31d1c0924ded8c02101a6f5ca9d1bcf379c61447958f2a4ec26f3c309061a31726f2c3c70b1a129a6f0c7210ed9377e95080689b734a841084d918ae203140e8498f931e0c2c4c847238e461dba6b5c60725b134ee6f08d911bca379c69d80470f8237942e28de69a7736e49fc84271bca379c6f58df508be11446b58ded1a7635ac6ef8db927da0acc1064d3b9bbe01dc3b7873b013a038c69d4ddf9b724fc41228dde9bd7109c6f28de728b237cc6dc93ed056637ac6b584531bda37bc9f882471bbd37be2dc8215258649fa6f5d4151b7216e49f682b326193796a2c8df3087a36e402085bf28b237cc6f08d9127da0acca3284d1098a13746f88def1bf20b8c3348de5280250746f582150ede1ef41d583e51a7551966dc80410b7e4fb4159945fa6be0ebaa2ec771042551666dc93ed05665164a328de70b7e010410a876f0f7a5174a328de728be37846c88441085235ac6f68043035e4acaa32d45f1bc2513c6c854638c3e206c3b8820ea8bf51646f08d911b724fb4159842728be379c02387c3089e11746fa8ded1ad616e4a0a8039257601dca30c7670ede1dac936873b102e101c04e848d0c3d517e21394591b724fb415985bf008208543b787bd28bb0eac1f78d3aa8b70564034544f8b8a4d02a1ec0771bc71dbc39d80a09bc337846f18df909c6379c2708df328b2513c3b7873b2879511629d92d89bc71bdc0ec857f0b8637846f194451bcd503e03d86010811378ea27876f0e761cc4a2c8de31b7200f45d48d6b1a76503c1d9844f08b637b46fa945580ee4b02a1bc0770141378ea1b8de2a87f0d046244de19a7636e401e8de127da0acca1f8df328aa513ea2c8db9007a4fb415982150b7e513c6f354599b720dcc1b8941d27e237946ef82451ad6515e0d98360a87f37846dc803d27da0acc69d943f1bce513ca2ac76f0e8e048c0a78de2a89f36e401e93ed0566513c9f38db90b7237d49f88ddf048a35aca29c45f28a31954314544f9b724fb41598212a87f36e401e93ed056616fca1f876f042550fe6dc8de1007a4fb41598747287e0492a26c1b328970dcc1b883609753172c94d4a4597520c3452253f19b7250849b493f0a87f05f41b98371030e50faa24c3fb0765511e21f8620a88b170c26c84cd1be237bca21c6cd288319a4344543f86c23792a1ec5c5287a4a6c22d844f1ad637d46f68077258234ea6f0c0f701ea37bca1a8de0a87b136c2718df11bce50ee1fd94398b8a0ecaa1bc14f1a7550d61b983752867043433a82b0a86317141fd928aa85f1714a16c0450f814cfe023933ea8570c3454154298566083aa13c8170c4150562fd94151bbd50961069413a8260272a11c45f076d1dfe0018005045e1dfc14a541d9b720944121941c98ff31fc1868c18a8430dcc1bb9408a83f2d941848b4aa83b37d46ef936986e60ddc9b4533582464cd4340541b835a0d6aa0cc66b05554fb69f68db8a82f01d4050541586e60ddc2fb85f9048202346f653f7863e17ec98a53eda7da37849fb82b71bc5504e39c876aa49b06bc92654118cd21a42a07c3df01c601b2a06c1b503062b7aa05c37306e20d72a04c0810471501e2e4845b0765) (q (ReplayFast.packedGroup 6 0x1ef45e48e471c0210fc4194e019b360b942718e49099a38fc3348bcd8b861a425d2c5c70d210a3669d820306e60dd41bb8bcd17aa2e9414694aa9793366c02085bf1c2a03d416182130ece1dbc3de8d43294a38041c78d3b0406013438b807b1c7a181c5e483ef07592f2626684df1c7e51147214ad3981a087c0ec81df179235b40da82bd05ca2b4aa5ac4330bf2188210ccd3b04060dcc1bb821895a734ec56982f11add086610c82170eca1c5c2fb806f048152c61b98371165e2cc41a08ac69793303410f8bc905ca52d412194b0a96b087c70b82bd06e65084a538e02a9670bc418d54b1a842380aa57c15100d12f261728bc8a88f171c22c94118c0e18aa715c76f0f7a0eba5e4c373179238ac6ca82bd17aa0c7ca584e2b86e60dc416a8bd517be0cfc59b4bc9979236542718e2309b2382470e4e0f8bf6511a704c6cd0d192f2669d837306ea0dc415e94af296213342718e0905e22f22704ce090b7e01047158e3304a217e421992f904293826a528e0f1c12171ca084e2b9bfe37d471554b1a842364aa57c2bd06e6090ca53c31f165d51f63d8883a981b087c6e18c0d1b7d511622b9444a7db1aec41d87b10709353e3858384981b359c6068d4ea5730b8c1af4c0d981a0dcc1b88dc11b1e137c95c4dc186e60dc40d68360981b36f469d82f106e60dd46e094211b760c7c6064bc9978e2f2419f8b2ca6bf010c958c103025d376e2cb8dcd8b4e1a22569c37306ea0dc45e38bc906822b4a6bec5c30d11353e6de8d3b05e20dd461747e98e521efa2c4c58d0525087e1b98375286a087c2c48dc31ace37346a782b30fd2376c170866b05be363c1589485099a004c0108d7d016634ec06d947d1a6d35f66be85c71b1e00fc0ec81df02fa06e409284610e8a1eec1d7862b0c0e10a46e44d7d9b1e3704a108dbb1bae17ec125843f007e4ac41d747e9843e50d46e685891ace353c1598dc30fd251d46c7837306ea0ac400980f10042362c01f84cb105e1d1c3de8125253a05f46afc42701751fa6a1a8dcd0996196c2d3859927da36ec3f48dd71afa4d7c6af54918e2e1d0a9afc42708c211646e98dc900f6180429784a924d210226bec7e91bae50d46e684cb0cb60acc0028d7d1be31c843dd4d7d8b4e16646e684cb294d357e32a86268fd3169c9f68dbb286a373426585fb0fd20014a418d8f05ba37041258df110571ef421f83ae8fd3169c9f68dbb0bf650d46e684cb0cb60acc6be8d8f05ba370412586831be220ac3f4881709524bdc29684271abd35f62d394351b9a132c32d82b31afa20bc3414d7d8cb635f295cd4571ba5353ea1a837306ea0dc415493a5055603c4335835d1a9d35f63de8d7d084e4a726f8c819288d35f626687e90f7a12a494e852d1abf10cc96c8dc89a9f376c6e68dc31b1e3704271803f06e60dc416c8d8b17ae2f9441783411be1162610f85890b76370a2c4c21f286a0dcc1ba8dc31bb619ac15882ab05c203c46e68d8f099a00fc2db85b30b0e162469d820306e60dd433582ab0566359c6eb8dbf294a36ec6a787430fc212a42968d6b1b9201ec38b804d1a6d353e09181532972374210fd4350506087c2d985bf0b7a16e46b98e5527e2399473082b305be0b8433594a51c4e38e46ce8e03007a521412193e70ede1d1c6a784c3297239626a7c123029e351210fd435043e52bc02094b11a9e35f46b180f7099a357c6b794b304261dbc3a38123029e34ba6afd4af043e52c46a78d63286a35f402094b69a9f52446a786b126be4ae46af842706e60dd415982a91d17004c01080b69abf50d4745948526be109c020837306ea084c3b78747024604940be94b5056219ac6af814f1c694ae6213804106e60dd427182db04261dbc3b68747103a1a0432c82b101e24ae4a5a535f808252ec16d935f253952ee02094351d160ebc3df8771008252cc1094e8b89b2133474086cd1d15353ea1a8d4f099a138c74585c31c5b19ac3444d4f808250d4a5e82db04261dbc3a387bd253a52ec0be9297024e38b40a78d4ea97b0104a4294b304261dbc3a387bd024a0ebc0be94bb884e02e2a5ac013004202d2a59c37306ea0acc16782ab0cd638d2a48cd99286a369402094911b360b24109876d103a52cc6da84cb0cb620f2a59cd9b05920dcc1ba866b0562366ca568db104a20084009837706e2508414080b71b26192c21385fb28c55246a1a837306ea524433582df055552466d280411b6a524426582130ede1ef41d78427295a36c405c8449036636b2a58d4af043e50d4a598da5296a50d46d2866b2962170c25f94b91b5152ce69d94bb01b652bc0209435059e084c3b7876d0e8e1cc440e94b3297a52fca6184cd1a9d530e69d804101b60b3c109876f0e6252cc3de874729860ebaa42c0f12909530e21382cf008250d41b983751a9e357c07b866b024a0ac40be80132983008405d54bfa86a138c6a780f70cb6048c340837506e230561868315182952f669d804101b60b3c109876f0e6252cc69754bba95e087c06d94351b3234ec7168d41099a51f2a5cc6cd0d1152de16d94b6a96b36d426594b181b634ec699947d809a0fbca3e54af843e0a0c6b98d9d296252d4a5754b78426196c2678de0a96b036c14194b1007a34ec71382130ede1cc46a294b3809a053c03154b185660b6c9f854afa95a398401e8d3b06ee) (ReplayFast.packedGroup 6 0x548e0199522a8c716e4a3145878cc6161aa23c42d288d211e2db8846aa771a94a9d54f380ea53caa5fc513297d362e16c8d8a9b330b146cc4e8580723a12417c5b5105d391e0178e46a8b30b3ca2c537783e24ddaa9fc4d72a7d534e2df94d2a94700e4a51550b807a542aaa9c5c70c4951861009460a52300dc94854cd80765332a5ac5b7296936461b78d90a7ef092c9fb453982d214e2aa6c5bf2a9955061269540aaa30514180554f869a4b323bfc0410efd4fa635293e8a77b07ec9de538583f64e129a1c567268520de1c78836901708044055249819a4922aa6c0410755552e4928913068222aaaa4c35d2a8f0d940b78338aa8b011422992b2aa8716fc26f94d2aa8301d42fd822caa7f16ec1f883acaa7b14ec211553b8b5e16b4316802b07a2141aa9cc41101a211eaa9bc5d30baa1c12a59c2b729650bde34c82f6aa6b15949b5553383f615eaa98c2cf05a63bd2900c05907ad3d6e7ad83ef07d248027adcf5b07c23d4aa97c1db03aa06daa96c567097154ae02b81e6aa5304cc0db552783ee03240f3552581ea2f22829d053058a0b0c8465053a0a60b6c8cd55239b72018aa90c66f055d547e06681e6911b07cc0ae488b911622342d8498983de07d40f989889007200c3f2551d8942155c84b551b8c7e16c29cfc563081a4e7ca8cc57f03a6075c2a786fb08f9534e02094d2aa2f020411f551583f20e2aa89c65d0525544625e8cf48d1719ac3454bc9807a2f22a87c1ad264d54362e394e0aa170b3c1095509864e0d8aa2bc52f28ae528297ac01324cd2096100880b25ea2092a0ac0312829541e0d69398a98300f4a60550587be499aa81c4cf0d0154060d68130a9ff1dcc39554fd8202010c099541980825062a7dc081047953e639987caa7ab00cc02693d4a84717240229422a9ef011493354f58042004409754f38492062405054f1809a2112a77c7bf0e7a4ec2a76c46f29b553ae3c58290a9d3198c1788292a9cf182411f54e588de1012a71c101055d53863048624a9bf00e410854dd8cd6040417082ae9b2b16fc6ca54db80aa17441e254d98e3e1f4470f405180a21c5aa6bc45b29ab17249a054d3875e4d746ca54d1811a184c21254cf803202ca6cdc0411b35533622583aea9970404099536f818a4dbaa64c5210fee1eda3b1c0f70cb61d8aa63c7390e5d5316386837ea987040c25a52e9873a4ba2a60c2db042552fe34b870b297b0c541c294bb8f5620d435f54b98dbe05e419b54b7820e4c729a2c1d32689529602a8220a94301dc21c94a0a8c3094c405545f848a3c5aa2ed45d058a0b1c760545d9d8e0b6c77054578b1e12a2a23c0770bf25182a21c5d707b13a161278e84a54f1cec95353f9864e4c629bec2d7049e085298ac327047d4a4e2949312a5230b640c19296a4cb195430486269d3b1aa42d84e8585aa060c94982149cbb181c2104e498c26108a723c44701c6028a721c0770876027271fc1710aa138f600392c09c6b10bc2034e33864e0aba70fc0770bf2387a718c17d0ad520be16c8d8b030620bc3a392969c4317ec12693148ecb1ca43b24e1f8876101a70dd45d0fd5385632d80f70402094c16d880b0ece1db43f0881d1c03129c34084e51bfb1ac4295410b8d5a042a6cac04104291e4603b85f908764994203477f807200cc758458781f60af414a8d950429081e3bf8587041e1d9c3be878b040d1dfe148877f0f221db410641358086530409a4dad9b2a084a6d2c213044636863ba87689b2714ec99242078522081c2c7800b045d2b4e2df8a678082084a146cc0d043e0dcc1b88ad3051a385c6b98d9d007a0b0c07a8a671cb2364c6cc8e651b421d9c10985b91cc21b3432a94ad06c202bca3b4da19a761dcc3c582930b1a088c0268d449b3316f432e8213052636563c587669b27087c6b6ce171a7630261788e2694cf35cc10f8e1714ce36741b9837109aa515c72e4a679b3a34ec1ba8e2705e2299a146cad3181a087c69d80410b7e0a346b68d63058603d46048d6e94cf054c5334c0985e2084c3b387730f160a4c2c68223009a34ba146c28d1812137c26e84c509a236d46d28d3f1b5130261468c09099a1364271944d1d3a3a147478d3f8b86510a604d44d1b592eae0f7937c851b50841468d93284237f46ff80f5058616fc02082130ede1d1c091814f1a790a362df8041051a2eac6ca8e2305b6084c3b793f907de34fa5d5c28d181236641468d3b17560bc471a4d998b7e0104109865d1bc135c622c865525ad302616282c31b690a361468c091b2a34ec5d582f11b3130262df80411a760dcc1b88d71058603d45d582f106c205f40d981251c621d1421887bb075d2eae1b9837506ee30245d58227168d35c62df804106e60dc41ae8361056606cc70f843128bd0a361468e1b1b420b0c07a85bf00820dcc1b88d70851b0a34a238db11c4216fc02082c3042603d43b78747024638cc0a78d5a9ae30d840be8bc9a5220492146c5bf0082091c1468d9510561d9c3b787e10f7a0ebc21384491b5a06cc2b5852d0a76369407d8bc8905716fc0208210851b091c2df8041071e20ac6b88e010586085414687669c0316fc0208e1f0892366e95483ae9ae30dcc1b881b306bd20ae12385bf00820acc10a882b0edd2f2633184a895a7303410f8ad31c2a38e46cd8d71008216fc16182130ede)))) (q (q (ReplayFast.packedGroup 6 0x2ba6582848316192b2e565834d06822d42565cacb067e2ba2609c30d182555ee563957b147d316e7f1842f23992bc662e8c5515e229e462d8c110e1204640f5830d2c01289e2448b029437286c51351719fd645c412290f4ac931c2cb248384acd3041c25a56678b7253c250dc315143558d6113936e99f307f40774ca999f258d4651851119515606ac08a32accb425c2659084acc716fcacd56618e1a0e12b2fc5bf28b9298e185831514c559760f9815aacb704040975659862a0c2c43d565788c203bab2ac15120b5594e386864ca6c71c349b15651860257c4b26964f814e02b492f52a7848a4a9ab26c1d503c203bab25c5c10c4d2b961cc839707f9289e5728309144d302e0f981ef144d29ce5398309181530e6562830918715926a3e86bcac8f01541114345868a2bd29a3c565268d26860f981eb134156be301862297b304bc17249db87b214224dfcbd914ed043608684b8933b3cec1f291be931b26344ce89db062626424cec30f062226724c6cc05137e0c544c649cdab5e16024e4c699061652ea4c7c9cd131e0c5418689c8939b276c4ce8309139959160fd85809b7336e403451079dde0fa48835643802a008c05a55d3879a016a5ecc31317b156f614d867694e31bec37f95d2943728741858a1a94bb29c41858a5c820b0414ade43818e1a0e02b20c70b070158fe21a9086ac7b033423d54bb8e1652ea63fca6b061629fa61bcc3718fd58ee01992cb041958e6aa893c4ac6f061404f56358a3a145c64e4cf995122a2c2878a90955b2ab428a851f0a3633e2556caad1566143455c56338b8657bab18c5c52bdd58be2ec83d4ac5b007400c800f24be016a610c13d02763082b15c33d06962bb2b14c3150622293ab13c5c12bdd58962db956aabf7168cafd56238c161082b10c0450165587e02b83d8ac3b183411e561b8112079ab0cc1970175585e00780190175581e02180bb004204baacec29f2b391d2eb03874aac2b00641ec5613873a4f444be56118c1a08eab07c7f10f5d51bea3786be95c7045c08d8ae2ac1b07ac9ab556786ae0a7cab3479782761a643cb560b860a2d02b04c01d07b1581e0b28726ac0b16842d38648ac0715c429c86d51085063e0f583810f561ebc3a78759031d580609d86992b9d57fe1878c04abfb075428255fb8b521922afcc529279557de0ed8338abeb0f2428055f38c061892af8c20b05f9063e0c7815c90871fec42155ef8ba617d2a8dc6432a3557b614f8334a133426425f9086abd7005c01280baabd315a497855e78e0649cc09755e58d0a4f3aaf1c17906c104de09b888cabc357845ba8a3f0a362e4aaf0d5e10a3e14745b655e19466146451c55df808604baaeec29b05f9576e2828501028e0f62a0fcb5b06122d0a5ccc39d07321402563d47b283d2346105839d0cea16c2467c8cf11a216c2515c29b05fd285e18580a28a27285c289850d1725285e5c6851917311b065638a2b1472047450b46bd8d821b9435e55d981b2079aa94c5072a521402aebc085047957566588ca50cf62fb2ae9c55103b61422ae8d5d1062a0c4451555d194620c4c59855cfa8de1aeaae6c3270475572e2919312ab3304fc2754acdab322b3456e5599822e04645fc4acd82362c4a563d599159a2b1aaccc11702322cda0e3c1c72b3157261a982b105d1561eac394a4ab8f15fcae2c1d30a99570e25084ea986f0c541848c3696f312242478b78aa53050c25c416d804205b4a9450d183b60bfa17bc13b05ed1c6e033872d0e3505d62a7854902ea4c72276c69709d9414e82990d0a7a74f4c03155c180820ebaadfc2e9053a0d823adc75b02b956f608481e6ab6f0334adb55bb8d3204ec94455b9861e0c2459655b780fe020ca8f959308f5495e92b8fe31fae10cc7ed55b59f6252947f755b382be04dc35d414982920c02ad8c9c509162fd2a2ec04128b952962e894a4ab5f075428355ad83aa1602ac8c1092b215176954954ca54f00e495393b0813f00e4953809e838f517476d82c31e51065619382e88327064c0e08194831f071c0c755ab85b6138ca6955a9950a313418a8c8eab4f0c9c1b055a5ab4a30145e7830d14ad5696ad28313060e29aaad2cc37060a2b02885d0d907de3b8a556c5130a322ab2868d10b20460b1c868558b80fe562aad1c1b308c55586ab0910308823e9aad0c61b1921567eacf83f307da3b9aacfceef07de43faacec17906714a1e34c928726ed566e026956aab33517477a54bba9760e02acbc67b023614748505595a63a1532ac9c05909ee0f6aac8c329055d1e5e3a78797106a0bdc0ae82c70d75563e3958066aaeb1a6409d9274a99f003ca674b4baaea2d2c1818b64aaff4364abf8ee2ab1b0c9ca8b558b833602caac4c433105955be021956eab0f1de43e492ceab0b01fc0cd80baab073bd41f2910aab032dd418a8b5aaaff0f9486d557d97260c545b0557b861628b2abcc0311dcd55de196823eaaeb0c1c1888b40aae704041565571836602e2ab7c1ad025a55b601080b2959b046c56640a38d321afa04fc0a30006027aab5c03500ce55a6973882caacf05bc19a556588ae4b7aab1cb67067a2d62ab0c43f088e3e7aaafc081016d04d60d78134a9235244092555d8cf62e8a91ad223246a10d480a555b83ee06d2aacc65d01ea0a52aabc12500160282aaac0f52a25) (ReplayFast.packedGroup 6 0x5442b90ce11267e399ab8fc7130af15c761ef8e111cce15c42b7871d2e330fdc6b08e732e2b013c1e154d5808e172422887c09abf53546af8e7ea9ab3844733842d085653526afd7151abe3632b8ace111cce111c22294d59d42535c74f4d5f884e384473380831abe06bc74f844329aa3a826afce111cce011c6af4e119bba3584b8a85bf2e325174b8b80db01c638446c640bb835a02eab8dc0431c955c5e2b89716ae3310a473f8441087a10fc6c68e9f1d42010c0d780baae2f5534b7c8498a7cf15c49f34e4b835e4aca708d7151c9652341598e109c97109c21e9717017138462df80350ada0eac3dd88052ade392c1a782431c22157c9939717835e3a7ab8ac3ef07e6399c99f8e98ae27198c1495711898a534a204c5f908115c3e0178066a9d7114496b420785e2083410387670b1e53aa943c3750d461c12724c51f250d17960468e488bbb17942ee85b0ae1b5c24660849513d64bc4066970b8dea11fab84c7130c7a15fc0eb847eae0f005401180b6ae075c0c16d82c520a137866f08212ae0b1aa428353a9865e4ea2b81d021058e433ab80c4e72b0d5bfe22d94488cdb19c43368704adfb131c87e51138996444ab7dc2db17914f9eaa696f9092d044e031811327cd5be63ed87b8adef199c3328704adeb04a40959332870707d419f83829c5f38bc0f356f38b8217d234fc69f0d3a16c29bbc1f506124e3c9bb56f1a71e0572b77c6092a2d5bb638893aaadd747448ed84cb23715ba634b85170d7d5b9e1e48b572dcb078423f528f9c864a3c70f56e3827a1a5c38583850f561d3c3f78835111a4f2426786ba89db04f428b84eca7734ee414053ab86b2545294ac1f12755364694a96608a6b18dc1b7856d0f561ebc3d387ef1b22203c29a84ea80db1a84283406b80da000403556e186ae4eeab6fc0452dbb171493356db825602c40de56d98c0e1092b6bc5db0e0956c6a9b85f4976f18cc31a8bb697d71724933499d933a471a5f3cbeb17ce270424489c297cf12542468be697d756c45f556d580ae0f5ab69d2ff05015b460fa8382ad9f1bcc98456cd83ea52eab65c5a50b3a17d26e6c5c71b9a189261ec39b072e16a42cd862508c52f562d085f4867b30f45ea8b37067a2d4a5eac349067e2f5261ecb61187a2f7ab64c5692a6558262d29608ad8f2ddc5f6834918a55b169998280a76f2304461802a9b4b16542cf86248f3f0f6c02b847c876b0c3c1848da4864b011c1da41c38c0a18920e0c33f044e1c3431a81c104c2070c0e493b683831e143c1879f0f4e0c940e092bc824f1c3c2c04121824e001409056c384020134391c72304195b062e4845b0c4540061cc90009b1716d46c5482f806e20ba9afc1af26bd2d4630b8b50934307c44d056278c9e589a515c6a71455577635395dcad7f1a8c0a442f7861a0bdaacec6d92b3954fe01a953ea94716e4a5155f98e1e57e2ab3c6d92acd5af63568148a7d3050c9f4484b8736212a70ac4cf1c2949761cc925cad77111c2168fdaa00317642d84ff1a00210fc223842d1fe15ac6b58843f088e3f5ab58d1bd08823f8ab4fc25321715a6e21691b4a9df53bc1d55425807250928b8cf9722e14ace22b92b29f7b3ef4129824d21793ef67df82471f3d25de4b88977094225927cbcf971f794006800842f08824832800cff9085240027cbc255049609447cb4fbdad363e741238fbcad37094cb5845d38ba6192257bc841227e136425f909a82bf057c94a837c944f289c57b4fc3ad3e3f0cb4d82491f46132c7d44fc3849e090c7e184cb1f9152362df804129195ade2678ff2ad3f5a7c121824f1f7d5a2eb5b968b205d5ade26584e3204d5ace12288248177020c22c80baad5f5accb574affad6e5ad257bcaf915fe121457b56b983fa4bb2b54d6a92cc145862fc85fb22c15ade85c824d1f35063e08c818ead6b43947f1824522d15ac6126825521755a06b589680ad673f14862824d1f495ac612682531dbd5abe8c2900d048a4462526c80d149a5502b56c04d2c755aae09782e8ad534ab4b2956a7819603bab52c4dd075d52fe0f994be9bdb01ec6f65025a04a405ab51c4c309aa48f2b50c4db09a6130484b569fa17a09247cf569d84863aa2b4dd0c9217a132c861569984923b7ab4bd1132056133c88e537b9b2a16fc020937aad2b12fc88b50af809a013c8575693a0ba41ac2659062ad2336549ae954cacb70bb4b2d82e6ad1f5a3c27184cd23ad5a3e8df84cf236d5a36b468ecd1da6132c76d568dad1a138c2668f6ead1b3d5c2678f50a04b53b4812568b899a445ab44c65d0d055a1e21f9624ad0b43f481084cf2209548e0269522ad0718fc96c963cad033aa41238ea494cb0c2c532545f9d7a517c779567f809a4b2a7e2c2471f8959f6026967b8b724b2ab3cd029029e4382965c0332596084ab3bd083029e46e2b3ad10322f2090c8f55673897e135c7b75671848647da91fd23f2436488c2609214a47f59c425f84d7247d59c692184cb247159be2fc930c9f67013c0268fb2a28f013c0269146acdb094c97c410d8cea0432a12c075048a5092b35c03d1d9932a62dc8212987717ec126807526e602725a8c5b725d52c3678382471dc52c168ae824721b12bbe6438a850a3a323a574c24728c52b2e5658aef16b60d1c61d4aad955a32a2563cac71461289e574848f144d)) (q (ReplayFast.packedGroup 6 0x96c6f48e19058a561c6548e4f0ede1c744038e5b09a6386a5cbce630ae22e2c2b6856f081a372c5b883c9172d200673185710ada38ec1288b8b273e2e7a3fbc0830752073c72f859725be170473184431006395c6e284970ae215bc6e5871d1cb6134c70d88010fb21fdc24c852101b6054405b80431b3d1c761fc871c9b97165c2d985710ade393c8a4804f29f60f0c70287c50bf6091ca1340bb808602ea6d1cd350a46321a6b4c083008602da6acc083016d3536159948c9a6b15bc65e43a7a6be368a0e7c3a9092e16642cb85c11ab21ed43df83a724da1dc40e78d5d1a7210fc6968041094a35346a8853b288a4c9469894611a69073e2a987b70fb21ed493687730b2e16cc2b880351bf6073c21f8d2d0932038c6ea8d691b9e51146e54dd581b61ed49368d2d0b6600d46fd85990b2e5174a46824705b637646bf8dd51ac937666ec8da3288a369a6eccdb7010602047034dd59b2635ea6dbc1af2731357e32e82c50521073e2cb86ed0ae215b40e786e71abe3764b8b93e701c636dc32684050806207c003807b0b161e0c13082211bed35662d98d59006a20b46fd92fb1bb135666ae8d3900824bea1d3c7bb100a0e9c6ae8d59087e137470d43a78f6a1c642cc85b30ae215bc01a8dfb074e135c26e84e31d223a1c6d794012e2a39b21d3c5b3006a37ec3dd88050ada39cc1d38dd90ab63a6a1d3c0350f7620143df87710f6a49b421f8d2d1c360e9c6ea8daf1cf2036c07192a31b0a391404195069ce71eec4028e7f087e386c7398dd49cff16cc01a8dfb1abe3764739c2db2919399e26584a29c970bc4a894e1b8ada156a6ecc43d1bb137ee2658dfa9bb311042148dd89bf70eb494084a29bb3165c2e08db79d36362473e94451d11128e2b6856f0cb6128a6afc5c11bb10e9e2b884992df20e9a24bc5970b82125c7318d5f088e110c2168d751cbe394ca228e571b1a1f844148db71bbb06bc0d98d9f1b1638ea6dbc597288a395c6c687eb0ee217047318dc5256600b40218d9f05b632a26c6c65b0ada15bc25580f101ee4a7c6cf4d5f892e357c6b0ce4f07d2351a401c56d0ade196c2638d611006128a6b0c56d098e156a6afc4971b8a16cc6b08e571b1a367c26782db1abe00f470d4d8d892e358472b85c11cc637142cb85b31a8e00cc6c68d751b6e1d9c9648211042638ec12382c51c0a563470c4db78086196c2b6856f24da1f8469684a31ca6131c7258e5e9b1b00cc32d856d0ade038c12994a30ece1dbc3f0873b0956002c04e4d61892e0f7c38e8e5b07e6351a38ec5990b2a358224bc5c107be0fbc1f683e1092e1c746aa85990b2a34e46a48041094a35446b0c4ef07b61f9600d931c894b15b42b784cb0cb61294419471d8b823572252d2810945125e21f8d5c87531f941d4871d1b6e15b42b784971cce00fc220843d087e10a46c68e9f1d4239fc30394451d1a03dc26684a50fce1eec1d685bf1bb9125e1d484270e3a36dc2e28d61285e36342238445092e3a8474f8e8d2dfe37ec74c4e3781c65c3a6fdc56f02a2130c2908d5f0fc21fd224bc3a9084e111c21784451d4239fc74f86072a7a00443e043a99ac238dc1d48e670fca1c746db85710ada00c473984970932192c0718d8d1bba0b3ca6487d51bf61cb43b4950b19521614750840329d639fa6fdc14f006201a40268dfa9ce71f7c39987d724da38dc38e8db7029e00c41d48e670fca15c42b6941500d601a473980e3000e0fdc6c6840526c2114c73f54c98ee21ccc01882cf195250547508e7307ee508a947c07d010611f2696c5710ada17e420147f980ce1ece39987de875338dc38e8db70fca1ecc1d48e988f6715bc26c87b302a653221d4c3a90fca15c42b783f91ce6358402783c30e321ed4aa68ddc87531c746db803f0fca1fe474c83a90b660eac3df87711bba542c71b47f98fca1c746db856f09b21ecc3dd87f90a42054c71b43a98e3a36dc3f2928f1d1a00fc6968e9f09be0ea43da87190ade5c7473984ef193934b638e8db70fca4a3c7468d2d0ae215b42b795050f6a1edc38c87d9092e192cb8c971d1ce613bc2b18ca6ae3b15bc9678dfaae3315b42b78c8b191214f42b995118a4a56c2a82c71d1b6e1f949478e8d007e34b42b8856d25f60eac75085852a0a11542308e7f1b1a100c3e787d90932038c6b055058ada15bc6458c890a7a15cc29284f10ca656c2947c03f099a0ea49408d5e8fcb1f9473383ef1ac11f961ef871d1b6e15c46b083e907e600c47398e990b8a175c933800f008a0f6c6c68ddd09de038c74687e51abe1324a1c8e9f08b6113c7508e7f1c23094c94747e58e3a36dc2e292671bba01146c687eb0fca1dc43e894a31c6e50e4750950b08b611442c28e9f294239fa6afc56d0ade03dc252471d9c22399c02385c52a0a38447338d5f2a2239fcb9087d70ae2126438e8ea11c22399ca298d6101c6363238ece111cce1714a888e7f1abe011c2b8856d0ade17e420187cf0e3a5c74b8c9266ae3b384473385c52e395c8e22f80b8ae4315c42b6926d080610142fc80771d42514c6c6571d808e5412a88ce111cce011ca8894d7089e3a84192971d1bba1da4a518e4b1b1957162e287c0aa2354447088e67008e4cfc2bc95330af61bc495895c4aa233a7c7088e67008e15b42b797211d3215e4a99857b0de64ac40ea8e8d0a0a) (q (ReplayFast.packedGroup 6 0x37ec6a34801806a16ec6fd47c5875e11d62b6856f1a19106e1d785710ada15bc20d8475198e338c653848f092234249248a0688eb0ebc2b8856f19d20ebc20d853b039e0ecc1d48565094a15d42b784150f8a18f423a8623100232742478cf69003200421f84471cae35d42678d9f0086579a400ce6309963a223e2c56f08fe03345058491195513de64e849113f912962b78ccc88370ebc2b6856f08361294663441b883612962a1853b075e073c1d485750766107423985d72b26079c6938a3d006a346a20ec5d707a9106e1d7856d0ade329c24784911a1209f450343af839e106c25283af173a1f1420e84230022021c29183b71a4e200423f857509ed200637a86fb0c7a54423e2c3af0ae215bc213844f08ae35d440083df07f2393c6a380e3009e12643e283c29003113c1d784a51002073c2b685250bea32b42eb8d6090030ebc252841b089e115473184570ae215b44008411011a3ef45c34b9d875e129420d81cf03ba022c2118425089e11542918b9d1003398c292827304f608f4b5e8800973b1494af785f5172f175c23f43af894a106c0e78575075e077404584250a4614945cb856d075212942918525083615d41d7808b195a0fbc212850b039e13bc1e98b9d155e33fc27c85f5062a09ec6374b9d8996354227cc6eb038a07343739288875f12941d784ef0ada148c65683e107de35221d7c4a508360ea42b683af25b2107427c84cb197e148c2208c9f1a3a0f8427b8d7889f315b46948d7f09ee110473583e10a46322a1d7c3af094a106c0e783a909f2132c694839b0a4614942b494f50fa610942d984f70a1207845cbc47f0c7a57ba27bc4f708e6079a27cc56d1a010ebe1d485bb094a106c27c842708ae2e5c26584a30fce1eec94e83af007635925cbc45508ae109c1d48da71afe3a2494e87bf0ee251846e744f98ada4b64211808709f2369c6bf84e3088232fa27cc5bb0996128c3f387bb09f2110401d83ae89f316ec6b28d1d007e079c6fd84f707c235e2252c41b0a7615042a184a50ac62e5c20b85230aea15cc29285650736073c1d484f90fa616cc3e7802d147a56c431e8704947b16ec6948d1b07de37ea3e7c7d30b6618b409785090202175c51e44f9875216ec1cd81cf0f9e10fc6908b9d09c600fc1d6849109f218ac69544f9ab6218f438284f90b66547c4334b9d9a3e2e74ad84d218f6a1f846908e671b4d34863da87e109c6128c3158e888f9f0e6c0e783a90f9e138c94e8c87128a1ed41f085b30fc2128c6948e6b08e21c123e7cda71a3e132cad889450c7a1f3a5cecd1f087e11046d98d650ca613d42d992492c852e5e0e7841b094a158c2a0839b08424b7c4028023087e11046c48d1d0b66194c3114a3d8cee16c2252c5630949200ea9b85b0894b150429d841b0736073c1d484a52892349c72b84cf1b3e148c2b985250aca56c4a7a84210c7a1c142d987d3802a009c09744a58a82106c1cd81cf0a4615cc29285650766349cad895370caa129440289450c7a4dc42d844a59cc6111c3e98d748837073c2b8859f0c0e129429d841b0826105440288030a46149464984910bea09f44f9480390060ea44028447087e073c2cf85230a4a0ecc6ba8e570bea133c6cf827d1b6d20162b88cba9007073c1d48e892892398c2dd88031bf600d46ae480387de3572252c60b0c0e183c40284a5039e51247318d2b075215b429185730e0a13c427a8e891ce2357426583e5193d12962cf8803094920162b8856d081e33b2401c64b039e148c29285f4894b182c309860f0b3e073c1d485230ae614942fa827b2d7a1294400844f076512962da84a51a72348401a83ef0e0a37ec2788dce894b10fc02093e7094a0f841f78d5109de3522400c56d1c0a38a46e28247173a51ec51e47f789de14eca9e85a709651f8ea8d847908fe020c06a802a8fbf1c3c2bc47db9b5e136c74847d789a613846d547c58fb61f121d3cd7b1cf20e9c73a47d58c7a4c0a3e9c27d01711f3e38285b38d4a3a720e7c5c5039d157e74384ef1d21127600d812e892f11ccb0f41cf8b2e0ea42b88497039e157c2d984270b82398c223842d1aea394ca228e571b1a1fac3f187e10ee21f644148ddd1b8a1f4c24e861b1016367c02192b28b6717042d9471d83620b7409845b38abe073c1d484970b2e16cc2b88e630e3a1f3c3b387d7102a126406d8dc50fbe115c7298d2d0bf21f543c987dd1c7606cc3fb82471c0a545c993831d064e367c70c97032ab11fde71482d1041d1f7e06d87cf105220543e98e530bf255c471d87dd84a24bda3e9c0db0b2e511472b8ddd01711f3e2cb926d0fc234b472994451b1a395a38ec1cf1aea073c73183a9092e16642b8871d09321f7c39e87711b8a094c01c92bb28c24ec495182b3058a367c7028e3b1c320404719471d839e1f4a2afc1cf075215b472f85c11cc6371422187cf1aea1c7440c881b100e1dc42af92bb28c205f415981311b3d1c766e285c11cc6094c24b84431006395c2d985710ade18842c587d309321f5c3ee8719100a0f0470d8e4f09a61c7472d47d381c6351a3e7c1cf0752125c2e08e631cbe110c2b8856d0fee394c2318d2d0fa61f3c40287d90abe12640be80db01711fde0e78d47039e0ea472f85c11cc6110c4018e571b8a125c2cb856f00661fdc4008b97048e381498c94fb064e) (ReplayFast.packedGroup 6 0x15b465686d7141e12543e2863d1a291f161ce866d08fe11f425984b907a6103c01385b08e9b13e40e786f50dee1c3c2bb87130dae041c23f84b50abf0f4c2fa44f9817a15b40eb85810e2632b436b80cd09ef283c24a8d1488eb103c2d841cb8396395c2718da68397132c0e543af88f211ec37f83a183c214220e5c4cf1b3d0636a2392ba82b705e49ac40bd875e02f40ad8529031a15c42b78cab19d24e7c666848f0922343c3ea8a0a831b02f423a415b817a11d405e856f07864e7c666815b017a0ebc0e783a9078606341d39449075e073c72983f9085a11e4731863d2b5d06361e183af0ade0fe423c963d0c7a27f42498cf682b702f41d7856f02b615cc23a8563199a15c42b78cab19d2124427c93031415056e05e8475075e056c9ce951882b70f0c05ec52509ee073c28583af0a461f8c05e815b0ae2157c679415b88fa11e40eb83d30afe1c4c2fa40bd8fc6142c1d785230a4a13dc1d0856d0aa6158c2b48cad0dae4c0c05e87c5157e2c7408c87e7062a09ec63e40bd8ada072c0e281cd157a2c6c506811900c2056c3a680bd17c606323f1c1cf0a46149435647c58ada2afc68a87c5092a31f413c8a0e8daf15c42b68cec8d5b1944af745dd885a398a1d3c43d0996110421484e3074d0e860e785230a4a0ebc2b885dd07421bd438985f50bae11e465d848f19e10e8627b85250a1615b41d08cd1277a335c54f8b0702321f9c18696bd185510ae3568300874317740e78523076613dc29283af075215c42b683a11ca610b4217842b1cc635d472f96270dae15ac0d78d9f099e395c277847919d91b5e29183b31a4e4ef431596070db6367c38284cf09e2395a2eec5230a4a0ebc2b8856d195a326c2ee939d09f24f7c2bf45dd8a4614942b88c9b0ada32b41d7857309f24e242b88c9b075e1b5c49f81cf0bba13e43f184790db60f4c2d847e3875e13e423c84f50e091b5e1ce8399125e29c423c45dd8ae21a9436b870509f2326a27bc5250a460ebc28581cf0ae215b427b85730bba324c64f893112661f8c1b884f908f213d41e9886e8bbb13dc2b685dd1006158c13c827b134f27fc24a8cfc90071774401827904f627ac24a8cc0900713dc2b985dd075e149440181cf0a460dc424884f90ada11e4981839909ea0f4c4ff886710df1c14425c6d70db616c2401c5711966124413c89f28bbb13dc29285710f8e158c6628ce1075e149427b85230ae6124427c9303140913e60e786fb0e0618f4ad844f78a4a4bfc3e3857109ee4e7c67044f78a16148c29292ff0fc60ebc27c81cf0ae2123c248886f109615fc97881d71402128e31e847c875f142c0e783af094613dc29192ff0a4a269c2ee87c710061f8e3f18ca2900715c42478491100621be4f993e519b9200e1cd8415109615fc97881d303b2219c50088030bbe4b6c2a6484b8dea1c4c50085f5019a2e5a3f1c6eb038a1b9c54494bd189d177628583af094613dc29192ff039e0ecc1d489d70bba279454987e7061a0c54b5e8c0e8bbb0ea41d781cf094613dc29183b313ae142c29289a70736123c24883a11cbe367c2638443088a395c73185dd09de040c3038d6b0086212c96f84ad019a5c2443787e293cb148c2928cb0934f073c1d983a909f2275c54f92ff0736073c2b8856d038a073437389a7199e32e462e8951082a16ccb788309029230a24d3c7e7061a0c54b5e8c1089f34bfc0e785711966321c6618a9718aa5c3418a83d309f217d403093e513d525262de84c705ae18722eecd751b120fec9a744f78ade27d42ee8c9d09460ebc2ee8d3513ea15bc247894925e213da4a4c56f0e2633da2eec9f50786128c1d7839b039e0ea42b6856f0766275c6fe89a71292331c6658c89082a1c3c363857f25e207644f68495199218f42ee86d70e09269e2b6856f0a561c3c2bf92f103f6269c65389e515fa105c04a85591b0a4d4c6d749a78ade12441d089a70ab2397a4fac529075e4bfc28583a90ade2e1c4fa8d110ade2aec5578c78970f15bc67d49f587f6275a400c56f0ae21c3c29492f1192a12444fa44a38ae215bc40084a3081a33a2557c3150fcd2006251840d0ae220042928cf2947b3694b79480387361514256880293af138c2708e5e9003128c20683af0a1615c42918ce10abf4bfc1d48571100231ac64d831509f21f9c1f4855e900315c455544a3875e142c2b684750946148c97f87c7157e15b465692ff0736073c2b8856d100225e4675840f0b662abc51e89d6955f5c24af78d1308fe12540668a0c947b4bfc2b68c7b0ae233ac0e786e707a617d49f293771419275e0a48c32900315b440084f9061a0c54b5e8c1690030ea41cd856d07d201842af87e7061a0c5460b89d70d5a59423f3c6eb038a0734373946e8abf1384267855f1cd91f1e28586eb0ada07143738cff155e52f463747c58dd6071437383150d7e51f4b304583819a11fa251c52508e9106e0239266878319b425943af8ada15bc1d783c10ac634321e0c41b0be20f021e1c5710ade33a21e0c41b039e1f1429d944907f20f7c2b8856f0782395c6a88e6b006a013c1e187190f6a4bec96b8e8887830ea420d83f9039e51241ef856d0ade196c2c183c10f961f1c39987e7094612ac26584cf000a00246a38d9f00ce036c0718d691ae9160e72788011a910f062b8856f07820f0c2c18001009e))))) (q (q (q (ReplayFast.packedGroup 6 0x199c33289310e0a0dc41ba8c7918620c2c69249318ade02f42b68d0d277a2c649cf8ccd075217b4358806d0d1a19e437581c5039a1b9c31e95af1a1e124c5058abb25e2147408c95cf0fc60c54171930118f1219e3338669183520163e08ff08fc701b46d98447087e35945d48d9e8bdb02f42b6856f0fc620149e58d111a1a02f49cf856f199a282c24985ed1a1d2016294856f1a211f8e05e806d100a1f8a256c4ad0a5520169cf8475100a1b3429548058ade1f3c65547e3817a15b42b78d0b194e12b49e58a07092a17bc68447db88aa504236bc63d09f102f605e81e503ae01b436b96f70b0214946be47d7888236223c9d47d0d711b5e05e81e100da1bfc23b85070d9a1bfc05e81e108ee01b4283863d0a4658ca331c359050118e62ce85af0d1113ee27d8e5f087e3a6a2eecd27087e34aa27dc43d0886398a27cd6f71af911d62e583b287a7190c1e9847e882711d403640bd817a104c2568d7d00d912b6366806c882702f403685230d9a01b420996f708eb18f4b1944138cd219ac32c856d0ade0dc41ba8d3b1a52348c07d84ab0fd634943c98a5f29d102f603680bd08261bfc23a86692b5a141223ac6ff173218fc0369529079211d42e59267002a400223ac06d08ea170ca8d4413817a01b423e847f082a0f241e9841308ea170c1cd85b1081e1f8a23ac56d0f9e24da209c39b0b96499c1d9801508e902f603680bd08fa11fc20683c907520ecc20981cb082a15e429d87e728cd1056b7b866909f5104e05e847d081a11fc1e483a907661054036843f0825105623f83d3079211f420a840d073601b425684f90b621bb427dc66503c6141227cc7cf125112b629d8578882711f4206847f07920ecc1e9839b1a4e396cb7b86ed2642082c7028dc51c32091c2dc84131cae13ec2a287048827349cb7b856d0ade12f433180fb1cbe12ac2a087eb0e0a1dc435094290d1d0ea62e1806c8397398c74a84bf09a23a2429d8e9a817b01b42e1806d039619a437f8b990c7e190c05e85b0874f01b42e385cb039f27d473e84291cc5072e37f86d709f102f631e86ff002a02f421387c1279659142c0964303aa56bc28384711fe102f6ad6863d0dfe2d5c9cf894f12524f2c24a886280db0ea40e780bd03961f6c20985790b02158c0ea81d700da17744eb87d708fa11ec37f86430c7e18f4ad78399079214141d384ad0f9e24a42d845dd80da02f4209858103b2075c0ea81cb0af2158c9e587db039e1d3431c8947128a17723a6c86910ce17762ee86ed0dfe546c25685048ddb212c382847d0d4a10542d8463980da02f4209858103ae1f6c24984911a0a4e4c652406d8ae2338405e84130b020754b2287db25de15c431c806d18d633cc588874d155518e649883a9039e02f40e584130af2158c376858103b207540e993cb0fb615c41cc880513f6124464d932b12ba212c2a884ad09f618e2402c5790ac6201231cc6390e0924c605e8413039615e42b193cb0ae224c24b1c3f707650e9e1d481cf017a072c20985790ac61bb41d3493193f632ec2498cf08ddb14ec498934112c5104e3ed81cb017a073c1d485710de61bc43898b99134e27ac376857b03a607540fe854f0a9a4cac28384ad08260fdc498441392aa33744f985b10926104c65946ed8396158c4d387130ae232ec67886ed0c362e2a376c571134e1c4c67889a70e1e02f497786ed0ae207146358cf313da5aa24fac42d087e394a4f6c315155527ae05e89a70ae227ac3e78c9a93d702f40e587db0de6269c0e783b324ce158c007857b03aa510c28349a7817a1f6c4d389e58dea1bccb7349a7839e02f40e587db0de62e642ee88038e261c3c2fa45dd8b4216941e98802874f0e9c2ee8e528faf0ecc3eb83f708f51f6e0e580bd039e0ea42b8856f134e2e1c3ed858103ae33a44eb847c8fb70ea45c389a7039602f40e785710ade1c4c674939f199a1f6c98189d78fae24c24d3c1cb017a15bc37a85792796158c66683c30c7a1f6e50584931a1d1f5e20687c1008e1f5c3ed853b12c7258c26d84cf1d05258e6d584c11b4d24c649884d709a6130472f853b1cad24c672d84cb09ba3a0c29d8e9090df12b435295da9007546c23c847f082a0784b8285b08f9f1f3c72d83ef1aa91f3e1f983ed1a8d1b5e37d84710abf4f7428244fd83ba11cc2a844f98a0614040f086ff08fd13de1868e48839715b42b78d0d09ee02f40e783a90abe13f41cc87e70dae0f241e984f90bea4c4c389863d03aa07ec2bc847d0a0a15ac2078411089e1be42d981cb002a1f3a3f3c1270d4257f22afc7e7017a13dc28281d50b021c4c0938501039e1b5c1e4855e8fcf02f42b8856d0de61bfc2c081d70fce11f466d47e7817a13dc379858103aa140c1cc85792c8a1aa435281cf0ada1b5c2b5896308e913de2b6856f1a1a02f427b84fd07921b5a27ed2ef0ae215b427e81d503ae07ec283806d0dfe11fc66d8c6519d62a94585874d8232147455744fd8b021bcc37a85072dca1b5a1e5c3cb0c8611fa27bc4f9017a15b43a684fd09ee1f8eb22856b0af113f69e581fd0dea1bdc2bd81070dae15ac25a84b9260611fc2d384fd24b2079a3a6c4f9017a073c3a693cb27c207f437b870f020e2f5425c474d817a15b43a6857909ef1c4c27b8cac8fab1a849e747c5934e327a3a6c0bd0e9a16040ec84f9039e) (ReplayFast.packedGroup 6 0xc7c191825f04ba08a471c82e31c4e39942de822305ea174472686e50a1613bc5a484eb0fe61fbc3af837b10211b966a28e2706ea39640ac8a2c8d77370c01c947f06ea1b5c45c82b30d7634ea36bcd6d0cff0acc2af8dc31a76080c1b9837506ee0dc4a19821f1caa00e41ca86d71b3a51d41708e270cb2169c732823b0b7a083470187670eda2074372867f29562c9a33fc30b0cfd1b96159837506e219fca3d8a2c8daf0dd41b994331caa0e546e1821f007251fc15986d71a751b8e1ba8373286639541ca8dc31a76087c01c947f0daf03dc35dd6c31a89157e2af83730d760dc45a78e27061228ba35dcd3b0bda087c6048e168abf0dcc1ba8b3f0bda087c146855f1c2d17b66e1808f04a6527c9b48e608abf157c1ba8373167e14dc71c8dc30bda0b8c7328d99006635122f6c37506e6370c5e38577856e389a2afc37506e62cfc29b8e390aee385c2af8e268aef03c41b9837528660aa416e8e5501ee36722afcdc3000a0dcc1ba80f5056e36745e382e31cca16f46d68d5e8a6f370c12882431cc24da470144fd8b724b0ca5144fb86e64c64a108e51087635ca257c3792af512b6220843d20211296252909f2436133491c44a5a13213642619214882b17ec3104205840a01d438b43c381c64a9a1d4d39710590e9e2de948f0c390e8630483818b821954312427584ea4164265905484eb138c266919e839f16fc1f8945c839b1a8428041c58dca1b8c25084eb0a6e05763fd87ec82931d2c0ae40bd86ee1914382406d8ada15c405e8ced0292142c05e806d0cf21bac2b881c5039a1b9c2b781cf0ac64bfc13a85230a5233646318ce715460c541d495cf0d762c24088883b03f654d40b881b90f62339419d838084eb073c2b192ff017a15c4635814904ea14940e7856325fe01b41d081fb2a6a4ef40b888670c721bc437b93a30a9a1a2425784f30b96171c0f3846b016202bcb6243a1829209d429281cf0ac64bfc05e806d0cf21bac2b881c5039a1b9c1d38b0f07422aa21d3c149039e158c28580bd00da19e42b881c5074e288418a9648874f052429292ff017a01b433c86eb0ae207140e686e707422aaa13ac4ad0291073e13a83a7029202f403685710ade073c23a83c309f632ea1e1c5c728ee1a2438986670cd2571a1d3c149017a15c42b78525100232d213ac14900da1b342b78571017a05242b281cf04ea2be45818a27092209f44d142758ae202f4555806d0dce07340e285710dd619e405e856504ea0e866708cf318d60c541d44275829201b42b78571017a073c23a857306e232ec1d386890b4e5bdc13a862b01720e8213ac27504fe58120e7c52319d1052603681cf09fa0f0c2b181488787172c2bd857903a61c3ca2084a482930f0c03681cf0b9613f43e08011017a05242c084150de61bc42d386690842157a0a4c1cf00da172c27e87c1002a004423a8ba924c20e5c05e857103a607540ec857726562aac2f68149197517b64258e5d0aa219a4a3385b10d42180c38244fd8ada15c405e8cec839f02f42b8856d19da01b42e181ce874f01b42e38597017a0e9cab283a0839f1f3c03681cf0b4210540ea80bd0ae20f0c9958c9a878702f41e141cf817a15c42b781cf09fa33a22eec5652a6513f603686650cd2199c2d380bd0ae21f9c282886f03b60754ae585510a9a158cab29477074232ea0e7c0bd0ae225742b7857100da02f427e839d109616c42b7857100da02f427e841503b21a2438785790a76158c65d81cf0c061c143508ce889fb1a243f38ce8894b15343788578882b049c34443a187421f5c7314413a4ce0f4e00794428753046428e95ce8743111c21f8d7482931f8c0a484471a6205446c141499d2a05446ae40bd829202f4036870f07521a220e5c1fd0af5052605e87150e1e05241d0856f0ada342c63a8ab70bda15bc2b681cb0a3a33d20e5c06d0cf21bac0e286e727d9052605e86f10dea01b433483d3081a072c60d854d03a6077423f85990de61c3c38987150af64b5420984fb160e12940a4850b00da19e40e286e715e2331454f8cd71856046418a960088270fd423a41cb817a15cc0e543d388f213f423e41cb874202f437a856f0e264e7c0e5847f019a282c68784931999072e9cf80bd00da1c4c38783a10cd21bd437884fd08fa169c2cc862300da19a42b78b871a22072c2b783d30826147472d843f1999104e2b78aba87a716644b141cb83963a547449261098636ca1d0c0bd00da19a42cc85a10dea1bcc1d083c910050e861d0847e817b0f4c05e8b8687a702f4036856d0826036c1e985230a4a10549cf87c50bba1f1a20ac413082a125424883d30a4a01b428580bd126233042eec3710dad10561e985250a4601b420980bd0ada327c9cf8da308ea124c650863d0bb90f4e2c081d503ae4b741e980bd19490f4e2c081d707a6076420980bd00da124424a8415273e251c4a28cc10c7a170c376441588260f7c06d80bd00da15b43e2863d082a170c2f78688882702f4036856d082616049e581d503ae07644ff85c30e99104e05e856d082627fc13c87c78a4a1f1a209d39f017a33140368523273e11d429284130bbb170c34489370bba5bda49bd46b00d924c603686790dd607140e686e709222a5c62a8cc300c20c54ad945ed8ada15bc63a8315156d02f62f686b1017a01b42b783a90d12)) (q (ReplayFast.packedGroup 6 0x86c70582390022081a10dcdd1056603c46c08d5325761dbc39d880c81e302ec07c804501e2081e14180bb01f2078c0f281d903be0dd41b88e2f05d212bc2e585f324cd03c6a108e0b1ba202ec07c824728a63a4a05dc39f017603c41038d81051a0b8c30e420781e2081c159940a840f086c74980f126d2382c6e88245017601042df82150ede1cec1038e8f0896550ca0b8da902fa0a1a103cdd104363a4c9b48e0b048a16fc02082150ede1ef439d876724da02ec10384351bda4ec424583aa840f171c3ed8e7681e302ec6e8821d1c3a01042df821b1d26390410382890f460af412782150ece1e2c3be8075063e08bc2c3930f0b1e3a0473b82950cd214ec07884b8840f374410e8e1d1c820af410d8e93008234ec0f181e503b2077c1bb8d81276a382c18f8243040e38ba144ce8f1ba2087470e82bd017601042df86fd03be093c22582152e22550c3b78e811b521cec9f594f30a9e37d470540bb9ba23a5c05d88371c82093c10e8e1d058a0a2410d8e9306a21e8e9b48e0a86a316fc02088b90ede1ef43ff8e8f0eda1e8c3b3877d049e087470e82c504363a4c18f930f1cee0d4422a89371c6120de10e8e1d1d2e0b1402085bf04363a4c1b9837126d2382c12282150ede1ef43ff8e8f106e138ca3c8da8906f086c7498e97043a387416293691c16091414447ff89ba533205dcdd1043a387416280410b7e086c749839f1b020a343ff8e41289a02ec7478e7715a613742188e2a8fff086c7498377276a382c10e8e1d0cba0b1402085bf04861ffc18f87670eda1df440e930f1cee35ac49b86828c3b0dcc1b8941a85131104a69421d843a0e7c10f821b1d26078c0f286f703b2077c1ba870106e24da47058e2f0da20914257421da86a3a041cf821f0b7e0dcc1ba867929ba19ac6d482ab290a133416f8e851c81086e1cf837306ea087474b821b1c3a50d410f94dd0cd63744740844d1b520aac12984cd0566534a10dcdd10c3a382c12385b70082086c10a876b102e383a143c37306e24ae210dc21b011e0e7c146837306e20acc15e941b1c81086e30e8e0b0bf616dc1c78d3b1b02113401d824d00ea3744143817d282e1cd439d877d0ede3884aa0821b04290a1e30e8e0b1b02374441b8e4100ea093401d844d0bf616dc1c78d3b13461df47109541261a086e1018289050e164c10d871693470dcc1b88767042a0acc1af4837a7ee0af43be87672575187630e8e4106ee0dcc6f98e77086616dca108d811ba217e415e930c8c3b512c1bb83731be639dca108d8102fa18741298dd08c3b01dc01d843301421cf440d94b4843b0dcc1bb821d09963a04a1a8e1d0c3a374441b8e0b1be650844a3ce77031a360241bcdd1008208742718da909ba3a3c2658e81286a387430e85b70bf6091c10a876b102e4d7c6c0844d0c411eee1788e2e8c3b0b146e8421d8b6e0e3c1b9837506ee268c7058df31cee50846c0803b106e01dc3da87bf0f7620744a38da9043a0acc16382d91c3a390415585a72b9908762fc8d3b043a3874a1a861d1d0108763c582030cba03d42c98717043a544a4a3c7711ba20dcc1ba92bb05660b144a349a3887e37441b98375048e534c15982db058a36a44a3d3a51c3924de26584dd1d0214ec74749318cde0ac248cc65b01ee4cd248bd27302650ca619482b0917316f49be48b383fa020c98186f50e06190cadb93ca90df30dc56048118bf210b4310480386da04ec3af480183b60cd23fdc52925dd1fb636c95ec8fcf1c44a8a47e384721f5e042961a8a7b14f425947cfa0d213348de418d8b7206323e3d68f2d251bae3759015087e3fea3e2c919122e00aa3a6c2dd254a14aa3a5c74b2bfe2a723a5c311062a2942391c1f3271d0a4e213839705263fc2376c44508863fe207dc0fb2e251bae220844724451b962f085e90b611b8e2d5859d0c551b5e36b8fd708523f6a36bc441085e46d235dcfa704863f1a33fc4652db211aa256c43f0959188e12a8f9a8bdb2e0c19f8c448aef04349f582e6895f12bc563455f973214140f38103279914deb8191990586422227dc4bf09ae402a275d1b923a21334832437b888e10fc7fa418d8072094c0c6436786ce143c28e8aba86cf33ec191c51715690c8630d8d0485eb4f0c68c429985320bd4665851115390bd6287851d15310a6654b8cbd0a2e330a149c5a90b36188a145c59f0b2e17d212fc20904d908a614c82fa826f1c2c09e81372dd1085e7de9179220609147fc41679c421df43b394a281f3370c2af816701f208a4a3f80390516367410b8e1727e20b6c37142179a760dd4161825f042e2cb2145cdc3045200e4a3f816701f2157c69d837306ea4e9470b825f042e15dc596421784060a2c142821711661c8a12fc37506ee2c8c1428b248453059c07c855f06e60dc46b9821f051a508470b8e03063e506c71c41678dee076429b85ed1c7235cca26857e81f30acc2af8dc31a4e34ec1b3837506ee0dc433f8e170dae2c945a081671ae60a34a1081111c060c7c190825d1c720b8c0d68e65159216f432e81ef041e062c3b387550f161c9c07c829282cf0acc6e18039041a0ddc33f8e170566157c6e183730ece1dcc35d800902ce03e407a80fb1b3a08a47019369047639842fb84fb262108a672a837106ea1b5c5a088b906ee2c9433f8e170abe370c6938d3b06ce) (q (ReplayFast.packedGroup 6 0x30c62509598985718cc31b88de983711bc60d491da7ca247260dc39707324234265907c98330e641cd839d211e11bc8454b9989c63ffc0d7908e95ef23d4030885891b30dac1b788d892c30e641ce869712c125be2b7856d12dd2b069f28c3c90ff0e6c1ce887e911f109c2cd85a9072e0e6c315888e92e70e641ce8ac092d30e641ce813d02762bda4b0c69915ed22562868ae49113130c9094837897a420228ac83709ae12fc8eb450d8a1a2582149c39b0525143644a85151106143444445158a221454499489592d217cc44a49698a1e145c44449618a162e644b085ad0b3616a42d1888b0a3a146c4b985f31269225644a851112d1305e379858097332e643798399073a56b42814c098c6a25625f1d0e722d609147f2427f84fe57625ebc62508cd2f3e0498baa978f119c2b54b9d84a643c25cbc7bb1fe92e1e1298fde96af1a8c17e477585e21dd407d478d8ee62bf23bac78d0eea2bf23e6c3e108de1e8c3e68e1e80f305bc198405180f201425a7c5bf1b352d260ad856a968312c48dc4b3fa31e0b148ed4b27806616e46fc4ae5872e0e647ad8ae490030a5c17e82fb0df22002592c35326012b965728940964706b40594b1da5de0a0258dc1f32c912c662db9588961f55a40344b0b8df21bc43684b098a5e503a581c30515fb1744b234af9a142133491d4af7920e042c4ba4af184f6249a573c399073658f256ac50b15ed2b262b48a6a911f57ac7f8485d87320e6c538421b84e22172103c21b040d21fe447815b10fd2b1e1cd839d1212056c49c4ac190b2042c4354abd930624544af897d130e226448386330e120dac0b4857101861b540f8957490bb09bc42e4ab79d5e5a747524921852e0b9a42ec27310b924769bf8025072e005c1cd80b308c9217642e8aa5123a12344904aaf8aca2a62350c6a10a4a2e62552c64707320e6c06b8480954748dc90c84cb24812a660b893a294ff15544be4a718c7a11e2535d37f18792946351829705f928be139823c944b05ac09481b8832b06541764a21aa5a06da160d105237e0b3c84442bf857e0b5c10342bf857e40bc160901a857f0afc16c90d48a8b1c142a2811e872b5c0c1ca4a0d83fa049a503c6030c0a1c124a3c5bf128d27fe16882c923f127f61a689a893eb2b34512811d14ad27b66408c4b06822c7a4f5c1af2a65275e2cb941c926f1c3cb22482f905e24dc184830517c1269e87f9111099a40a24d1c669097110660688418928f010495483ac926f295c1818a7e91db4e44476906d09ae41ea476c4d909b647b241bd1b7098246fa417cbcf14d60c3c60c47dba112134c84247c38f86427c26b90a48f87136427192428f7713ec80284cb201d1e8e220803b07551d262238fb08e8b00ec9cb46fda6721a0a2c8c45928d9161e03b809c8afb38b41724537807e0eaa258c43f23b10f3e06680c70841050e1cc83cf0286141425885b08833106423e444b88aa4b5221cc5bf28310f1e387852527950e5629b910486a314ec08643458dba0ce218fc15928c90a56026945a801b130c00642898c1e15042114287811a184c11e411f8cda12e2048c5a10b3217d2006c15101ee0e5401b804f07d6139c14385910b1a0f1c3e587490e66003408f809100c90a1e0a880f7006e013c27384a7050e1faa090c09502410a1e3a48733023e0254032422f8a7612e210dc2c505ae0b6c8274207840e0b0c16a9194840f41ec15e9058836b47ec27191e8830f143c35f40f186824b3205dc0bb1c8203c4a0540bb817603e40ec81df0676086c6d48207036a08bc0c181871b022ea474741b583722ea40da422f845e03c41b9837115aa2b5c19f94b0845f086c6d482d51ba1087656f962b068a2b9a103c21b1b5203c41b9837506ee3a5c16c8dd1007a16f410987670eda1dc440e821d1d26362c5eb88ed17a62e9c74094351c3a03d432e831f040d087610d8da91d2e0b64143821b1b520cec07881d903be50346c0421b9ba20dcc0788375274a387415e837104332f5c5f2833f1679081e10c8e0a81e303c40ec86f70af903c60788e1d286a3a0415981e303ca07640ef821d1d2e081c72082dd1ba236a471785bd099e03dca02814f1aa5081e10e8e9701e23874a1a8e81056602ec07c822f040e36a410d8dd0840f51d42cc82068437196c267821a850f02eca2980f8845f087474b80f11c3a50d474080bb01f236041178e9329ae36a401b92910e8a1db445c8dd0845f087474b80f11c3a50d474082b3017603e42da882f1b52011ca3a8dd10b324d041dd84272cde39da10ec0f11c3a0acc05d80f906e60dd45d485cb0cd636041588dd100261f0c1dd8e93031a39da10dc5bd007a3782078c0f11ba1081e22e9340814301dc0c48439014103c6159837306ee03c470593691be650844a38e9281e303c472082071a76078c1b981e503b2077c1ba831f0f762cfa103c25104861e8c74940f183c607940ec81df1ba203c41718e2f04363a4c1038253048e3604a108e0a843737440ec81df03c607940788e2f05c63a5c2de82b3040e4da470580bb01f234ec1228d81035a508cb9183df01b659fc6a942078e021bdc368837506e212ba078c0bb01f2081c74985c901e20e4c73b8451282103c60788d811ba2081c74993691c16091403a8da901ea00f41598d3b2d86354a103c0f11b0237441b9837704a6) (ReplayFast.packedGroup 6 0x5c0598567114222f42cdc0931d4e0bc475545678052007c0128397002e0e6411393b70ace3bf41f08efa8acf0e5c1cc82f11e420f8478f45599e0a0bc477b44a1816a0c2442c88f5092a17bc48043a38be602d213fc55904fe0c242b385a306f20e8c2f88280874709fc1848559016a1a8447d85670b360e741cd815b11fa0e5c1cc88f511f2128477f8f591ea201542e883a507460ed477645a3954a23dc2d182731201168e24688588b3702d42868af70a522b922b3c27f061215642b3827d1201159e57388f7016a57e424488f48ab309fc18788ef14a202d213fc92704fe4c02200c6a3060109fe49380b50e220ebc13f88a5073a0e6c0ad83990436249c05a8711075e09fc1a98401021625bc00b8025005204b419d81eb0ab2045c13c80b30ace05944b488e311aa21d41b780c1012615c639387550315159e01285a9047a166c43688c901263dec7be827b048e18947c84559924e0d4c477440191f20c1447743af86aa545213fc927164a249c1ce839b02b60e6413f810b11de046c4568029002e04bc2cd80b5004a16a41cb839b073a25f44ba82790bde54740598625178d09fe2d6859b0d2200a400b812f072e0e741569037120e0c14178889d04ea046482840c38ada030a13bc34d26c5052601a8b0e818704640a440b592da16b42cd868904ee0ebc2b3827f0b4602d42b88563018611bc200897d094225d2061c4cd0052005c1cc812f211902d605a80c307360e742ac45718732168c2d6859b0d120e74913827708de159c061898707362454456815b12fa05942b845a38ace261c456839d0736030c48a815b12fa05941d784e3099600a400b8571025e30622b8c8ad00da0e641cd840112be25d4552963d08f6238c43a80bf06de07b444c8969293909fe2b383af0b5a166c3448029072e005c1ce85710b46131413f45a38052005c1ce923d09be04bc84d45718052005c1ce84dd0996138c09790968acf168c2b343af8ae20ebc2d1c0b50ad2254a2b8c3af0acf02d45358952875f09dc1cb839907360e741d78567115a584c2ab9213240612842378c6512e9159e0618914875f02d4061839b073a0ebc2accb4912150ebe0148397002e0e741d788ad025e226408c9080875f0e5c2d6859b0d120ebc1cd83990b9e030c01480170ac610042b384a1115204bc2ac887e8acf0e5c2d680290b3616a42d18017114e04bc445855982324222200c39907360e7463243af84ee16b42cd8689018600a400b839907360e74267891502b625f42508975075e257c0978c1a84ef16b42cd8689016a00a41cb801707360e7413b9209241e131c26789530ab241fc2b4812e84ef16b42cd8689016a030c1cd839d04ee100491784c50ab215c42b3815b121515c62d6859b0d120e741cd8401245e13142ac8399244a0f84286923104ee02d42b4894d12561284291894a880309dc2d6859b0d1202d426e89530ad2156213bc029002e0e6c1ce82770996138c097908e84ef16b42cd86890052005c1cd839d04ed0a4e49a84a1158d09de13b922e816b030c1cd839d016a056c48a4277899a04bc84940b592da0a4c2d6859b0d1209dc05a871310ba109c1cd839d0ad65914200863708821b9c917857120051b9e1cd839d09962e6231bc39707360e74904895f12fa120c2508c6312811006149885d080102d62138025072e005c1cd8a590ab24f949b58429016a3fda2b8c4cd035e424a2acc39707360e74905922d099648ca200c97d0802257a149c983084e009400b839907360a4c242895f2c7a02da13bc4270ab209dc4564539a46a4cb4907843b1ff509fe0978aea838b30ac60488dc8187030c45681c51592254a0e2c399073a07140858975018622b44c3896d04ee09fc4be863b09421ff43f793c9113109fe0618aaf115909de2a98a9914fd071606188ad12da2abc13f895314fe030c4568aaf12fa261c1b5896d04ee241c0e2895f04fe254c0fd89610a1a14e43fe87ef186225d42b889832b96120c4a0457186d61c24619427f930e0dac4b680c3115a09dc4838aaf12fa071418e856926fe2b0455e8874838b15b44b0850d07320e6c1ce8aa510ba238c4c181c50e12204c3f88c31075e25d213bc39b073a1b4c36a8e3f12f9071631b863512be21744c140c3930e0dac447896d18ea058c0be831d0a1a00a40128399073a09dc06186e70e121c2c4c1821b124e217448e88e303fe257c2b180c502f625f40e289750216241c44c830d12d207ac08c875a838b0dc4286801f004a071409c827e84ef0e6c1ce86d30daa25f42b185488187261c1b5888f12da31d44b0839907360e74061895f154a21749cf88e313060ebc4b7897d0c6a210c4ba40c3930e223c4b68c7512c2058c0618983123a158c4be857111c6086c13b834110ea2f3c46a45718ae2058c1b58399073a18dc06286ef10261e9431d89750216241c44c81eb1005030e2b8898706d6223c4b68c7512c214341cc839d0c661bbc40987530f4a030c43a8ac10ac625f431d89750216241c44c830d12d25832061c571130e25841b5863302c607b4061927512d2226263ac39b073a154c2ab897d274631be2a481d30de215fa5ebc0b317ad31961d7895e98c7148c4ba455992a615644b6488f92a605f44474c558d2e210e421863a89ef1c2427b4c3d83e659820c7c70b062a063a619c6332c05)))) (q (q (ReplayFast.packedGroup 6 0x2eaa250c1f52cc1097e2d4820b04be082447086f504da07740eb870f0942009c00a86390a1a15a40dc82e7026514362868023002a02ca286c5a90416097c378820911c21bd413681dd06721c542508273077e173caa588730b3a16ac104862522e214322e7c56924a516a6105825f0de2082447086f504da077419c870f0e2a1284139859d0b5600542d485692a6618942e7927b08d5173e1ae8639041606b417445a98416097c378820911c21bd413681dd06721c541b0450d918a1234465425f894223842d4930904e6082c2d582090a1a0fec97785790b025b0422e81d303ae097c37d83392a96082c10485f306c218e48b882e7249e22c2286d30904e60efc2ce80230b560054059850d0c4a11aa286c0230b5614322d4d30904e60efc2ce80230b56169400a85f524ce16a42bf850d8a1a16b62b184248b53005401180b3077e58240eb825f0df616a40e985af004e008c13f85750a4a565433f45a9925a217c246893a8b4700542ce92668a1b167401185ab002a2f5a250c8e1094209cc286459b83c209b2286c271077e16ac2ce86272e0e008c2108015100912864708271094112f624589288943218c47084a104e6253a250c8e1077e12344a143bf81ae191c12f415d82ba18ea1dac5af0b3a1a421d1c20b209a0b1480e402982f200a2148c64104d9088e111858d05210e762df83ef2cfd0e6e1f285bb006a01341788afd0ef21f2439887bd29b6019c24383aa87330cd4198861129f50e5e36286cb0e090e360d7831981064d4a149d13f10822b5457c427f9eb60fb41f983e71e99086e01a8846838b135c260921280bb134c26884bd242d00a610582090dbe0ce2012cbfb06962c5a00fc493090a265a00bc3a300ba00a400f8025002e0c649db40b583e63644446405d912a02d429480250b5209fc10d823d124e07141cd805d016a005c1ce831910c2239c46d96ed0166228c04986a11fba3eec499822705250c661c683e9076909fe0e284a10c960de41d1827f12820c641408aa5094201740f996610f561d3c05a850d0d420e6494a839710d10e66250813b027a12544b9439780ba14341cb8399252a22344358865099a0efc8d9427f8746220c0e2827f0941071601285a904e208f42508279124e036c1cd864b00ba0e5c1cc8ae7038a166c3d688232ca6186430d8b05161a0fbca4690af2ad5166e250805d2cc207cc44c456f8b760eb22b3d0e123b2091c8b2439b8a1a2b941cd80b50a5225021cdc2b3094200a400b83990736122424a81330ace58f44af456780ba02d41cb839d10d21b343e3455987c2414a250c0b50bde25941cb80b500ba0e7425091b7112a1b342f787c7016a00a400b812f0d422abc4bb44a1874602d42f7893d112a1b34250805d072e0e644ce84cb0631128605a85ef12c90e3602e839707320e321dac05d072e0e641f791b2874b2c3479c438d9e5a0f84797431980ba0e5c1cc839d238246dc1f28f3283831a6c618405d816a17bc0e0831906f201744278891091a0e3444241c183820174573888504fa1224448438d954a0a0218ccaf100ba22440e0892704f209fe24a884e838301741d1888280bb017413f81c1016a14345728ae72bf21a8401285a904e2090413e893d121e25944b8895911be0efc46682270d9a15620e0c05d016a09e4493830915ce57e4387827f0052007c01280170c960c6448488f504e257ec46d92870da607049db431980ba09c4325805d016a09e4493830915ce1c3cafd83190da64a1c24488f68633017413c892715ce09fc244890d11ba0704463405d8746017418c8aa504e60e34438848910c90e36552848b092a256218ccaa510c224bc139848d127901764a0805d07320e7425082ef004a09fc2d482410a1a2b9405a838d072e0e6c3668b5706323bec7a88f4d1e9e3c2c7738f57040601542e882230cb618042de8764863316b413f8029055e0acc1cc83191ec23bd478183b515f90c662d6827f00520abc15980b50d620e641ce85bb06320e94340858d0cb63bfc7ac8eed00aa088c1dacda115a50e962dd85ad04fe00a4157839707320e74b4684cb074a0b7477f8f591dda4c0402a85d1076a249a18cc82910621dcc3b88a6702ab3b7457e8ee880bf5a04a2f405d829a055405a84a107320e7408582ef004a09fc2d4824111b2143400f801715ca00a402f806100ba242446d89350ade1b3418c89330ab2089c9db4559872e0e641ce917d22e6132c8c04319818202d42f786cd127a18d418c8afd0ba21de43e49470863324cc0148397002e0e7413190370f1204bc0e88aaf02d224e202fc27f016a12845ab814f05de00942d4824110b6218442b805f10aa16b401482af05660e5c1cc839d044e156418c904522fa45cca6e9181217e132c1d34319856602d4358839715fa0f943bb90430f360b7418c833f22d915661cb83990b351286012827f0b5209042d68029072e0e6415889070942216c430885710aa089c2ac856705e2166e89183e52249159e1cb839922ae0f948aa44a184fe12844938907060a02d401485ad0562005c012856711ae236cb768061113602cc2cd88ae8acf09fc2508927120e0c1405a80290b5a0ac401285a90482005c2b380611212239cb7688a30166230c11380931f720bc47d54567816a1c4401285a9048215642b393ab11ca089c45a4567804a) (q (ReplayFast.packedGroup 6 0x22f44604257838e16742d582572e0e18ac1da83071fc9095e12b937f004d071e4398257004e0ed403c820b26d606c40e34257804e0acc03c827b06c9071e07181c682cf3e6c7f282c51f95009e12b8027076a01e410585cf0712059c1d783a32326439c31b82c310ba0e521d1c0270416169442e83a3058e0b6c86545a58b3a16ac31285a48c6f082c104919317c622dc14288ba82cf008c00a80b3076a009c31b82b300f216742d5862506c60c7437190e723c2059c7f246e38b3a16ac3128023002a02cc2d2c02711a60c1e371885a85e70b6c826425785de009c18383b504be16bc105859d0b5616941048641119e18dc17e82fb044e1be40ed833905e5009e1838873004e01e419d825f0b5e082c2ce80230b56169410480150e220bbc5ab82fd05f625fc37c81db06720bcc46786ef04ae25e4b83934301651c4618380790b3a008c2d580150e220c1418788f3116e1e14179835511891e163888305116e23fc1da82b300f2097c1058209044e095c45c956f05760b4c81e4711876a21f412f820b041221e443d8285044e22e416890b684af21cc1da80790676097c113871125fa22e430b878505a2095a463c881060621ea43ec8d304be096c03c82810712231c1d7887c918f167401185ab002a231605986250e23082c104871105a20aec7cc889fa16e09348694711876a22e438882450f8b093488f4711876a082c4628fd2860f21cc03c825f041608243e28311060e0c4c440838910f2232416882bb05a642dc80d822710ba231c3888f990126227a464c7c5062621e41da825f1172089c4638307062621ea463c20b04120bf417d86f92bee21f2462c3b505720adc817885d1f5122e6105820922b20adc864485d80f2008c00a8b228f8b234c1da80790416008c10480150f8a464c8738be3058602cc0d6906a8f8b097c1da807904b60a0431b82270712167401185ab002a1b8c38880b30c4a216a388c3af12251b8e1da863700f2082c0118015048a0b1416d8fcb16460e8a31bc20b041245449d990b88ab342749259084876b0acc1da44bd8e1e11f423c81d70b0214a429283da804f21cc011825f04b6007406c86370dc623140138980872b082c8179059056e41aa013c559004e0e5424384bc872b250c248892c804f16ac0118421056616bc10580270b3a00543e2891b12864bbc29487c1118e04cc347895b072a19ec21487108f8b16ac0118421056616bc1058027003a16742d28015090e1f1497785290a46231c09989510d1e0f7433d88b920a5156642e82b30b5e082c00e859d0b4a00541ec893f0916246c1b881ff122e499c3488559072922e6237871090bb217497f892490bb4dfc0138015056604b403c85af041600742ce80230b5616942b18691084a22e442e871112ba11bc82983dd0a464bbc440891f2b2e248a42ec96b0cf62612388c20b21264674161910e8dc723144c0885d26fe21cc2ce80230b56005421097070dc61f047f8894309161c42463c945090e255242ec3790c6e0acc1b280788c6f18dc2e7887312ba122c2f8893e8c6f231431b8873118a217413d895690bb122c977827b127614a442e48c590e612344ae48c3882a498ca0748bd80c221e245cd29303fe0d9245ac715261122c62e08624915f0164a9548ad912a06da454d0f7058e4332453c0d50055194e22886070b92175c1fb83b7001e00441ed84230b66212c32994ea914b1714022845307ee0eda091c45325be165c92240018002002409148a38082377c56948a181ee12a244ecf7307de486a44dc07f2c31056e9e8956502b5226605380ee8dcb011c9fe45d9806252ba0e0c5d92dad05760ae81c0802f005c372484b802e212a2d9c0170b65225600b93788d3f005c34f4891802e5bd2447c01726b5222e00b964e910b005cb164883802e58e243fc0172a3521d600b93cc90e3005c9e2486d802e4b4a435c017262d21a600b927690cb005c92f462d802e18b2015c017005516c600b85b090c7091c1298faa90c33e5412690a690bf449c1228fb682bf07cc0af485d80f20d642d7820b004e167400a86892d55216e1048afe90b3076c37c833890af153433f485583be1c120e2c4d303891f362db87cc857f0cec15f467185c6453229ec6710a790ca60848328909f00e445c47ff8b761ffa421c5c512c508a60a0822890831184ab848238b925bfa409c0812751106631f8418900b005c12d825f2665200e2de8e148f2f0c1c3cb47fd8c2e3f123e4d6830b051eb61bc8a1a8f4b19a4a5b477989b65a8a3bbc0d52ba51a7634e95e48ecb1c2c50b47118be224a2377c16927351b9e9ec80af26891b7eb2c86df120518ee491864111e5173e12f825b050109762b190f280f3234c980820b0412249412e833f069a244c03c88aa84bb234c12f9301124a082c10486e7044e244c01483310c7605bc4bd8161120a22ac2b681ef0b9e23ac181825d0f5e0df22e7c20b0412097c46986e7044e244c198816f0b9d1b9e980892504160824890915322b60bc44828641130a0c5444b42f391e21904488425d84be0dbc10582090606462c895915b05e609740e846df86120c2c44946cb83f615a4362c70f0afd1a862d684208c83082c5ab463b8416082419983310df2434231bc27b11d1189e2b192fe8b9f1f4c17245a9aca64ab4a62425f91c209c412f450d82ca) (ReplayFast.packedGroup 6 0x8ec11c859f2c292c8e629833f1885298e5318a9114c20c2c53b4b0fadee19bc1754a7986920d3c57a46738ce60b9a531d48906120c5461148e19bd623845318a7891c323846f34b0987f6119257fc15302b23b124b9d4f52a0d25a64b9896895f3011c5f54af7ad1a0fbcb4683e9240e41f426791fe95e318143704089811255da573c1f313912b96235856329a12b7619382ab0b4e545a56ac02104712b4e2d882a710e9050ea9d814327d12b362e08a5882b7056c23146bf8e121afa564c5bb0b7e2d4488f497586721b644ba4ac792be428a44dc04311352b0614b8360957b1bfc37a86d08dbb1b6436e8016955f253c79c4aa58bae5c1254cc3730e0a25f6968897c94ff18542d94a6b87d23dca44ec89d07e60fb47aa4a698db20ce2533c3f307da3cb24aac9550fc529665038624865f18441974a478b8e275c312459d8b561674312414b8032052a50dc8af07b90cbe197823a942f19b498e49fd86720d824fac41108f9265e56689f51561261e0498adc930b22bc1ed417582ea12ca163d0e721960b1c80e498389be23124c0c8c509c62baa087c10f005525fe302897d8db216c2354d3710d5216c24bdcbd3061a296a4bccbed15260c14612497789c6403a49ec93d190525d636e85b0927324e476c81531ee525ce5e88ea302a63ae2266c4cd09c6402a4b8cf851f26132c7c5496997a23ab2470c8e112d125beb1f909092db3e147c884331f1125a61868c1092cb259426f84e1237d25968dd84e323bd258e26e906692c3138c270921892bf136426d84d52441257635586a70b61256e34c8a6892b3169c158460f8c1e1c124abc7c32435052e010814a92ab0cb40f349538ce61b824a8c9511e7e0f8479e495187d20fbc8f1494f87de46f249ac93512670564499494d9e560fbc8d344ff80b213fa4a5cf0707de45724a2cbad0612291a4a1d043029e45724a0d27d1fe10e660408399047124fe03f80b2927b50ac60e493b93fa277249cc159029e427a49acecb02a63d12499c14f20e924be7959655235924b6789814f208d24ae629834d160106a60d4819d03cd24a6639834d162d249e39985d882b70204309931902b61092492d0ed122a01dc71a49238b8e18aa48ec0f72df5246e27182db0871245e8d882db20b52456876846f21d5244e00988e692230b4c87b490f820200aa486c0ed01d6079a485d5b916612426425874291e70d94ad382e88dbf1b7c4918881061a23ca483c2cf05a6446a482c0370e8e1cecaab49039bc60832437cc3718fe21ba480cc69061230b247fc401060217542fa48fd8b7a530247dd447294521f6394887d150d23e62dc85bd214923de30495cc8b0f00e42c34205a762081439a48e78cde0ab242ac8e710aa3ff4122917e90ab091c1298fc08e87183c21245478a8e21523a0c84b0a9d049607b8185006e1d043a1812491eb213497292e891e30944477c24f201923ae7cd90e3030a4072474c2c3059e463a473cfa12212093485f4177848e436a0b9c17702e600aa27fc4ff271523967a283e523dd238e2bd857903aa4f8a470c309062a30a246fc2872971237643a80ee9153551c1994207840e22a480f48db864e213246cc5bf2b81235e43588d5900a09b237ec2bb0df9234e0ee92e124b218fc23f43a9806a11041d448cfad7a12da466c5bb2675232e16395549193065c0f34527a6ea19a4293868e918f10c458448c5918a231c84d84dd2101231e26284c721112316b3290a2918317cca2148bf8a3a4d5a2a6cb772b4232ba210c421083e183c2a648bd8b7a0b0c9f788310ee2542a45cc8b9117722ec0ac8151203922ee77181531d8122e6b3c8eee916f2f5434448ab8d3e1b4224dc3e909351fe6938938c893711bc02787f909350f3e45783d882ff002c002809c82f34c641438613011a0824022845325b25514aaf927d079e4f440bc81f724ba4522079c0f302fe049244bc58b080d21f61868afc90f300e4a0941918cb60642439c45d26c121762f185b090b753e4343485380664f1c97387888feb094c226965e8f4312fc3c6c3f1128d1e2601994a88f0b0b74955474b85e22bf23a0d26d0fc2515a388c24708291bf617880fa8dd3175c1ee46e38f1a1d9a343c4e7259d0ea607183a88d0b16f416296888d070b5c128820f0eda1dac40e88170d06163c97b464395a616fc9ae95c08c77004401081328c6f1d2c62e8a7906262f6a2e7c7310bb10c1e02783068b4b1bfc37a86430c7e0e8c3684521a02a09148c443b5899a133c8f58ba923f90e8e34386850b610e560f9870b2b750df60d39284860f139c0a880f70a421fd438c87e11bc9095e169814f123106462df804109961bf2074c5bb09ba11246f888328053115cab8402790e6009c4758079005207d40f6892506b222aa014c25f04b601e4074891300520d5c1a9828112f622ac0b288d30126249403c833b04ae1ebc3ac819084af01e419d96d10e1617bc4c241918322155c4b540e991a601e4074816302d222ac4bd83592a6a173a074c25f0182095c036825f06de082c0e8813901d20bec482425784be089c03c833b0f121e840e3c2610dd24d92074c13b112d009e01380e904f6071c12b88810622224a12bc1c70c82231a0e3c313060a0c3c31d40e9804e09ec01381c700f20cec12f825710a622fc06081f506fa1ebc3a080e90be2))) (q (ReplayFast.packedGroup 6 0x92c12890b89b47170c36186c914b1368626b84d920d5367e30686112519233e4679432984706c4a7a4bd1abbe53d407f80fd121a4e6247acc2321c9188e31188f517a243926cec1dd04d9366e08282b09b3305ec4574d91808e5b725e3c3b1015a0122311c8f5178e188a6c6c1952a2d362e9798f2c909303ac4244d8991d241926c2c0811b07099cb0e4d81a18a092c8784d7f90fe4c0a5e6c6c92dee2f32084c109066d27fe4ff90f1059a446a48bc91721ad35ee87091ad05ae476a6bcc105055d23d67ea90d704a646ba46fc8df11e935d643f8478911311048f54025804a31ca41bc0f908820a322acd24b0ab2135441b4559a49622242ac495fa1064254262909c8e87257c3ed454188d6119c2a087429a470d2c59e467fa29219fa5cec5a71a4523c66ba8c72835706ac1ed48ef91de2e744784c33830a2412572cae508cd1bb685d8c33215512b625686ec9aeb50fc58b46ed8dda487c2238ff698ef5a2cb42496f8ae625bc2b54805900a0a4253ed14322f24814615920c864729f463b850f064531de540851118e129f663b8a7d0a3a31b25cec255173909267cb82489ae71c64a6d4d6d9f0610bc83842bf857e44126b4c4c11fe50afe87f84c121f9081e15f82069acb136425f9072925324a45ca41aba60a07020cfc1ab033e079a6b0c70f10e615fa6afc079035a1f4a2a7c54f0971069e0d3819b03cd35761ba8105274d260e15796052a412606213965e92df212c38248c59302231427089828a2f1c3c34645138a26145a4b6c96d12de10ec226907e9aab171c52c422faa7a169c1174d5395122fa408b8afa9a5734acaa6460fac0a5bda305c60b0c1d34d6b118d349aa321fc2c14bf58a7612d24e1cbf5092612144e14bf5938a121c5fa4d4997e212345fc47458e8a1e8a6a3c3152bfd35161a68be48a2f2dbc519851716e934b669682869a7345244a04d35851e1c12698c3a3157934b68a4927c95830bb456082e88cef1bfc37d867710fd34ae95f94da9a532e0451a851716f9349e14384668b5b16b42354d25898a48ea691c5990c49348643f847e9a37063c5614a7992ba223a4b0c2fd0d4e1a221d4c3ef075105e66fa8178863f0fac18f4031899e00c21cac315072901461c88050913307cc68d434b94f20d2a079c4db12c100de01b80f28e2316e438846d9818e226209bc315026d0236309808c86671b641994d1f80824f1a1c6c4570719347629d844f0b2e108c01085990971030e0f580c29233133c48c4d1b8a1e5b8a5e7c34d179d063e28e818e89fb094c27e41378a2e04da438d5f110e1344eaf18c789a1b115448488569a1746e421491c89a133f7c21791c899ef0b5416b906a9283109c4a0437b86f6486c220900c958f10fc21491cc92bf134456347db99ee257c3ed4cf7a432487427090828d431a8482e84c3236d336667b8cd88b5b16b42334cffa1f642b487c8c2b21792b1e26b8ac68d4312fc26c9062811b0234350432985d20ca41764cfd85fe57c443249838992260c90b4cf7887a110c8de488fabe2223a67ac31318e133ae188830f15652a461878a90999f32c4549831518a531fe63f8ccf088a3f5a673c66d0a0929be870894723710c2e18a830b14dd33965e58303061e2982671c4332395336e8d7843f234d33668ee843f23750cce14f833290eb01e443a4cd19e5a113479c4ccf98fe46ea587c28d161d2bae2d386110baa1c1221ac4351d6a10cc75e4435889a10d47b3498195d6260499888c4947f574451f95ff16c91aa635487049997558c59e434b86962d9a569cad304160ce2664c0432915331e05280ab00553306b7b933c971f0d045ac453583e61c2c1c2813d2dc61a5c29a8b8e917f07ac45f4cbf825204ac015434b86962b420c3c6970e160dfca3e8186997b3b94b488f3c9973138c26791e4996b1c2c1bf4a7f8df229fa659c43f088e3f9a653c3e921f1327e08683388b2b22542ca4c9d8382261264ac2451e1104962648124991729e456f4331852e0cc2644ce251bfe090c6df415f8276057a50dd3450eae4bb450d488b91165932643d167030a40fa63fc43d08823f82631cc631de531f601993d28d7706b435d8364983b30748594c2d985a091c128912098c7318c78b4c7ba2b6435c12391ae90bf217c8594c7986c20d9414b833898eb31d476f824b1dc931d612382511e1131a693995de93fb0acc34646bb85ba27f2124d1710d76092412790c691e33e944788fe88b2b05cc1b042578b2a168434440318062095a632c3ef2cc5318e1218f4898b7316c1f783f322ed316e78583ed1e2530deb389184986743b461590ea9863431c8599109221a30ae3008c2a985b429c12590aa985701ec237926b29d930a616892ca984745a412191ae983b449c121913898375af42954c19848e3b9a535cee9048e3c321f3c3e724520fcc7af43e787ce29aa5a8d10707e60f9c7744af58c2208ea576cb5115da2bd2608c04f009a44da604c42728712f6e12682531b752f5e308870491df47dc477911897ab5aec62d4bd39d5a3b8c1298f3897a3093c7f14bc784a2094c7ea4bad8472052c3f14bab9dde094c75c4b99ad6a2e64126969e97333e6c1238fba970f47645c390e0865b0cbc5a4837303822d2419683ce843b2d4410e45d58baa1aba576c33f15d917b62f68c5e96a30d341a38c409693) (q (ReplayFast.packedGroup 6 0x49bc57e4a91898e4842542d0f3203e06147ce461f9c32187a15ac2b5059236f21dad079076a47ca2a8c84b0aa125c64b884cd899a5adc7fd4a2b83ba079464e41ab8356006400d8d98879f22bc0f383cf01a200aa4f1c0132ad926fe4df8ca71dcd26fe1f083ef1dd12556aeb895492e70404a90494d94520d34541492b81c65a32489c30d180d24265918b76919724ac5bb42078caa081a45dce2909960f847ac42078bde081a41bc51b0a322a721edc1f513910c6679d83f1237d081e41b8319040e09ec2f882731b5e0a1c1ed96bd155a14ac1bd48378632109c13e80b9011e081c13d87130be21944b22936b0a5655c40d796bd051a25345254319840e09ec2f88319106e18dc47095a92d7a14acb5e82b30bbe179c2f8871304fa009c32586510b02567c44e827f03aa075c3bf85b9195210741808a2b0ed611f44ae9321102e17dc53c861e906f0c6423385df0bce17c4103827b0e2609f4013865104e60a1c1ed96bd155a14ac233828707b65af42c081d5060225746938df704fd0f6e2578a7914c50c662f8820704f61c4c13e831911c202e4b5e81fb0a56160218cc27d26fe023c2f8820704f60c6429596bd095e298c1ed837301f20fbc1468aed12e6350a1edc27d26fe292c57485f1063214ac32885df0bce1c4c0138bd113c6118c0418909261613c427c88c5072b2ad460a8d068633194413e937f299e177c2f385f10e2616042bc81d703b2115c23e8bd12886278c13f89be840f09ec10385df0bce109c389827d0ca209ccb588ac719b20c6441b80b900520a1c66d88f5119613e41768cca840f0f6c103827b04fa17c445d8e1d0a565af44898b6916ba26cc51a8b81168a01841ca49138c460cec4898a67955e442c1298a911fad244e5428c4d191e2b9c60f48bb94ce2bba1edc20704fa3a2c05c808f0e2619449de936b035e0a3427c811f0f8e3312103c20708ce192c2f88273050e2e645bb8aaf129617ec88584fd164e3ab2103d37f04f61c4c13e8027011e22ec31e939f251e3764059828d0026047c2f885e70bbe09cc5748cc10f8e244c23185792e120a1c29584f507b62a64473835d040e23d459e4913a51e02cc009845708fa11e41b281dd07b6244c47388f5040e2cda574c5df0bce17c4047871326fe376431e827d004e278c23185792e12103c29584f50b622a641b08b0e93c7023c146937f0e26115c691894d89f20bb245dd37f04fa533c047827b0e2617c4a218651117604c41468cc1194522ee139865126fe09f4a6785f12886177c2f3827b0e26009c32582b31176142c295894d08c615fc041828703b24e64484930b0d521a5427885f713c62abcabf8ae91295278e13e84f916ee231449589e2929b0acc9bf87130c96115c6918dc3155e2534abf825128c617dca7d91609b872ddc4958daa9a47023c13e802712e60d841468a9909f2378a45dd37f0e26160413f81d915262f4445d8dc299470d946518aaf129a55fc1288d22994757545bb91b121ce09448f0454589e215124f1cc4f13c65b346514dbf87c23b3a672c01b01b2041210ec21d19952f2e5e58ce514ee0c1460749138732244c9424431a5b210c215ecdbf057a384a717cc5315260c246124e2ba83e28ca6c5c0611b15318e63a8c629c530f847b046738ce637e2705c5fb1c152a461f78eac937f26fcb148a911809334676a84e31ee925de4bb8f8c92cb0b5c8df496392ca41744b1906a97af50845eb951698a333447564af381262b863d68ae1143a0c3457949bf937e3142713c6f5251d38866518a89062a313a211c0870845349e1bd95812b52349cb574a79842e0fbc02f43dbad7a009c6e583db251e003c05b8df714f13876b588f3523722e1c1f78df49c370944b2f4e19a55e0eaa70bc34d127938564d789b9062a262a673ca830626320a671d57d14710cfe4ee833f13a110c62188ce70892338a218d1bd23ba10c48e648cb84fa009c54c86f927751f3e3e791d481f7232c07d90629c1f00d40208ee29b4f2c148de4c7ba1b642e48548c2b21b923d647a8da718f536ae86b948d234d362e6d58a829177362ca4688ba99cf46ec21b91b48a2b1454b754aa5954a16c42d98ce69c1716e496182149c0b38147954e079e760b6c7644e0581c63f52701d0cf057644126fecdfd05a20aec7704dfd9e520adc77a4dfba31a436416291be9bf30b9ca3982ec91cb23948f34319884e0c64b5881af19b10c6656383192d6137de1ed841d00ae103c23e479f8f3e1072563cac72d3646f26fad1b92cbe43826f5d1a72cbe435a6f4c5b70751379e5148a83068229d26f2c2e30d19378e56082e9032a0a7c53f85d49bc3123451b4a9b8a3a2dea54aca9b132b26542468a949bbf07f4b534ddd820a0ab26bdc461017127fe4ff8d7a89ff13fc2404dd98c7a09f49479398979b08246cf83a3179937561c4832f0e090f461e8805a930b175c4c24dd1a1863e8c1269114846f08dc13646498e0a54dc3244da19b42417426d91be9b9f06b405c4dcbad7a0f5490085db060137163238dc49b030bf427f82fa986f360461b8251048e45ba6c0cd812231371606b826c9b8719545a08f3521c246e41f7948c9b67010c5e88129015200aa6d7c6551fe136b620d8466900b08d44024dab867e29d20e0c70503821aba24ec00f093936a64ae82fc8f8b3ea43e290c89b4f) (ReplayFast.packedGroup 6 0x4c6411f86db0a910cce19985b0956310b46f64a7f850e092253dc2471f91237e97488df10992996123916c92b71a5c4ad488999662222512c43f1d7922264448fea80eb45e403a8ff8943b3d547a7843b1d611ece07187b294334f548a049f59a8a322a473cd07156a13b467d42a98552239a4f6c43d2a99036603e80d8931b278caef40bd8d5602f24c4c989143925965328a7a92bb46fc162918c912b12fc813410f912a043a2a8c2572882154249dc6e907f924ae8fc91f1099e41d22bec57d05d9243e398800900d124065508ab1091a2662478c0472cb52346164896491330b64a71924e8e870fd42094683931a2402183c4c3060d0af62858742856b0ad415e45598a1615621a1c315113108de1a19562819f033c11b426b8c1a09aa318c20b121d14d618a85348c5f077456941438b32050a2cdc6ff14fd164e3068aea866f16d434142ff87de5a1a0afc30902bd0a8631786310b25087616891a681fb35d423d82a1114d0096314802507620874b2d859b01fa54ca10ec0fd25de18a4012845108be17242cd80fd0502096ca9981310af215ec37986f129c2074c0ea8301066e292c10e8dae804b166c07e8629004e009417682e7020223441b88b9d11e211645e88043032e0bfa468c0fd004a0bb4314802705020ddc4688bd11b6606840cb88af07f9234631480fd0b360094a9984650c0e0a0417682e7004e53d42e085e3125657cc468829f29ce4ee413681dd1a1924ae2e0885c8a9f191c1e6c3cd13e9009607e92ef01fa166c314892b08b215e4b64857b004a1bcc37889e3173a074c0ea854f0a0924ae2cd862911e3119443fc60707011abe8b682451fcd19fea65924e8b3703f4977859a85ff07e41b883fd0b820bfc457887f0dd1166e07e862908b6115414092710b360bb4b64849d173a0ff42e083810dd25384b5e829119de37e22cdc62908c2116c07e96c90262009416c96bd17f6292c4768ad712762cf21a0c2d92ae6493a156cacf11e1061e14d895d060221ac2cd40fd874218a407e9301050228641bb818717a20bb20c3cb9d0c5203f498082811432061c15682ed1bf224aca7a94b90cfd0ab61408377158224ac5e882ac830f18a407e852326020a0450c8377173a369421383df0aa611542b9856308b6118493881870d5e2b320c3cb9d09660acc4008a25030e0d046d58c9d062a27720c3caa3162227b42468b8b18d633a45558fc3062a061a4f6c9ed1a363202588cb1f15d312345884a259b7a285250cc1fb0ad24c24b6d8a250dea0e8446a498d862a304a4a2c94517650f361e68de292570ec4b2d49039f1e404c267900691af0a7c46b433dad323b9217fd3ab0de22e742e094e12d7a5b846fc416b8072240a07ed30101f904ce495897081fb0fec29180258c52109c1ef8b9d004a04c431d931f03f615a498486f302d6010c099810101fa493c92a82ff149636ac647833c82d7496c574931b249e0bfca738a4b1b560cf47e18cca804b2e74314842707be009c0b5898d08c2278c16c931d180a231452a8bdf004a0c546d5498d804e18a45ce816b173a0b641568c050ac62fec25987c712e22864ae88093131905ae21383df03f615a49848cf7037205ac37980b102de225446282d92aa20cf45258daa8977166c18043499b061c121a1c34906863102156c46502e3181c4584109855a0424155416b837205ac0b884ba927724ec0498c8a9a0749448df4cf78ad206f259dc4d72d292ce64da8b85091a2e4259bcd031406123466f426b84d6575a59ac0431d1604ca597c8d5050105765978b39166a2cdc59d815d1659245e896915d236a30ac8d94911a1ce597c8df42d985b20b2e70c82cb1222407a165c2cd059640ba16cc91719ee439c16c901c8eef05143bb497f92fe0cda70cc2cf05920b4483d4df79e763cb42658f329b5f435c7ea905b22b646c4b5991a895af3f947c084db1fbd286656b831514310d064ee89d1068226a26cecd9d26d933be0ee936c997711e423d86f51b5d26564ca8493090e33c2508c4c709a647c24caccd5091a32ea00fc01f132921fe453887f08f92806ac881b693e7280424489f293f327e4249848719dd27e6508848513f1379e26184db23e9329e84e9241099e48da4fbc4e1194d120e2478483092227da6e9cdd3030a363a6f1c8a708fd0aa61b982a893eb00ac45389f49bb34fd41074dc383ae1602031c03300c5323e6478c048cff0fe433f4dbd9a32123467947b380d61ecc24c4daf83ae15fa6cccf7509963daa693c1d7024d349601a803f1d81348e0cc849c998313bc25b4ca789ba41b2651d07b09be47b264ecaab133e12345614087810e3972453c0d1114d1a163bf85bd042a4fcc3424a2b8a7a28ac64e853f2cd119f688884cb223506962b785bb0cf906660d2819903cd323e5f28bff1132296a60ac5bd27ea0852603c0e32cfd2c4e0718d36959f379c28e8ace934b2c4c24a89a49647279c657848d19352b9e4f38493195d2a8e6828ce1091a28122aac48d18d505762aa815c95232a445738aa2961f038c7ce41c5ac1e13b202ec05d03892a8eb7e910495234474889910080bb017455184dd15212a8e02e8d2524391aa637986a8838b2a8c0e29221097e48f20dac1b520ed235e14e88d68d531be437f86a895d306f498d94e295cf13742629116878312ccb0283c0953b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb1478d4b5582ca058c5aa41a385ba068a4d6c9ad04a609447d749ada272093c7db4927807209149d848cd8566542416c42cb8596291c83c473585ba0bf2067c5b110d6033a354c14b0fad194e32d95028adb0dac2ab86d50ada3152301c1af17a10ede49194690c060edca33462b8b72091401c82c9082b10543b5821481431114127803908de01dc05087350e7649b43b784070b0a08521dbc5c7076e0e5a280c6a90a010ede302862a8347040410588dd03461e3a1c6c021002208cc46a413589c6233208ac5c3290d026e0c18ad080c706bc97f4015802a018c06d81352332045404d919a822b435479480332252018c06d804d002a04d48cc933f23420fcc033872b0e3217141c694ed259e1a1c8ce84e5233e040c98f9245256216bc0fb88dc80c7018c08a919a826b43548948f2904ea3f4c1f785bf009a00541ce956b0566109c21e813523450e3679480152252435402180471fa6466413ac44101c63192031d1291e52013486a8033002a0fa403191990b8a09d4033872b0e5a1c643b494ed233a535492291a529463f4a13ac01500c6466499f91a10b8a3ca41f490d5006644a40718fd323260a54395871929da49148ce40639e520fa489490d5002a388c0319663291a5534b2f80e305661ed47e98719135a536ca76919508da46741288591234904568948f29009a435400a8e23022a46642df83ef00c655aca4680e305663f4c4d6924e822b005404dc5c507ee106a031c43d085211048d1919d071a3f4a00acf29002a416489490d5009a09d4213806323320fbc421406384ea109c894804d21aa41641db919d00c6468c22e845b1fa6469407182530225018e82c8275076e46741c984272252013486a8015007a080426a91a119f63f4c0718077030a026c39a87370e2e1cb408a8062876f109c86a845108a60eda13ac01520b2194c8ce827523321714a1c87c107f6004400991a109aa130c8d1822f233d09d6894804d21aa41641f7827509be210c8d1843f088214ec8d28d6b1fa5194e894804d21aa005482c865323320fbc21488438b7e052408d948c8ca744a402690592872210c1ef83fb233653b48d089270f95005682c912921aa38fc00a919d1e52013472691990b8a0fdc329928b1fa6038c217811304a609148d2926522b1194e1fb85c5233a194ca7b8fd28ca7109c2e29129009a4354071811304a609148d291590caa538200acf29002a109c71f905921aa39348cc85c507ee33d422883b7889e3f4c8d291a301c616e41299636802b38fc89490d51c463ca40268e4d233217141fb8cf5076e3f4c00a80e30ca646942dc8253108a0fcc7224e4da252013486a90590b7e0fbca2c919282270e4c01e820100ee161c39a87370e761c5c396876f022538fe8cd90d520b238fc32a91a50b7244a402a90d523263ca4724c3e928b138fe8cd90d520b244a471f919923263ca40a782cf07d21e249ea872b0b721c648d294ed29d6467271fd0d520b200f42df83e1075a1efc3b88e3e9c8b50ec8d04e4187e20a5271fd50b23251e8e1f787a2935b06b4424956e860b26ac4c58305135938ee071880d298e5c3a420c84108c24e0a67ac4532515105640b841499d72ad471d8ceb19e938ee602831517bd38e638586b89c6b437421990e482ef457c0bb91c49c67280474582ae940328040de4dcba246091c8a1471b8e36079a085cdcb02152e5e01c943d29bd2dce5b589b1091a2dca27fc1e109fd13ee27d8b9682f70d4c0bd4dc392863c2a4e6c12b009122564e684d91129273687e84c3204111fe4e6847e93cb06bc634447f8a460f244f28dc308fd27361e486f50dfe148c4e64e3183761c1270ec23d04911d263a4914295372a6c51a4e19abe20bf433585b08c93182c3244df186b20bb21a4d3a90691378e2338ddd850e2e626ecc3e12d2136e67be8f91048e3dea64ac5bd1bb132162de85bf237d22de220965e9143170c45b45ffa37252348704531806636e2205c5ff0a622284934840a981f32344ef848d19092ade26b84388f770db41b48c0e89f713ec3dd8ffa867b2adc19e824f19292d3627b8b4c94c3298462f4db3982255aa33ec0af17a106ee308823c825307dc0dd8129025619f26d7c2b30c852a5e661851f152d3586afc8d60984330848744c839b4a53844bf4c21a26a59fc79e4acf959e320a5c8c3d90a460f7259dd68d2cfe40da545cb91090a2e12190c3211989298630d8c8085eb0bd466b4a1d84fa4f0454f471b89e652da1c8c391009e1c6a43acc21151604fc53046a18d9a287233ec1b110ea066215fcb3b0cfa0afa275c6a109d536ae2dc966d294535a637993ca8f771eec6b44b3b96760afa6aac4c11ea12876048933c886b10d450e4087ad62021c36b4d4596da2e442448b849a37557459e4d0dab920bb2564cac925d533ee1fd96de99ef459c871824723b933be2e5841a92ff01e44bf4ccb8b4e538a659c2551dc9310616f89748b6716cc28449f5820a3102199d27906650d2e1a589f4993b4fec13f4c8f88922d3a645cf55048e3c2a635c035290127d64fa8b3c98833774b0282a898272b041b24bb38476167cac94b2180be085c1f288548d0b0b143424b1184da3714b174aeb8b7637c256bc271050d165602d859495a71be43788d54959f2e8c1a68b2092b30c9c4ac95cc8db716f44224549a7a2) (ReplayFast.packedGroup 6 0x1fde2778bf500421fda65ccf47089e3d02575c7a718791de665c93288ed31da43bc84e1099248ea0f7c1ef1a9d03ce3ed80f3057a137c920456f95d615ba39ec3ef1b7d0196071802f0e661cf471e806499670fbc4164a65940a26a42ab8a0e8497092c1288a64849742f412590e8886b495c21a814f12d90dc6b08837095eb3a946598ef289ff0a1c3f18af52c2213fc3824d99814a065c432890c912f013c44b4d1d88ba55c2117cd1d0f820044009822e800b001410a43c5809e0fac1e24d6181024b12487c03d11fa5014487876e952350140048c7c943b109c320ca1d1481050e2d381428c1b190454840cf8046033a2e9c60d0ba5180e07c86029a8700d472046a78d4e56f268bc1fd1ac11d0e2e28742860f0fac183486d81f221b237fc1bb26a113fe37f84fe9a07182499b4c9784fa236a464c1a101f223220c3c20b030d235e10588d681fb082c07e45458a8a285a30fc5b70c3d0dc61b88dd4828716bc0a14c89ace636623cfc5d70f3d2f4607c8bd092bf15644af4c17929a2902599c27d11b649e43124a9d953a536a594c493090e325a58ccf9b2cbe3f5a548c6a3110529fe3eb823c8fd31fa4599485d8bd621724e0cc7713ca2a424c8d301050107b60f581ed03de2642481c90313820c7c264900a9383131c2708f8a92ab131c76948f9ad2e23e481784c9222d23e626384e1204d236e30488b090fb18249b489548bb7075c60b450394fe119a0bdc35902f50f6628285030bb60f6229acb8514722d845948b930a6a2e32409c24722d51fa64e0809315b11da63bc8ca68b230ba40ca9432863f40bc409876921421644852831f21121fa476d903b20d61ccc02681590f7e228c4298b19056e0a4c15e909306a20052409c76921420c7c84483f11db51fa63b490a110fa3b6c81d829520d51da62c890a5063e4224681887d25f61ed438c876921261fa41fc908d29da40ea3f4cdb5063e42246818591214a1fa481787f51f26091c82580811b06094483d8813250610fca468d43051641ac6e0951690fb0c7c8448041205d1fa62c890a5063e422421f8d031a2d1da62c890a5063e422421f8d03205e597c8358591214a0c7c844843f1a0640bca46824719111a1e1f294a50fd220b22c8c31f2112340c8178edb20d61644aa6948d0f6a0acc16c82b724da00543438f9304ea40ea343c31f2112350c42090a30c521164849868725ca0c9c82588c7021a426a343c31f21125bbc426904b118e426a2c8cd430a63109c314431f9db621f41fb908d009e0fec85083df20d605648178033063e1cac39687190ed2164485288f9195214c415982d9056e091c00a904b11b640ec343909a8b23164443e4d7380660844a788767091a35ca43ecedb10fa428483581591db621f48508c9987e62a4a43ecedb287238442298f9301c6113c8518451214a21f46da85c5193242343a1847125061044213902f11f2094c953809f209606249d4907a9c23171443e8c99211a1d0c2368d431db636d484996df1f2600bc071902f1c22171436386cf14b13266a1c84271db6171402783e91932424c44b94f71f25326676d943908a63e4c0718451214a0fa40278c9890fb41aca1c8edb0b8a350c2fa95ef0bae423481d804f07d23894852887d08a63e4c0718c99ae1e1cb43b494a3205d21f6846909308f253b423787cb10fa3262712cedb1a8617142fa85d7211a0fa40279439084e508c2288f93112e424a709c44f25fd384670890a49bff14bc21b88c2912f01dc01780e3112e563a6a1cd43040d370615b83270029350e6e08f931a86412c32a90a50c9609cc1439093087617e427e902e9b83350c8258273010208f42cb85f129ed350e32a90a50bf63b6c3258d431f2640bc1238b27084e17c49b04d438caa42942fd8edb0c96111c1268b27205d34f62e2929a9a2f597c8174d0387de3b6a644c2d9056e412c9fc801493db0adc00a4591a07616441fd8c888b230f7c8448d03211a01542c8872b0f6a3b6c2f985f107be00d403380db01c600947c98841214627b481745918e3253b4a6d909308da16447c9902f04ea3b6a681c3f919133b6c850906b07be19540ac902f20761e2439587330e321efc64490892a9a109c21492d7212532261ef94eb07ee424ca76908c986b038c1f98844981b038cacd4b11836215aa566c1dd03ae06da44bd26d0e32013c237889707892afe6e296d5162118b631685b28e0317bc4d3433f867e26ea30ecacd157d0dd60a282fa845b08b468191de845b08b48e984cb237508b692884c7236d087e2fd806f045903e637b81d901f206bc2bf40f99b82023c1ba821f01f20b9c0984509820649321bac6f703b24cfc2c042b58be2364410341e387da4bea07ccd3b06ea0dc404794210b86187499f86cd01f230342df82b505660b8c61a80db04fa078c1ef967f1a8234f46a18243095d078e0f186f703b21c042fa852b0bae15fc9af8508986b187499f877b840e500a15ac61d0d9a0dd43bd82b48c3b1bdc0ec8580856b50841b9837506e218745258e131c4a37fc64482b5294d2b3668b830d1869269e2e08da519ea17d2327c7030dea1bfc3278acc846f14b40864219846e086244ac895134d38fe44a82cf056e414425f90549c4711e4135847a9ad7568c2334cf58d9e1b1c5664c65a42a488c26790868ba7099c2e94c559e76)) (q (ReplayFast.packedGroup 6 0x183a2c9c0bb0b25243605d890c915f02ec457439781760e5a4d0c0bb140d047e05d811e930702ec94147e381761f8a2afc0bb0abd24c605d893092fb02ecb34496581765482336c0bb0cd9257e05d96f6926702ecadb48e78176549a434c0bb2a6d1e9605d87a48cdf02ec33741078176041a38dc0bb25191c1605d88688c3b02ec939461981761c120f3c0bb03cd156605d871a8a9302ec0cb8cbf034222ba0f6c5c303da53dc2f98d7d1bb61a340409517047a559c138962083db02ec10481ed1b3e1b2400b96f704ce53ea0f6c0bb1afa199c33281ed261622820f6cd7d0d1a170c6ed81ed0176545c3f6956703a60774634857c83db02ec2e185f129c235f433286670d1a51046ed8081011e0cec1719517047a099cab383532bba1c143838271017224cc0f685530052158c938854915c21874286893c8a9313ac55141ed81761a346be8ddb2a2e559c040823d06a617c4333866504ce1c1413880b90b865104a70893307fa0ef421381ed0e0e577417183df0566152423194d108fe15642758c73070a1eac3f788e68ab312bc570886f072a257c252889502323dc42ac8619291a2862499c3f90ae6056e1e2815a8f43469c8d690d71e561e848d5465389be194a487d31d121702ecb02866c91cb0b4418f47d78176260c0108ce4848302ec3eb824090a32bb4428488da9724e14428cad1171e2d9a324c0bb0d9e19223abc6f912f91cae5d58f728e470c54b204703892a12244f442a380260a8c67e46f78892534a2e8c4d709b20c7a2abc0bb1b4512ae620836087c7239425583eb07c63cf2255d1e307e23cfa1e2d149050e388a165c5c52489048e1e2906d0956011409182cb09cb114c6ac44d1890e536a165d033078a41b4765804d203e00cc16590790b7241c426883df07ee41bca7687cb0e521ccc3b880690dee084a268c3c520da5b7c255cf831d96407c165907929460b2c83c901f04a616e43b7873b01c64b0400384ab07be2112255c76f0e760b2c83c880d2082407c12992c1000e16e401c944720e2111c071817f1c8e1d9c3f083c520da171461a884520ea0fa483785d726421964a4a83c520da4fec9ff84e520e6129c25585572872113c83b43c59d96407c2e8907507e20b2c83c85b7073e416c49983c520660134688885302920adc2688d650866413c83b835120e117461f785d1291a0acc70482d88def416c58190328ca7137418f45d1859610fc83c43c5859641e421f81ce82470b2c83c8123084e111c21f8f83285e41b2091c0db0ca63b2c1ef901f02461c0c83641238dee194c765901f00660f7c06d83fb07ee41d4837804f20661744033872b0e320f14a7681228def0b2c83c901f0b72194c76583df01b63e0c12994f12065048e236812320e1194e32986f7059641e42e2901f04a653dc7c146538dee3b2c2e2872320ea0fcc3294723a066036c16590790e4641bc1f49667203d1c8e13e905b2066036c16590790bae17d4ac9901f04f21b3420085b92a460b64176890a8def0b2c83c906d0b6e1bdc76580db2b3640ca381d66320651bde83683ef1d95194e82d893314650b2e32a86f720da0b2c213865285973b2c1f782cb20651bdea298f830e060fdc83786f71d96195404794eb20e235b444b47038caa501c83b8ecb20660134a118f830dee407c01980e3088a019c3978739124e236c82047018d9a228237bc3df1d961c0437b83e920dd1c0676583f320e91bde05d86550bae1c04b7942cba03e16fc765804d0c2e52340a482b30caa416c16c89330d9a0b2a329c42925ae41c231ec63d0ca643dc12991fc8ca7093c12a911e8c7b3ea480a82511fd9145e05d8a7e87a70f4c66e849519250f4e24683d2893718f43cf8a708827269457d43d3891632821bbc36906de2ec21b9c5170afd09ae32d84cf01ee3802102c2f11539079605d826b1c61077e3b6881d0ca50766391888c817725943ab80ba81f316f416d890e8177259407c81df10a20764a5680bb1a5e356c0f2844f1a9634cc0c641e581f22684a1c40bb83b2268407c82050176259407c85c513421c0c0f2847d06e6104c6bb4373817625944288d6303be0dcc2dc8d3b009a39246b740bb83be0dcc2dc8d3b009a07644b28851248e03e42e289a10e060794223825301c6528c05d8845288e113c1f4926708fa0f4c7344373a95a25944d080f91b0e302469d81df009a07644b28851248e268407c83730e0607941bb80e30176116c2278db11cf611f40899403048a38345a4864b093639ba05dc9a101f250ec4ef83f3017507660ec86f70afd21464d08d9101f10816227943883bf077ca568dd683bf259407c85c5134234ec101870303ca1bdc0ec8581267e499c0ef8d8f248e359c69b800f08fa3724a41804d288608142378dc6840b0e4c03b94d883bf0ddc1b98df312ca03e42e289a11a7607640ef841b2872359c5898d371b76363c9238427089e2f6c0269483036e374c428820492cb03e42e289a129ed1a0e3418965155134ce69982cf1a8134462dc93d4934303e437b81d907f616024c4c5111a2107b60f689a1131108be227822e8ed716fc01d82110fea11343b588171b7e4a9a3bdc04d01b60bfa07cc0f90ef536fe226849525692a46277841c8ef71d5c3bd428d829e2a4207cc08f01f20a326b2c895094a09446b2424b849659d26dac8a708f5) (q (ReplayFast.packedGroup 6 0xb6416382b302830c9ca8b808115ba169c4fb82af2b2229fc0098141121a0df22f8c131063d17be01d803500823a92254c4a911ca381a254cee32a623b0208ec4a9023a287a08fc11f07de38a22f3c3f90229177e07185b929be21143b780072931166e5c48a37062a2d7a2a3c1f503e228c22a2ca5d062a244a27eca73187d0c0e1818a2c89f35b249a044f5836606c44b844f18bda2542264c13d2b8506760858280814b067405580a510ca243225fc945148629120e3c163044e071a25ed3870eb9035623e80d5097906fe25b96bd037d047608c811d149d0f9e1f393231ea213647b544a98232046c56c43e79d9a3b5425f8ed2800b0b5c2de865b129214bc41488310fc21dc400284a887b3329c00b40cb84fa033406587048767239481582d322390ad605880a9054600aa139cebd1d4a0944757410b856a042a111d02909c6446a085c4c90bce17c408585ef04fa009c1118aad04e61c4c2c0857903aa075c2b182070ca2499c2278aa3001e004c23e85a709720f62139caef106e2a5a111c5e70be2042c32a85ef04fa081c13d82231daa4194a7b8f8d0c8a09ca111c22309f109ce0718e148447081c2f888730cae194413d82730992179c2ef810b0caa17bc13e80270766499c2278011044617dc2d88a2f0cde5abc6d484af22c24762111c27d0c9613d427e8223201a4764071814f1326263c27883e689fb3e9487088b901c6264c4c784f116a1088e2dc84fd164e3ed47ef87fd11de0134a8582390ece0c7419387730f16088c7e744f982165c7a27aceb91dde13f47b944f1ad7a1e7a264c42710d5128e71a90d88217042c10343db8eda163c39042bd806659aa08fd20707d23d5a085c5e70bde17c42ef827d004e194432b8bdb24ce004c08f930909f2042a08fc11f142e13c4697410b8be20f6c2f7810b0992179c2f882bd24ce004c0088bdb089e21cc13986570ca209ec99f85ef0caa177c13e802709462a642cd88f3032a0b641a58a4b1c0a271a251c9310472128a15ec3db0cae19442f385ef0be2177c13e80270a8a0af4085c10b0a550af615e84c98bde17c429542bd857a109c13e80270bbe17c42f386510cae15141ed827304f64cfc2f786550c964c242bf84f903aa5b7c9338469001e004c1439443094616cc15485f7056623ac264849b872a2e621edc5e70be253dc24d850b267e09ec328865704e60af42f385ef0caa177c13e802708d2103c14385b112be19bc6d482e909ea0b640de8249165a30141a589ab07b62cc227ac27d004e0d743ab954889470ba41b282d904922cf224dc2730cae194413d933f0bce17bc2f886550bbe09f4013887317b6499c22780110936128c53896bd09ea2a6427c861903ca4c244288361024619cc12486c08a8b4bd42a243a7807a0e9a2a2c545142e047c3a084f10a8d0e9e16d83a6912f0fa444b4d33a2f645d4267904291cb0b3c4724d2f90961862691c44d169d328e87194d3237530b62dd96a48b0b01dc5cb94370b0a525a082c14d12ca00844fb81048e234abc3884c1d985a30720e0c4f503811a3e33582df0d1d2f8e8ea91c51e720c1c83440bd817a033a4fbc265047121ae15e8206901f160c5f1425f84b6097c435416d802205b20a6c2672c2101b6036814c8fb701b493a475b80da1d6a3aec06d0eb91d86036876083a301b40e8472780da1c9a3afc06d0ebd194e036880e857b17c4a1c428b8caa0a2cb2541b586ca0d2c0da89f7194506d61b2834b036903ce15e87db01e6194c84e4cfdab7e0d9267ac1a706c1257e2e1895f0b6133965bb89bb00c2290266ed5530aae0a2a280d5f3072e37320e6c501039a376a581c1ad17a114fe29f85588fab14943ea422385e20adc111474996061d22653c611130532869df8a7e990f3ce42238eac98d33e6c22390e49883436422690e4986b3cb4b2f8ee29813560c882492b8246379c4954be3a2920a025edd43b040d23a627588951c7e0adc4749056979b06c49804bb1915e510a5d6c27117812eae5a3830914712e3e29193ca8f2726b47ca41ef8e161e4c0f749558b724be410848eb95a212bc4aa88eb28c63f8a3b4d1cf112e471a2b8c5710ed25a8418f4b49895e2bce579898e849b36e412682532031191684f8f8d04a640a2179c64505010b1e16382f3063e0b0c00a42f3858a0bca589c5b9162527ce5f182db207e09147c043d387be0f4a322c64504d90f4e1e989f2962716d4873495592aa47740c2906892ab23ac98885fb190d240e983831f12aa3b5a47cc4bb0501132647c8903048a094c26445718ed2329c18f84c72129132682491870992460a0a6c14d029e15c2581c441087e3eda05dc0bb1b31270605d89c089ff02ec27f4afb8176366a576c0bb19e91aa605d86a8934f02ec4d349e5817627921dbc0bb076d140605d85008cfb02ec33e434981760d22424c0bb109104a605d812895a702ec63449f5817627d21e0c0bb07812aa605d8bac945702ec5154aa58176348a0ccc0bb0331151605d854492e702ec4b94aa381762a920d5c0bb035513e605d84f8835302ec0d443cf81760f3a0e0c0bb0381285e05d8a1694ff02ec6bc4985817626124b7c0bb12dd296605d8bcc943302ec6cf4105817604120cfc0bb033d281e05d8a5893d302ec56949df817652da0d3c0bb034d269605d8d348c1702ec305460f8176) (ReplayFast.packedGroup 6 0xe64132861c90d315f4346440f881e35d2416c2db09c22fea0efc1df11f91a46416953e85bf0b7c3358690907f50042d0883f27fe015c552486384a6348a42dc6cd07f6095c08a482d8f7e1ccc6a147cb8bae20fa3a2c5d70be91ca63b0878704c1155e2ab8dcc803b003c00e801b2c2e2372392c1bd265e2c1a04ac095012e2b421c6c021071a0aba2ffc5f30049159e0988071023a354a272c6c1026201c2258c4410e89044e79a811309625b7c258811321c246e42df83ef09ca44bc2b391d91682216a2b3c10b23720fbc08982752392342cacd882d01b61ed438c926d29da1c948e18c0f28865b24a6744e5a3720fbc08984e523b2195413a8d0b1be913968dc83ef087e37d2258c11321c2034c8ec85b907be44bc39491c909622294272845301b634b42b394f08963034c1ef91b90bfe159c2588df48bff46e439491c901a60a1c13884b101a647641ef811321c237d42ff82510f951ca689780d323b20f7c08990e10e5246e42198df510b7598c2ff856704a2036c3e5c2b3235a543c0a08d888e5344bc026811321c2034c8ec85b907be00cc1fb91c3085a53b461587cb22ca1ca4399877101025294033949b04b6036c1289409033a58841aa91ac8e4b472423692711bda216a13ac45925ad044e897810b10c643847ef872501c609d48dc811329d647642dc85df088e0f0c1ef83e922ca470c14385d704e217d44d9844f0fbd044e7ef90e104ea46e4071804d10c64724684858702261cdc39d80710e5a1dbcb87949b07be16f467791da90c743847ef8725170e091432a94e122c9216e9da9164908b29bc03888b902a2251c796483f87f2564a41bcc551dc520c60208d24807f00fc01e95788b3f167c2cb85f490534c144344823930621a42fa47fd97c647623cfc70b1a3109361268db9205a0914824475d807a4a8403443eb80aa0fac42d85d88eb720fc47e475790f2528a0dbccbf036d1d0e248848f1425152e637854a8e832fe45f08a5706862ff2390c619065625922b6c7090ad91c4e7b4846f1ec10b5601e825105aa37ba382c2471c151aee12985de8c0f0b444f640d38caa514497796c901a64f2c0e595f903fa1bcc22d84610ac60ff4b2685e314362e746e68505264a12e40868cfd05d6493c1a588ed17f5034ea2896c925de19542e094e10c4a070c30386bb08b6158c140866d24e2034c2f981dd03ae078449d8dcd0b0200943798361193e141235dc6550b821894a7092ef0af61a6e0eb866d85220a02322c48d19c117d608585f48bef17dc2a2d6df07f6171494d81ca89fb151427e461fa2624774871967d1e6d17de2fb85c525365b7c1fd80452a66596a00fca95003e2a9c243899a8bef5b7c1fd80450b8a17dc30f92ef250a562c0ce88d50df61aec1b088d705d1187eb6f83fb1a3a54ca2fbd6df07f63a2cb6489e289cb011427245cf92ea33d22c4c98f10de125453142f3814e020403e82f28a630594676443d8b8a58c49a485f487ff1b744c1437d93c64a1446a42438ee61e2c2c493ac846f256c536869b157103ee431885e813f16e41298b9680e750143b780090b9d01c60388f81046e417403982cb20c101ce11b905d0b8a01c47c083ff00e633eca7b906507ee417c2378cbb0be63384555851d19e501ce11b905d0b8a01c494d8f8080e33b2411b905d0b8a038c6cb824320d2111c1be9061203a16e4129810b0bbe528c1e1809f20620f7c1f983e90ece1dbc81f952320ca417c3c5873b03d6175c9609321022a17d40398071063e1d0c367875b08e219bc09d866d209a0b1c07d437d848641a480e802f0b72094c47d424384861954071823720ba53ac830842f0caa40742e29031009a5c3c3978739124e17da121c23720ba407432a85c507e60fa4832905f1046175c83385e7088a0c7c2de83c30bed08de764901d046e3e0413a9030846f407429890690b823b2411b864b073e10f41be905b048617dea70903e8a6310fc76483ef203a3b241cf837d1c36416a11bc2370bee3e04298843d20d114c611b843f203a3b241f7965e846f0e7c11b9069203a09442984237846e0e8481f4237873e407411b82430a63416c1be8ec8846f407402085f71f020e7c21e9069087e17ec705861f0a6208da21ed01d1d920fbcb2f8ec907de40741cf8427085210f483090670c0e2104a2289230f8e0b649bd45f79d92038c1f78441203a598c818453187be0f841f6905f20ca0eb62eb8115821604521bec64506fa40fc2fb905d006a14c483483ad048e1efc3b88d95087e08da298c10b0a62417401a85bf07561ed41be903f021617dcb2f948d058e27cc420862920ce49b482e845920c2503c463852d021a418a1bec10b0bee417401a864506fa236c8344657864e0b1a322c3ef20b90df682e83ad0fea1efc7c08771087e0df22fbc10b0bee543438245f7a062417432b903f20ba00d432285f319ba41a412385f68c8b37343224705a0624174322865784ea3e02322d01d20d2417402085f7048e07b481f437da03a4174415948d048e0df481f45f7a03a20ac3b787bd07de0eb62db83ab075a19142fb831f084e172ca1684471f01191621385f70c8a418c2219067045e10b48304645a87213041fd90648bef10fc82e4237a03a091c18f85bd058e17dc3e38963046e0d4483045f7a03a417438888d8846f1f1c11b88c286fb)))) (q (q (ReplayFast.packedGroup 6 0x11d47968f2f07c21532262c10b0e02155c79c83fb0759045608a86cd04ad0eb677183ad1d5a094c2138c3507be239a1d6cf2d084e155c1d68ee30c8624741598e08875b155c7968427075a044c77181e307da30d21d6cf2d0aae3ce42db810b084e170c2f386cd1e5e0eb41ef84c51e6e115c798846f09be01c429b87b50e32536c77c44df884e37947718c3504a23caa262c3df084e131426f8f3300e2149c159892e875b042c79684270d420acc1d6892fa91a3b8a48ec1e3169d239e2ab8f2d1d5a3ce41d687f51dc50eb61f683e102260eb479740dd81ba062a46fcd05140a17cc24a8ca4916303340fe89e52d7122a6098899700e1226629181ca912f17a412f4883919e23123abc0610ead21e64dc898b068626da409cea31d6e3afc1d38ea48fcb3aac78282451dc11d165e4891d01ea3c9208ec11d2baa0c7a38dc3ef05551bb603b8407080a162c29782211dfd1b9e36596c926124d1ca978acd0a561bcc25c847d13b51a9635287028db717141fb87448d5f12a44728c0905a6408c1f290208be3230c2f845a9902647822abc10b0aad0b3e0a783df021617cc1fc8fef009e51649eb85b91ff637347fc40739d62053c7cf82cf05860f7c7fa810b0b523fcc26180f900e63fec2ab8ff88b533fd4758814f1f3e0b3c1ef85eb0be616a426d8ffb0cd2519c7fc8d111f6116a60a783df01f251047fd40738b7205440398ca88b4318a4b58459dad7a1674180852b03aa1b122cec6a30a5507160f981c51a9d0f5e1eb864b1202123459b842f862a31821ebca0313320c544ea4345a84a12547054331885e225a155c441181908663e2825314f507de49a892e836f37e415541b58c863b8a0d1c85106620d2a0b8c2b3113104260db810902e209e41ae4171821209f42e081c3036e05c45ce8629192e09e41b288a903ee02bc0da845b0762068c50041b5815e15a423241098c9e09f42e081c30be609c40db88b107ae2e743148c970432320c59993bb03a607749a281092cae09e442494532d7a237c1a58123036a33ac43c42198c9e09f42e081c30be606dc45883d702e22e7431486170b3a281c0fe86d904f2086406989ab07f615cc373846502ea02b444783448b3b1bcc13e864f036e22c41eb862901a657a4978813108c20b642d043d78c0a169c38d93ae836f09f42f98dcd036e0f5c420859d0de64bc22cec27d02e20f5c0db88410c5202bc2e0845f015a029c0e185f301a609e419d8b9d0b3a185c441852302ea0d1613e85a91a0a0e541a245a997a223121a2c22d175a18d42d48c72836f0f5c9a2964d04fa18a42ce88b1192e09e41a281f711ce1b642b481b6868b4d141b0834505ba0a745e381fd11b90f5e13e855707ae4d14b2681290566034c2d0c5c1192e09f46d2934512fe18a4213817107be036c1fc83fb04f22144376948d1e7a47b43578c110db50f5e13e8629015e02b4b2d827d0aad0f561ea83d70b421f9251ac279149528965128eb082cf05c40b342c7870e0a020b3c4790c7e22c200ac2c7002a0b440b3432186422e524adc0811b0623b244fc5f31b211da6644895a886f3f943b48f3a881310dc20442bb8c0e02643e282bb113d27de2d385d50c15104620884668137095404d424385e2090a438d55110e115c602e8af90ae126ce5bf89b3092a2da2264c607167d027e21d809e874f131c1d341e58a221322042c08503c90f460a383d08d4b124459441438d4a050a46ac01111a91e7e386879e8e4702144fb45e78bae179a15ec04105790a8e01082a28ca307cc39145d38ca2174a4bbc60f0b6125761f48d72810f109c04345518c721542330c60712b9102e330840a825304a4aad433380f20cca1a0c2b306811d0e3a18ae68a9f17444bb43bf877e153a4a2c98f0d061234437467387fe19cc4c14657852e0bea15cc65705b1059e15d82d32035005618f801505720b1a04cc1670c0e25147d44095812a26a404c89ba945f538c7194a2d8a52034a50bc15100e127be2f9943893db017c5cc814f049926ae29180d293272d745c08b7d16f60d0c51a427384e62bd4129824f1e910ee61dc93a891ab008404088d48623351c562831114b513664a3811309b201c24b2c2d305a240b24adcf531aaa3d5a4abc48d155525261ef8c9c928b0aec7cc4927937629045bb8ba1169a2e8a455c71503fe229e8a6857e8f871c3c2f4871b11551e766d081128d83255c3e1908709b6488a273c4d31949129e32d84c109ce129a2f7d63d004e36d2161c5ef0efe3b9c0178f9e8117229c015808b08f9071e3c1879d038d078e0898f3904a20e9479582c3124e3b240f186c11e5a081c26c86428d8300f4654876f100e020402286c12c42557c79b817d084e13542b041e39e720e941288f2b0586249c764803d19521dbc3de811303c63cb402286c10395249e1d28f3904a23cac491c0812a1e19f466442c38566050478d82c3122754040384207884e3cb4103843f1e71081e1038628921b4f6c045c08b03cd1b4652c86d091fb1a8c44748fb827a02d2381cc0f0e0632dc24589ee8d8311746b045f18d8217c2476c6cf07fe1b1c5eb48eb8e161c245b148db96ba26bc2498b62918f5b243e041b983f615a40dc48c39a362e52452cb6d091e2dea43cd1b123560e9c86b486b83ae5c2a318cd2d04910e6603c93270102065c0d086310056) (ReplayFast.packedGroup 6 0x73617085c30bc20b8c19985f319de009c1d18557131a092498085e10be600b40ce866d10a23714b0f83e316ed05360138a19002e19ac33481ed005a178436486c30da234c413380b30be6155c14082871b06053446f801100de18ec1d796dd117210d44b484a511d20f9c3f482530ead056e02f96af02b22e620aac5e10d861b2401686d10ba607b49ca40d586ca0d2c09881f6816705542f085f30d861b2401685c3141a4bbc49b8127004e074c05980d506be0b7c4ba40d5941a009c1d1860b01aa2a4c561848915550356506802701a902ce01386c30d9200b436885d30b4a02ca0aac079260205542f085f30d861b2401685c3141a049c0ea88ff02b620bc547899b0746122c3058aa701ab169406a415b824e075c506899f092a12345e58a8707461694305847c82ab17cc016811319320eb2073c11300e213ac073413f805a01c408983ad02a224042618fdd23aa29348b1411580e2044c27583ad01cf054448040cb8eea3e62059c027033a0d6c133823512bd025634c808d9c7251f46a7406da8820732016ce09005a0b8c065810b0bce02348a48990807f001c04e402d9c120acc2e180950196009c08585e7022a02340aa86650cd6169ca9c846d07be34fc42d8557084e1b342be833b005a11ac23380490aa615cc206862d0ad20d2416783530166081401f89bb13da267a01fc0e31f6600fc10b89ed291a05242db8fa6807f038407380e315a200fc5aa836d00da12f409f8a3a8167170c36680950196009c2ab810b0bce216c08a808d1c120554016866508d615cc2be953906920f7c21383ad17322c6407189ba805b025442d81150b861b34065810b0bce02348a4802702aa38242be8663016600b40f682b30cd611b41ef8557084e067497f845708420814207815b19fe107c53e4205884a523476e8ee9040a3b82212cefb1e9a081478f415b881e33fc53e815b048e370a207d48d18624bec2db87b508c61c648129022816754e405942cf8216179c046914901960a020aac40f10b900fe01f969110620b3c97d85b70f6a1dcc212815508c742bc2624425a02e2bf481142cf9de644248598425205900fe01f8f55228e421c1679102807f118c77d8ecd1dce3d3401f86e31951118e20f90ad204243e4212cafd29fe505220fc2bd0b72056c0a78dc3206a41f44ae870482b732a43b787311a22519489e408d82161b342e1808d04de1c543078688811b382408a885b0aae025436685c30a46056c04680a90ad2118c3448ddb10ce1092046c5c30d9a02542ab885b022a148c0ad80cb131a0454159808d07be216c08585e70196025421386cd0b86107c34495dd128a108663d948d122d107e2e186cd012a155c69f885b022a148c0ad808308ae376c21293d106c215f20adc46b08ce158c2ba86891bb6109448695dd029502362ab809510b602340f68466811b023469f885b0216179c2ab809502b611aa1dbcda914950ed601f90208197382404a8557022a0fec2f183b508d61b342e186891bb618e43328cf90ae6032a1dac1150bc609f42f380950d9a170c05780ad01d609c413c868906e7169c2d794fb17a221a425581db0b29025604a8114817b170c43440958aae0fec26f80bd095a0dcc04180950a460ed41fc80b91d1606744699493229210821b9c55707f6137c05e84ad021602541da83f90d9a170c65d80b903f60dcc34495dd128a336205ec095076a02f40ce42cf829e1d72147c9f9003e1214249831513a502f616785730bc6155c04a84df07f20fec36685c3017a180c43440bda2925ac47f88941111218c4147888d147e12bc20f95dd01790b3e2ab810b012a0ed426f83f907f61b342e1868d0d120b3caee91492ae22514b5842cf812a0ed40ce4095876a137c1fc83fb07be1b342e192ff076e4c04a20868d1c5a0d64171957105660254b5887492ac228940268537029e228c16745379f163dfc3ba8f86876b09e4084827d09be0fe41fd86cd0b86178c13883b52d62336456385730a6e4ef42a1868d0d1218e40f6860f116212ac2be45378f924b8a1dac4df07f21b342e183b50a4f38b44b043b583fa148c084827d0dbe28d4437851b072a121434185832d7203343e483c51aa21bd43d2959d25e24ef4428836111620ed228dc27d095e186c43744df8a4e146c2f186cd0b8609e426f45278a36042c366850b0b86148c1388279198a2a7c344853719a631745dd81f30c6a0bd4b54451b8a4e146c366850b0b86148c54f8cc50d12335c29bc6790d7a20e43f887511636315c09e869703ca22fc62c8b070aca219a28dc51b0a4f009c2f1855702160fe436685c3153e4bfc980871504de376c6f2957112ee0f144f68b828a37178c36685c309bf23843448ddb0cca3862262c14f02910f8614c8112875b137c2ab8f39075a0f84b6492ef0216131477c8ee30226170c29387df0396146c36d94410502144c7978f3304b60f7cb804527889e2ea42728f311d5a0acc0c6451b8fbe1b6c47144df8a4e155c1f084c50226146c4f784df2bc1146e7718f2d186a2d3c28d8a9e8a4f155c29344df8aae137c293cf39190e110c21f8f3717523cb226fc55707c213142f9811315362e02262cee303c62f4a1f0c10b0aae3ce42f38f2f098a0f841ef83fb1e5a10fc77c8ee3186a34ac1d2846d08de49f479843e1898a042c2f385571e72)) (q (ReplayFast.packedGroup 6 0x22e25482e90fca11bc1e28bf080ab50ec22f933f248e12a403e845b08a23bac7608ef51de201dc0c2812509c23bb41fd96dd001e4ffc7748eeb07263b741018055292203d4770807f821a4b94467407da67e50ec22f845b08a201f45848bea80fb50ec22f8ebf1d4a16f475682d1248e084c3b6881d0ece49b422d8ebb10263a8c27084511d6a109c00783b127fe3acc2378ded1d5201f4358962708f216742c88bf080fb0b442de88bd0d023aac2c7810d0a5a100a039c2ed05d20d4ca19406fa8761602036c6130521012e6208f9a8047170c059806f0d1e01fc0fb808b011a149c1ca8ddb0d12510403e82e301a2178c2ab83df004600b41b0806d01b609c411e8a69054e07749a2804b008a02b4252851b11c1012e15985c3016600b4015837300961b6c25288952cf60f9a036c08b01a2155c037806d039a02cc0fb810b0b861a3c03f808d0a4e21bc1ca944100fa0b8c15983df005a06745a481d30db6251425288951b8a186ca4681ed00e63e12046c2090dbe57c417d885906c101b6059806f03ee022c068807f00465af436f85c3005a02cc34682e30d1201b406a81430db6076c02481ed0129022e0fb80d100fe01bc01185c3016600b433c8113075a022cb5e868d05c601c40a8808d017a1a240f680aa817b02cc2e1808b005a02f40ed80d5a8821a243328504817b19e4059807f03ee022cb5e802d02260eb4037868d05c601c40a8808d012a0342055c06d02861b6c02440958b86178c255408d90ee220444980e710f5022e1d6802d03ee01fc03780b30b861a3c19d836505c601c433c811302a2022c0f485810e0e1bcc17e8237011a1ae441d87b1196a2a0a046cc0b1501022e5418ac515761a5c046407f8166042c450806f0046170c059810b005a155c293863928821a343448ddb05c60d641ab823f00fe1b6c045819d2772074c12d813f008a231a045c5c3005a02cc31c806f0a4e51043448ddb0d1a0acc171835906ae01fc36d806d004608fc2ab83df01b609c40458113075a01c40a896c9153e28745f1408b872a12bc27e84bf044e075404580951e263c442618ec4812b013c04a9127209246141f59182812b2b1455d967b0a1e4312045d17f224a29ac68890be80ff02cc2e1868f0046042c016807f011659340d981ca811702cc085802d2772251408a407f87fa1994282807f00ae067ca99407f9276043c9dc80ab009101f634589d7076d01be03e806f00f2008c08580b3005a170c450868d10d20ff42a48bd080fb01bc02295c50166170c434867d005a13e44c6406f80de01f493080b3017901f6037855703ee02cc03e96bd00fe5ac47f88889095e385c12485e5270a2b8203fc06f00fa5af42ab81f7016600b433c8a9f00fe044c31183ad168a2d745c08157012901fe03781f70166170c29388e080fb07dc03780b3005a155c03e807f039a23bc1398159153e3fc444485e5270a253203fc62301a901f62ab80b3005a0534124815480df00b497780b30b8638b4011810b016600b42e188a128821a246ed85570cca01bc03e95f50b5901f608580b30aae01bc23585530b8601e46ed8da90d12199c011802d00fa01fc477850304920c8c138823f2d921e7c3d6898f066a05845e7407f839a01f6059810b1142155c1ef8ddb084e008c01681130c462c641d680e30b5a11b4b5c87b3140a144428e8a0880df170c05986890cce1a34172810b1142155c1ef802d076201bc1d681130c4613e409780ff066a0ab486b91af0bbe3f52037c5c3005a02cc03c86db00da155c6ed802303a607341388e1c804702cc01685c30022008403780d107fa5714716868d00465b245ec4023816607dc04585c3004638b46ed8da900de00b4036814b04ae01f40e980c719f101f6011808100fe01f42e740d18166042c450408b821602cc450802d25de0eb4089806f00460084008810b0166170c33c83fd118e53d4038806d1c5a1a346ed8151064636a45ec879f046e0cec1bf87ab106a1ae4562406f81661b6c2eb85570116027400885c300de17d41e481f7004200b406883e1077e0672045c0b30b86175c2fa806f0792008c20c85b10cd636a40a581f70aae1b6c0088021003200b4068812d082223847f884ad08e2105c2b581fb011504b60408dc50339034606893cb1c4e33e2037c0b30b8600b403780c70046008400c8cf90396331c03f8083014e15442b540e78d3207ba04ecac701065ac2037c0b30216175c00c86e92d7a07dc2ab85c30bea1b6c0168945075a01bca2080e680df08141ef806f059e0b0c09686231632038c04e87370e5a019c026912d1bd244ca096c02100220b8c338953302590b3e01089eb2bbd081621385a101062b1a0fbc02d25dd074e01692ef02160a048a480b30b86149c4a241cd816600b40e692ef147d07360aa81cd0166170c98081ff04de0d4c2938aa8839b02cc0e64155821602cc01685c303a609c40aa826f095e577412f826d0bb623e20e9c10b005a2c740598279039b12bc05985c30a4d05561378a3e829b2e6406ac1132d6234a2059c10b005a2834059802d01aa24dc09840d58bc2009c1d180b3143200b449b81cc816702cc2f0802d03a6082450c814d0746055413c80d483a700b450681d283ab2bfc49641d3805a4bbc0e980b3005a24dc1b2834b03ed074e01385e1005a0e8c09392ef0d35) (q (ReplayFast.packedGroup 6 0xb6448c40f780a600c407b90f081eb014c07a8d91024503de87b84e721e503d601890f100a603d487b84db1dca05441f98a8881eb11d49b38013134609742e594f7022200c48788ee50aa60ca2029c3df07ee014c8798d3d00cb43ac30b803121e23b947ce80f5089e08bc318944f21de048c07b802302a243dc03287eb094d03d6875833121d9014e01890f11dca014c58780f50aa6134c0e58a0480a750bc01890f107ee114c48a805301eb008c87b405388a6154c2698cbb19c100c60188cfb1f3900c6a1d933f011e3b94018845b066500c699f8123011e3b94018844f037a2a14514814f21ad00c601690f721ea16d499f81230b8a0fec772802f011e43b4029839300ee17e487780310bea1b6c2e690ab215e080c3b14031805a43dc358803121ad014e87a90ed0bf23e7407a8e1f08da014c49240f586b63e748768077022200bc3e8833501ea433401682ed037d0d6e02690aa866b43b41c9871f040642aa199ca85037a048c87990d7029e288c09184e10aae43da194ca85037a048c87984d502a2288a191ccc506a2119a18dc13d09790c1e021839885fb1c4441942e18a5a102216fc32702090b3e1948a4a82ab055417642ad85665402153c2b31185098e27185bb07ca31aca0a42578b8a0fec1dc92671306004412b411d8d1a047212cc36f0e5103161b780c52c6a1e1c3b042578b3e08fa122ccb1062a2a4a11ec4b3045a2c443e3422394c61a0c245898e842b038c58c41c385ce0ba465f836081ab088c797405b8caa00962e4802524ce004c57c8215280e016ca7592ff2be6070c5ce80d5047a152c972943315820aba11ec02515f2085408694070b9257cc0e180d525fe53ac1409271047a15c41e98ca4847b00944d340d59b9a0e5c3ef405b8c52116c6d28b9d0b92070caf98025284653ac57c9267001e004c3734025804e18a41d8845b08be09140698a2d03f60fd46e6802501aa54bc566805b1159035606a823c848b18a422d85c929c257cc1d88a2d25fe3734012836506c208f414e8b2e847b08cc57c8214846f27144c38ba084670fec06942158caa18a422d8233042a269c0e542158466008c174821517ce18a422d94eb24e25b4a119c62908b61724a7081c300460ba408492ff2a9217fa111c46f1e6108561028af9040a4cfc0694205804600520efc5bd03bd07460b181d083ef31dc47287c683df1de409141ed83da3d5c76684db1ea507b62e88cd083d34514038408b8116088c87f41d5ad7a12dc5ab415fad7a12dc9d3931c807700eca77407f9fe20754626807f04fa2a7c0f98c8d257a1e9c3c180db19f2377cb5c80bf176a2edc131826126c6013411296251f7a2da203fc27d1fe207546268a9f03e632340af850b03fa377cb5c8127176e01fc9b1415f9fe207546268a9f02be307c5b4964d080256a45e941d5ac9a4d140fe8cf91bbe5ae40638bb104fe073459082090a2e1f8c6c183ff0b3d074e53381cd84fa2de45d0419f9bf60fc441b418184660d220bec97b180905ae112825882af167c36d85b282ab0ba40ca8ad512b105363548348829718cc31a8bbe828714fc25c413f8e1a23ac5b2412d80462b22092c6a300464f3a08ad23f09f6094c15f40fb90be03ec430410f979a4bfa07fd65b0261039e13c88de813f05f404f40d585ba532a068c5c50be902f62dc82148167042401240ab8d6e056418d40a186a212b204ac57910d615ea006cbd5190e109c04a822f001a4d04038400d801a3f741838fd8812b0254223844523b902567f184431fc1003622391c5001a4752045c5d12042136c882407f84fa153417a851f0c8101f65d987e280ab5ac463f85c10caa112c36b405193d2171c2804037a876116c228845f084e01f499f84a9248e015401b80510b7a084c3b783a101163c3c122807e8117491c2de82130ede1cec3b3926d011602541228f15030a138409295251e2233047824095972e161c0c28f151bda1234046c10b1741022e76b8ec51bda180423694a100a63b4a03fcf651da21384619405387ea2a42028c3f52876116c22884271eee0c7c7b48185024a01dc0b58f6f048a13bc78c8beb07aa340c00887f8806f0154a1d845f267e491c03e845b08a2109c01b8f77063e1c4c7b481850b0a09141d08f18806f0154a1d845f267e491c03e845b08a200dc0288f6509c23b42028c903095216f41098767084e01dc02884e1012a3d72028c077120612a42de82130ece49b42138ecf08de37b42028ec50a5a0f1408682e917ed00dea1d845f267e491c25480550b7a084c3b3926d00fa116c228842700fe022c03b80371dae3b4c767852f29c900de03b83930b7a084c3b787470ece49b43b98201006e023479b8d571eba3db423780f7252e077c20584070e2e01440c086b30d6a17f402987da811b16f40c28125179224143a28f590012093c122846f1e863c4447b825b0dd9022e7b28ed1074e3d8a03fd43b08be4cfc25480550b7a01f422d8451084e022c7b28ed1030a549403f8f228117491c25485bd04261d9c936877300ee023404a808b00e23b0c23780a1294a2bf46f6812304b60bc476288f71d8d025693687731e6e3c042378afd080a0bc4296810d1e4d02367ae8ecf030a05aca92824f048a3c8479f8f0d064e233a045c077248e12a42de82130ede201c0c2816b2a4a022c086852d0ab9) (ReplayFast.packedGroup 6 0x60c0948185014e068c0e540a7830609f4682850b19f607440ef8cc5014e02b40578ab5125231cc68381f32976272434a888f185d03b655780ec83bf186c24791bd21ca246c8f041d183fa1b140d1cc73156a154c0478bad04fa341431a81f30e1a5aa430d8cc5015e158c4948b170a1a34020c2c279030604a4038827d1a0a07f45b08a3903e61c3461e87ab0e9e1fbc41a81850a1633ec0d18b93014a57e42f08b8d1a8a2db409e934d1266123c66283ef07d202b405791bf21b24d5427488fd15c6077a0d1d6e90eca2e34b5e8b46830b28e40fe81270226072c5c98d3d0a3e2112094cbad04fa341431a80db2d7233e405f8129173235145b08a39151657e40f9870d187a2e4cb5487ab0f4e2c4c41a87832dd209845c6852312d24a9c45c418383fa09f408485c10c4a269c093859e825302fc31a82250e4609840ca82b90f0629545758bde82470d9c56289891a0d02f61b581d0814b008c3ea409f8082137417e4079821632ba01bc0371dc900e633a8d92806f00dc79e80391e9210fc03c8f2a807300dc79e86551e5600e403c842904ea3d0203cc0bd006e3cf41688643291a135c26e84cb09c625447a28f471e8620fc0914039806e3cf4757844100460e847a5833d2b56597c5a7812307da254426e84cb1e8a3d1c41f8f42806f171409480391e92195402d82331e56001cb26802311fe00dc5068a348073008c7a58039025217149a08eaf04a6008c7a5812310160b6c052876e807304a47578253088e16e430b803900f2048c40582db0ede511c04f8cb882530114a298f49025231d40118f4b0bee0614aaf845d1e8e060c03cc0791e550616a1780230bee3d2c22e80af1e8e21240c1c82d024504a602285c500463d2c3e085b9084e11742298f471e82204440c881b100e1dc433c880b0bee048c99f86e514223d0c297855a814b185c0918eaf088e06347a0809f1e8e113c1178cc52876008c495409f84e63abc0c2890509c202f203ccee500f2011c04f802301fd027e99f953280f3011c2e280a51a7a0eec03c8eaf013e3d0205ec0231e9502962e28d3d07763abc0c68f4080f30acc15b878f1e3901ae8f082c5232100ee3e282190a41001eb269345000e325c084827d0b82008c47f8a3d0b821784312897f0b4e37e2003c2b300f2001c017964d268a04a4155402f84e604b401d83ef00ce00bc881406784a2093c7fc403b84e6036c01d967f135900ee13980db2ac200bc03390b2805f09cc12a87930ef63e7a003c0792c9a4d1409480db0566082c0c18007055604b401795611dce3a94258803b00ee3b7c56b8eea805f00bc75e88b71ea900be16180bd0ede1ef497d85b91d62111ca23862b1e9e09c41438f0a800f060c10580db056600bc019820d2c761dbc003804d00461cc43de82ed00d6056405285df25f63ed499f8fb0814b453c7db914b0b7a0ea499f9142805f082cb2693450252036c01790b30046068c096956100cf566c881402fac9a4d14094802f1f2a008c3bd81a31f3d00be105964d268a04a406d802f014a01343bd80671c7609c4397873928aa0a24155c0230345029622380db004642d42da80a5187642c456b90a6851343ec14390bc830701e4105964d268a04a456880db056609140c481830c3e01c4145802f04ba31a487280231626029461d828885173b8c79c8c872d2206347968f31089e513a144d0b915ae437212ec5df2d5a44ca122cead1f363eb4b3e8fe284175ae413e80c9974212245c540798566082c01182ed05ce040413c934501b601e40fe96b919f223740648047025a22241228bb10dd223041ef96bd095e37aa122c951197a36cc610420b849209e41388023050e0bb41738101041617a42f98dad083601fa105c2492c9a4d14094820b29ea08e2105c249050e09e431193452c9a09f403c87ed0cae03bc43785eb1afe1a0c0fe848511ba23841d885028407044c1f98f2c834723c4176412fa1520aac86c40ed81da46f2077c27d10de298c24496b90d0503b606d8f392b3644ca05dc0430c3a02ec09740a59c8610ec2fc9372813b00741389383158e0a1c66c809d051209e4077820b014a03b42a18d130346336a077c28901da1594b0384e51a260b92076d2d90b5602942b5401d84f209f400e8ba103fa4bb49c196bd13265ac4242859a803b09e40fe80ef018e02fc6ef92ed2c9a4e0c00e80ed0bc6008cb5e8a1b06020bec37992f101ee593417d82391282195c19386370c4503de56480db1732085c07d805f0492566c1558fb30e3a1bacab089ed27ad03b600e827d199e5ac454f8c8d189a2ed45db8c3d0f4e1e0c1308225173100761ef80ed0b3e0a2c0fe827904e203dc00e964d0a2e29e207bc27d1742123c54f8b8116ba5af4a5f8b7c803b0f7c076827d03fa024407580232d7a00c49fd88af001e0dd402c801d113656141768ca081db080c1ef80ed16ae1a8caa896bd27f6008c07b827d0d8a180c25b848f15ee3412101c0f707be03b4351955116ae5af49fd80230d8a180c66284b715ed03b607680f7ac9a100207acddd08d10196445840080a71b1c13e84670a821922018c52b04fd0096772803121e2014c87a865521ae05641f98025021209e453b8a0d0489014e01890f11dca0fcc01190f70b6a03d48778053006243c477285c501ee21cc20d8065248e048c36d81510d62))))) (q (q (q (ReplayFast.packedGroup 6 0x16a4873401d82260fb4101400da1b20b6c8df400780560424afc83df00a60034b5e81fd005e5ae4b26934505f60c0437986f90d564f2c9788a1b04f2008c1fd801d15ca15a407b8c79000e28fa017c02b02120f7c029800d00ca07f42a280eb025a01fc0428023005d02160758d5f017501feb5e89df096e169c2cc85af1b5100be06d89c12d1a40dc472967e8057014c00696bd00ca07f4015802f03b607840a2964d0306008c4c2812d00fe049c9778949199d01feb5e852b0b3a075430189c111ca029a029c00d00ca031c0298023005659340f096bd020e14ac2ce81d500fd014e063800d2d7a01940fe83df2bf20424042808701d6357413882790046041c1fc888500a602b404e8992815b04b4047827d01b623d40bb83a5017e013c87280ed25962b1c66c80ad05662fd427a88a880a753ec43685a700a502b65638cd90c36180c5fa87ce810f0214063800d2d7a01940fe86d9015a02bc44786f325e2158c07580230185021608495f907be031c00696b919f2021c00e812d010a04a2063c00d005e1514b2683010de60fec9e5402f801a168c015964d11164d82015d6bd08020c042958d68801b01940fe827d005e00acb5c964d268a03bc07a8ba1001a031c1fd943b267e171404896cb2dba14ac038801302ae28845bb8ad10912046451b40c781ea060c077802b19f2031cb5c802f025a021c076812307be074c2cf85ac824730d40918b18801b03d40c180ef005633e4b5c802f022657841ef800d025a021c094cc35163203b4091c5df025d00360158279005e03d407781132bc2178c2f593cb0dea1bc437981cb0246008c0c1964d19f21b6c0068507053215a422783b109ca1854b2d862f06c1048e07a8023030603bc0158cf9018e59346ef802f00ca036c143933703762f542d3859f02520f7c37981230396044c0a186db086e141c46184c12aba0554122931f0516097486f412387f6148c2b98175045903d6011818301de00ac67c80c71bbe00bc03281fd1732188c99b85a70b3e048c2bd80f511321bfc1fd823c824700bc015818301de2e6467c933702521bccb268573170e050c36d85070245050e017802b01de060c6ef828717aa5ae4032827d15ca04b454f80ed0a3a0bd2094c59f171e164a077c02b2d7200bc0fe827d030609e443780ef0d0604a4242857b11c20fec2354129946a001c9a28ddf2d7207f413e84af0dbe21bc25f80ef0d060f7c24288e10ad20d84570808507620fec46e93cb053a1bc419c822526de1e0c3d3954f12790216b5c80db15ca04b410b80fb2b36017a015c02f00ca07f406d802b07be0424042854504f2008c0758a5f0252072c4f286c1207207b4b3e808a82530214017827d00ca09e44378a5f146a00ac0848545025a03ac01181fd0a460fe409489e50cfa15fc47086f5090a160c341412985d212dc05340858a8a0194011808501d6041a042c085015e008c015806503fa148c0758ad30186158c4b140c395a625f43e34085804600ac084802f00ca03ac083852301862b1c66c80850ae627da083c1fd039627943ce40c3805604240118ac901da03ac13c8271005e01940fe852307f2264c05f94fb0b4e164c4ef8573045902fe0948b0d009e05da042cac719b2511403fc6030f8d00ae0c1802f00ca07f413e80eb00460244b6f802b00a6279433e889b0af6156411640538f3a258c3e38107028500ae03296df025a00bc13e82792d96024401180eb03fa333c52f8a3510de1224247868311c24e7c45980ad015e19f4b2d8cfd059e00ac25c88af014d00be03281fd0e1e57e450683c70d8a09c40c1802f1a2e03ac03f80530412256a03fc27d12fa277c29d8a2b08f6242a029c12d01d6180c01180db03ee5a3463b90370f8e029c0198213073a013420e87cb27f61d9c6328d3318fa11b40d4800f24da053c9598ab120fd00be50686c70046060c2f485e104f209c40fe86c5078e57e4387806504fa5ae467c80c7010a00bc2b485652876269403f83c11fe23f0c0e68b68805f1c3cafc8a0d03fa1b1413c85e10bd2060c363827119f2021406380bf078e286cb5c806504fa014c2b18a272876269403f833b111a0d3c017405384e2142c13e856b00a6227c06180c9019b21541f4805e818721d406680c315a227b450f40cd96e227b454640c38f7638bc0618b991465029e06d89c115ee2cea032c0a704f201940668ce304fa2e84afc88a4819b01940538279004607f413e80cd2bf21b146828bad198a18d430d8485091e324c5448c4f2d7207cc187860326c62fa419d82ec819b0194053827904e2008c13e83952d7a34145d68377198a33ac31a861b090a123c1148e210bd60614b5c8777019a259c6388ab3198e07cc13b8b14819b033413e8d05175a18d4384864d1042207c41387ef0f62068c48f8c6d156a1a5c9e484ed0ca6127c1de86d30d4e34820d1c27d1a0a553c18a8887198e288a0c2ccdf085e2a82032c0a704f231cc55a896b06120c5461780651a0d04a606d8b0505fe0e92053c0a7030606145ca8129198a513cb5889eb17a104a69e586f3022607f40938183175a096c33e96c92c9a4d1409487d31b220ec42af8122830b060c0538bad04b609f4285933f04f20614b5c96b10252351466295f90a4611ac2b18534830b180c33e8cd9198904a66f196b11989029e011807104f2) (ReplayFast.packedGroup 6 0x10b464382cb1e6101de04f8f3903863b8c100809f1e7206d41d68f3b0b7619541cf838f07be034ca2889ab06fe15d4213845508c2158c1b9954d1e623ab425987b50f6e01dc7998df724da1f6432d8d050542055423692711bda101424c8bc11e0e14cc07280df04b204e443e4155813e3ce41cf83ad135606d4a28856306e612cc6fb842702aa3b8a0dac09f1e7251440de82b3075a3cec79b84dd084e06d20dec09f04663ce20aacdaf02d9027e1cf809f02aa3ab41918f370b6e185c7718bd3037a13743ff86850dee1ee478d82d7102e00dc93f832726323cc204fc3231e6e3b8c04f803704a2323c1cf83b0813f081c77183231e6e248c783809f03790c8e103861706460e9c7988433068e0eb47718e0f1e7623643df8771254600dc49183a5169d0d1e191839f068d0e9e1918207073e5c6c1a34323876e0e7c30b83b518a20eb41d48323074e299c771839729a50ed61038617035e5c6c2848ee31e620acc21983a929a6050c1d243a9873e0eb41d483ad1e76135c08982071d5a0ed479887cd107e3cba1dbc39f075a37da1dac39f0c2e31441038ee317a606f433c84d71bee044c41f80391e5e0e5c6ec43a78c2e2f4c1cf861718a230d2103c39f0c2e0e9c5e98ee3040e3cb41d684a90752190a1d3c0711dc63cb41d683a71e750ec61d683a99e5a3cec6fb84e309ba01c49af8f36874f10fcad543478c2e31447968ee317a62d3a0dec3ad1e7505567568f071e5a0d1c771409b837a026a036c0d724e20f2c0aa806d0bd603fc152825c87470fc41bd42bd8216055213dc2bd042d039e13d80e6874336f4057409f8892027a09fc64b027d071618a81c481671954059439d919a005217fc10b05fd07060e08618868f091c3b54187830e09720e3c347038d0e6616d875a872f37f441b4005898e00121bbc04f1c910d3e2dc92bb07b64c4215ec24d09c600ea0d5c35307120e1c0d542b5a1ba37b485c424f81ce2d82119c1c3025a05b40b3c65507f2059a116c3890e41077e25b8c7683870a44096416d8caa05b407ac23301ea02b42458cf081eb125424480f482db28b432a8b9d174a05b40e18629084e36941ef805b025a04c405985f106ca148c1c4838725fe0af40ef84550ac612cc1169591053207dc1278329062627cc63d4299915e2e42116c655173a2e940b68131002a070a0b6c655025a2bb432a8b9d174a070c314805b025a02cc116816d018d08b632a822d0c8a3412116c655173a2e9405981c30c52016c096816d8a4622d42b4930903f60d7437986f102de08b452f82a32aa20ad498e816d10ad08b64b1931f0459070e32a8629025a14a42918c05038622d43a082990251070e32a812d0a52291c1bf8523173a18a402d8365026217c497f81df0ac612cc09481c312e235220e1c1c30126123456d4299891a294c5ee8bf306862fc206dc29906ee036c65742df8ae61194a2842918caa269a096c0230caa034c977812d05be2c2c55e834f0c12349c148419f8c0e067c26443738caa2e72186cdc503390c1e48388e520510b7e32a8a3c80a31954028412f825e079a15ec2df0029009601290e883ab5af40ea852a850b0dbc060875e834f069c0e940bb817628942238f54833314ec6c994c30b4e13cca9e8423033253d205dc4411449028e05780ef061a02ec0518285057a02bc183869910761afa051c0ef015e02ec15e8285010e028c186c51d018d028e385883b01450a16057833b0f620a14043865101dd0c1e13d80ac850b02ec15e80af0f3203bc17b8285014e04ec0778753117e031a142c35906aa04a41428106857b02bc18680ee846f20c415e83b481b70dcc14c848501b5001e003830680b7001c02d41c3800e08da013c0270385088e0038222851f001c1474393800e21e21bfc0070bfd0df600383d686ef001c2414373800e1a921b6c00712890b1e00382c686cf009c339435f800e26ca1adc0071b9d0d3e01387c2867f009c476433d800e236a19ac007124d0cce00385888663009c1ff4329800e2402182c00706f90bfe003866c833b001c0ce42b5804e0ad206cc00701b10bf601383d885cb001c67242cf800e2bca162c00711f1007e003801e8573001c3eb42b7800e104a155c027197d0a76013885c8533001c3814173804e05ca144c007067d0a0601386dc84fb001c5b94279800e0c1213bc007145d09d6013867684e3001c59a4261804e0f3212ec0271b51093e0038b36848b001c59c423d800e27e2119c007164508a60038742844b001c4f1420b800e3852104c00714c9080e01383ce83fb009c4ba41df800e35ea0e9c007299d0746013896e839b001c4e141cb800e541a0ddc007127d06a6003955e8053001c0144017804e005a0d1c027109506160038db68307001c7454175804e1a7a0abc0271121055600393b8828b001cab84143800e4c9a097c02710c902de00380b68173001c05c412d800e0a02094c007138d049e00389b48247001c4dd4109800e26ba083c00713a103fe01385b081ef001c4de40f5800e27ea077c007133d03b600389e681d7001c4d840db800e2782063c0071409030e00389d8817f001c4e540bb800e273a057c007142902b60038a12814f001c4d4409d800e282a043c00713b9021600389f080ff001c5074027800e009a032c2470829014e02180fe805f0acc08b89128057)) (q (ReplayFast.packedGroup 6 0xe642c789548137049c2468b848103067404080a905e60d841b281fd06560a7c12f80fe809f008c0ce9149012e013c5e88043035a026c05480b311ea001c6c2826507a20cfc10340b38be60db4b67888e8137013c5e881ad008606748a4809704e206a405b82e70bd617cc2f188f5019e0a6c1b6404f809e50c42f980b301362a7c62f863711c20c5417482ed052e330c0a28882813702cc02785f30bd650c40ce914901ba0514291809a81bb0bb416c81cc8167013c2f99431012e0ec466c8ac7028a34b447a404f833a452412d809707be109c1fd8ac90166000c05e817900e2109c4b181e908ae094402791a71b4e35ac479404f89c6210c02791c6817b44cc8de8687238902ce1fd85f30bd606748a4836d2d7a055404d85690ac608946098ac1096a0d2c0f7409b86da055446284b702be169c12e4097a8a626ac516945108b211840168cbb016605b458182e9096e23140bc409385ea0c541924077952603b403c80770126025c980835317da25e4189848d1962326c35182a326020d4c5ab822d054a18fc00b4097812601dc6298ccf1c5e0c3c5288bec812701dc07681f100f2310c0498b01012e314c7178acb01e21eac3d7874f194a5af408c8cab027a144405e965c812f024c980836304de05845dc4093988603b403c80930e2a4c0419d8b7704de2ee437793bd1959024e621807701da01e46298ccf1c5e1c34187870f0d462fb45bb8909033a0e0c04b83012bba1ea40f088970f0209b49848092812f023c35180ed012e32441808b570ad2496c16e952e81270c8c0b5407780ee142c97780770a16024cb6482291921024e58080ed00f2314c25087af0eb21e9c03b81f116ee024c2468c9b033a062c07a81c90136037207ac3690e4e08a40b29271192210346564077800603b403c807701ea314c0b48cad0372310c980833b0dde2dda0dcc07701ea314c0b08715037105a603b80f518a6058438a8169188606e61d7856682d301dc07a8c5302c20c7438a9301277a0d8a0b0c0ed00f24c045bb833b06a6310c3778229195a4bfc2b18c9081eb01dc1bc80e184b6067203bc0ed03e201e45dc807718a61c3425087ab01ea08a407092712292324420683bd195a05845f68233196207143cb8cab2d7a30920b0c0ed00f212843d3870d06d207c40c581d90e4e04440b0816502d22c046218357037108ce03c870d0466309409d81d902363292119c0792d7e32ac1d38ca4831704e409d813d184a10ac65540dd9602232c0c540bd8eb2058c06e80bc840f0d1c0438179013a09644ab80ee82f305e41d4408784661554043409d86860274103848d19d10ec666b8c5f010a0cdc54f847f199a0d0c66243a782360c3c28888fa85ab00b400a41c188ee0702085c2d5074d011e0858046849f042c127406d821601b21d6c10b121d0a3e085828e86ff042c1bf43a9821634121d3c10b11510c86085832086db042c1b642c782160b1a1afc10b06bd032608580c8867b042c19e433582160cd21d2c10b0f3d0bd608582f48667042c19942f382160bca194c10b06510e86085843c871f042c40742c582160b1200fc10b003d0ae608582b8856f042c15b40db8216036a13ec10b04f90246085809086fb042c4fa42458216091211ec10b04790d1e08583a0866f042c4ca4229821608a2192c10b14c1073608581cc8647042c2a642e1821658c216ac10b2b490b2e0858c668187042c06140ad821602b2155c10b184d0a860858c028517042c58f425982162b0a119c10b190108be0858d14840f042c68741e3821633520dec10b19e106d60858c4a834f042c5e14189821634620bcc645018d03d608580f481ff185407f415582160df4682415191ca259488f40e5828e069a06fc0671f3d035619382dd06b9027e089809b82a2000a04acbd101520aaa03bc26f1771014602880d2808f2e840648b6b091a03aa002c2db00e1000e77180771e5a016c02383ad1e7600140018f37013e3ce404a8ead01364cfc08984d3069e0e5c1939319075a0254756809b00ee3cb402d8bd31e763ce42da85c51e62035420d409b80ee3cb402d80471e763cdc04f8f3900e212a4270834e812b01dc796805b008e0eb479c800500063cdc491817900e212a4798803d1bde33ec0f140058006011c79b80771e5a016c79c8f071dc60e942dc80051d5a025403881ad2a8a3cc41d685f70dca37fc7994095875a3b8c01e811100ee3cb402d8f390b723c1c04f84a900c9001677180771e5a016c79c8f070bf6027c6d54003875a3cec03b8f2d00b63ce404a8f310bf2011c79b8037013e3b8c16a825105ae1f7403880051bde2054799800324da1b941708576812b00dc03b8f2d013601c404a8453008e3cdc756818900ee3cb404f933f075a044c79d84d30ac220243b8884f1dc5025602380771e5a027c08589ef010a265499f86db0129026e01b8047022201dc796805b1e72027c06f845301363ab206fc2cb0e49011e1d680771e5a34f406f80771e5a011c0aa8ee300b63ce4756818d01ca3cc41ef844f0649055615994cb072d039675680771e5a016c5e9828b01bd03563c883f701a9037e79d807101be027c03b8f2d00b63ce422e9431028a044c01b8ee309b60cda06fcead00e23cec04f80771e5a016c79c8ee309520634798844f045e3ccc2678cc4813f01dc796805b1e72) (q (ReplayFast.packedGroup 6 0x1dc98c8ff108ce13c2062c0970d62167c1378051018a2e6409c85c5030e0cca09cc0cd04de01445cc8023012e1ac42cf8077164209ec0a68394819b01dc99f817c818b025c358826f00ee031499f81510e9a0cca062c0970d62167c1338265004602440ae819527f208fc00880210562053424096dd016f014423380da812f04e405281830bd2008c387819d016e01dc028816f012e0d840628abf02ea17dc06641758046014453c8b0304fe0574198829f112d03160c0823502e9025e05280230e1e0674028893703f61b2c36386c5028a50ec0d889cd14f2057404b80c482df04e405281830e1e067405b807700a20d941ae816f126e07ec36586c7130a1b140a2943b03022c820c5cdfb0cc2380a0c4c6110346254a0c1c01b027102de0c481830272008c980813d157a067402188d5060a1b2c05b4189830604e403b8cfb260206240118951027a05b42f087cb00862f440d081970202080a0c1c13900ee0144124827307e6060c477406780a2019a0c4c13900ee01440ce8023030617a409e816d18c6010ca6588d71b160a220c1c02326021b3c0ce816d04ce19bc17e406780ce037c12a910282cf09940b3814282fb014453c416d85ce493c05941678342232402c886c82a30144533414dad7a2afc9fd8019262a0dd2012c051004a3f9c12991ea827304e403b414b964a02ca09cc189092a02ba062c19d030205340fd836080d7181c03540978bc217a4306829b019d01fe15d8b9880b70544872800523c101460e18a2d02ce0d1c0be805b012e01441bf816702da514497f856306e626ac516864f0e2a0d4c57886190baa09bc25988b5270201fc0568259026607c416e82fb027206f40d381b5045e0a2c0b280c480ff025c028837f02ce05b4a2892ff0ac6193c38a837306a62bc430c869504de185c384814b030619341b5881f0ca61b54676848d00fd060e623848d020d05f60bc816782ce034a04bc0d300b605f40c1809710fe0b7a0c1c3f901a505f6516805106fe26ac1b9945126120e0430482ff0c0a26840ee8c790ba9037e06f8fe682e7370c0a78c1882bb0ba400a80b281b3042c54f40a380c602cc05181b319f600bc00a884d118a036445a94510642054206cccfb014606cc031802f0166005442688c5033607e406c818328a209dc66292990b4e10c206cc0a307124c22051c0630fce057203dd48d191652349ea8dca80c7018c5e8402f80364c041a9802f06aa0894963402f82e64c041a980b306aa02e49c0807b11ca00549778cfb0c4e043463b802e80f705cc980835301664bbc67d8071001a08dc00a8355073a028c1ef80b9084e074c56483ab0f6a1efc3be926d0ee205f4872807b08ae4bfa03dd0b907be0d4c18e90dd056a430403d846d0462096c1c3838901b20df4b5e85e307ba31ea0bec211123600aa017cab51a0e2c5c189802e81474bbc980835306aa04740e18173016602e43138cfb073a0054254810d014605f44628209194a018455a40a399f602e40518ab5056e00bc1898d0682fb0ecc67b4173a6020d4c346415d8d1a04f616c812985da02ca08ec68d0be1042e12c849301dd040e0d682e681cf07d41c287ab106a5ba2059c2a10252039c0598c0481cf04a42498bef0216040c073410b82164e7c0818be5116a2fec52d8c0103e22b7c5ff81650d2e04f40f287f3050a09bc5d3410b891a2fda081c48d17ee125423f80768167125405940f1892a01da073cbff14b60d0c5fd40b38be62fb2051d2ef01ce006c2b480b30a56006c08e9301254a042c24a80a281cf006c0598563021a0a4c29587c718ee5af4472817c8167158c00d807705d20434149852b0526006c0ff871526020d4c048859f10522bdcb5e86e115f60704059401b8ff6006c03b8073811a1254091401b8e2a4c0405292ff25de1fec00d807308b6117403b86c72dba003c00893fb06920332039d2ff003615a42b180e70ff602940788073044a074c9fd84b5020601da087d205210e0ddc7aa410380462bda039c7fb00ee03c400d92ef01ce1fec13780a50046040c03981c308ce0a1c13d41038d4655449fd81d515ed01ce97f801b0ad2023403984e5092a09e2039c0f125fe006c2b4856301ce1fec052930100e606ac57b40f1a5fe006c2b4856325de1fec38a826f014a4c0435888ab0ce22c0c61182c305660d4c0d582910d8e08e4233860b002e196403b811f137e29e460a401ba5de1fec38a92ff014a4c04a288145005a1b1c2f085e92872006c08788ab18460b740e8834901e2040c5fa8ff106be29e403b40f184ea036a00dd45125de1feca1c802d15921b1c97f9301028a039c052801b2aa207549fd89712d1a31dc81b81f715ee301a00dc1ff0e2a4bfc980814525de1feca1c80490d8e00b4a2880e704de02940a6827b01e2006c0ae8a2b02d60d7a0aed43902e60eb45fa85ee81e307fca2892ef005a1feca1c80e70e2a4bfc98081450d8e02940a6827b0092142c9fd81730a7a01cc25b80f105aa0d8c2b2815c82e700b457b816882d725c4220844718c9030e1f784a8803f007c11e8315018505a603c835f02c3124c0754155971a071451c40ff821a268c17440f5927a0c2c61c404b873e012c25184492e36438a078c173067103b62cd848d0415037622a92fe81870a3c1658487018502ce5c882990032006c0bd403d807a) (ReplayFast.packedGroup 6 0xb46c8813d0026171435686db02ba33ec03780b301f600eca1c80470742384c1c7406f802603440168d91027a1b6c073819d058e1c5459292ff00de158c41440e7800e039a07dc32704ad004e6c8802d02ba04f42e280131306006c0ce943904be1b2c1b0829f06c9004e2f086c70d9e3644016815d0b8a1bec140818924ce004c498801b058903b62898a3f0225039e8a4804681cb027402340b5811a2d6c71580b5146503561ef809d033a49c406440cd9e9a3bec7858c2b1e9d02f6b0f847308cd02c6256835e8147028c0ce81ff0e2a22ac1c540a3a67e013c0e180a3016609bc0588a3f017a2c0c8a68c7f08d60d7a065c99d122102f6048802318360d02058c26f009e028c01180b30d9e02a4058924f0cde191c02340b1826207ec36788a6815317a4059825f06620d740b840578a4a015a02ccbab049d015e29493fb093a016402b81fb154a1b1204ec0070339013e01e85290a46028c1fd83f9229209bc122804f07260422027c08d009e0f7c0018493042902565b08155172500f6016826f19f614a429180a3007a07ec06593090ad202c405486f3017a02542578871147d02564b1809514822d9c04e8ba2819714a41378523014602f4294826f0a46028c4c9808d067a124c1c9403d817214a401e826f19f6148c0518bd1172a047417584b7011a23140f78457182e2b3c5cd927106862d7c2468122807b09bc06680cb19f614a429180a3017208945e8808d005a00f4014856324e212d407687c6807b00b406680b90a522f4401e815c819b00b4051852919f6032c06681b3035a23144b184af2bba057a066c1b3035a28fc3468962819714a429180a3017b0ea46718b93171a2d8451c8127027e039a01ec361084e33ec3c2831d064e0d941598297046e067401e80a3803e001a01ec19d04b612bc4b180711946028c86c915d237e209401e91b51ae246f2051c6432172439c61687b50efa4c3c11590dd0bf635c48724085ac1628c2027c48d0b35007e03f819d04b601441ef850b014617cc1fc83fb004645240278ac9003e02f404280cb019a036419282f5012607cca5d85230d2e3332066c05115c9032e02880fb042e1a1c42a409381260362042c07f07f20fec02785f3033a452400f805100be2b9419b8084817b0144564819d04b6032c01080bd006e2f4c7aa805f01aa37f4a4640bda28e02f406b948d019a0b448a740d79ff2488c0718c28819b523434382d12455007e0288427003e5ac2065d0b31de64424ab08687220503163de8cb281470cec03f819d00a217cc1fc83fb00464524027863d0c460924166836d1a722b9405989210bd9025606b86470c3a098201dc051007609341698b9880ff0254137801507be4c0419d83630566008c03f8cfb17a202e41129409084e189c07f83f9018a0ea45e08c490146031a062c23700a22b2463b968d00f652340108065128501fe9808095002a008c0ff826f0a4601fc11c83710fc62aa4a7a82f902b901fe1fd9301012a00541b18023056609bc291805107be00ec07d805f1732085c56483f925fe1c6c42a8263049a0b7403f84270c4e5234a6180cb1ba101fe2a9836305660cec028807f03261d543c180c51fe2558421f819903224022062cc45177a02149d081e280ff029c03f828a81471bbc680409580360054017930106a602cc346813100a2016c254839d07f20fec10c824d1732085c131885480ff124c58340219592016ca46810f23790056980835906aa00841c481f9020a02cc1378023047218ec00a402184de008c1ac80b306aa0e2401081f900a22e6407d807f00760ae4169846d049a25cc9d294e305de166404a83df153a0fe442a4095812e1ac4356404581b2046c662402180c6008c6f880a28033014477382531ea9001e0228095012e0144011800700762e6435b96ae800f011400c8007012e1ac42cf8d9104de025403b80512b3e09fc44e8151029a094c1ca85190e560fbc7fa4019800e025c358859f0046024404a807702ba0c9c11f80110032008415896bd2dba2522022c007012e1ac42cf8023008a248ca8b832702b9011604a80970d620314022936105c25b2418240c59b8a025403b80c504da07740eb8bb104fd03166e28007012a01dc134827f2886039455f4007812a025c0288023000e23bc31186b70c79001e04b8077012a03141328023027a05b43588091000e059c44295730bee09fa062c051186e0fcc6314095812e1ac406280cd0272008c1768bd102ae068429588c9028e21b404a8dc501b504e606680c5012e1ac458180230b3e363413780cd018a04e40118b0303a633ec03b8dc50cbe05bc04b86b11582088a0b7c0510006369c1f2817682730334062802303660d5c5818cfb012e1ac40ae859f1106545c6e28178819b02cc0628cfb00460334a8080430cfd033601180970d62167c048826f016601dc028815d027a56440b78dc506ca07ec5d886af005601c416d957e818b014401180c5016604e45cc803b019a0b4c1264139818a02cc01180970d62167c048826f00ee04e40b78015072e4cfc1f7818a82df099c193838d047d04e605986b100a2188c31e867b19d5031601180970d62167c1378051018a0924311816d0272175c19982972d7a4d2c11f413984de01440628623012e1ac409c8801066504e61378023018a0bb499f80510492)))) (q (q (ReplayFast.packedGroup 6 0x5af401b804f0a5500de44b86a305fa12ea017c08d027e03ac5a18b5b16ea28cc2a3879505ed00ae5a180b5027628ca014c50b005a021a012c0670049008641e91be802318f41688622801b1ef439880372a7e0fc489d829523610026000930103390016468821d23d90006002800105ba22aa002c00105ba532c008800d2a0206fc0118005014604b4004830d0042045424d402181662d2c04685150135003ea52912c801b0b741938ccb047d002600496bd00020b74a65800f01460c3449d4009ad7a001400082dd014603b2002c00105ba028c092810100462af438782a88003008c0068001001200ac069800500560024006800105660084014948d007610e2010c10f02160acc0698ac9004200bc03d8195119e0a4c194402f81de378412c402b80120034000812d005e0016059814111ca001403884d905b600aa017c12d159208dc15982130ede1ef401783ab1a3e00ee213814501e500be0148a3325de0272014c0fb00063d4c0a98ecc801300349778008801b0004006945108b2210497f8051033a035401e927104f90036000800d005200ec0178049003e025c00a86b10172089404884271a9a0aba024c001128e597c4418427028900ee0ce803d00f202740b0965e805300140598001001a2b2401d802f04de0d6407b94090172109c03b83f9003e043c5688523119e4bfc046808f0676154c01480cd009240dc08c895d20f901260f5836f024e2d4c5c680c102c60c6a01dc19d004200f4072402182720672006c00d0002002401780210076030c059403b85660d6432184270171008646783ef2d190036000800501660f7c5648237042601cc3b3876d013a001c04b80150ee61e6c1bc83530d62074c1129409012234346d38dcb05de5af457e831727f648140b9907c80130f7c07f4001801a0f7c000800900a22604a284009800200341ef80090286047c4a384a911ca016c037825301a2214c7d640098b7e0f7c11b801f0422251cb2f876f0f7a0024050810c801325b409a853880030014059800d0092000402889ab28a2034c027819d096e03742e083f901fa091409981228003001400683df046e2b24109876f0e8e1cc400480b701f61e240349039000240d2004cac9046e0014109876f0e6200341ef820107f200847f880bb2d624fe401d86bb01c638dc03a920500120e42010c00d07f22b2411b800504261dbc39883df004202c435d803b1fad02c600683df07f2008400282371d6206347a793f9016100164728005058100ee7c294151fdd003601d84a911ca070c038805b05b600347f28253089a03140e7806e818b11341298863019633043e3403b807604b401d8ac901b203e406283a3023f050c21c40c5846e084c062876e81f307b405d864281b300ec07c80b701f6036205bc2371592084c3b7874700063ac476681ed1ea602dc0a9812101dd03e601d8427016e03ec07780f914660fcc0718ff481f74bccb3b40b79d623d547ab81ed069d00ee148803b016e523421c8147095902de148803b016e3b347c286bb210d02de14880f9007602dc0b440f9800e025c07d8216816f0a4401d8427046e2b24109876f0e62119c9fc80b1016e1aec7fd8fd7282a053c7f780f91982133205bcff9078645e2058cac91eaa0194785403b807608dc56482130ede1ef405980b1016e1cf4660810d0292190a058c09d000e02c453c40b7959202dc21f88d92b56047c660968d0f46133205bcac9016e05261f780ba816f56ac6598f78807702cc01d809d000e085c058c353070e0e2414384ff016d00ee0a4803b0161052601d80b301b615d40aa81491f0a421c223835e829302cc01d80db0aea05540a4814d02a20d7a0aac09d000e29e41a9807d078905465648055028e1244146414d846e3ac405d818d00323d3c1a293f91e1505268de8ff91eaa038c0a780ee807711ac21382371592084c3b787bd007623642338351021b5a343d189708077109c11b8ac904261db440e87670fc2119c9fc8563021a05240a6831f0076410a0a6c14d02a2053c8df826b236d0546041813301dd05367588f5710063d420a4d223210e09ac90a41479fe20d440b541438a9e1fd436040ed813a03b209cc2bd032a3712063c2351b39020e1d48495018d020605c80630086072c0dd8083010104c656480b9084e04f40a18c1d18c623d461b824b009a05640a440df8c7a23bc3c982730c46004c34880de823709bc07b4117838e1cfa087c109148103de0ce8a4900362f1407b81a71656043c5d784f7021201da087c01b16565af4977807f0a55042603f92ee815f02cc08b8313015d04161ac80b2815f044c0518070810f02cc4ff80a30279004e00983fb01a60fdc2e28023020a021cb6485dd01b250b49a0896911720574129810d12721ff2043c10500260fec977802301a6021c05c944f027a23cc0ad80d8810f041400983f707f64bbc0ce91490be6021c0538ae90515021e9778087069a043c05781790212154c0c780ee821f043c24683a50212154c2b18bcf02ca08ba087c3a50212154c2b18531179d042697788e3040d041600983f707f64bbc0ce9149011a048c2468b8a81f71ac42cf95cc8027008c6c8813d0026057497780fb01ff027402380d527f20c3207dd2ef013a04f40238169061a5b2447940d182b2285a037c307022500ee2de80648027) (q (ReplayFast.packedGroup 6 0x2ec6c080030f96015c2cf88e104de2c940ff835f0482017a005c00f0002008c0ae816d0026001c004846b0ac6002c008876901063292008c01308d6158c23385d7017a1f2c02b8575121a167c30e81e70b5a02240bd830c801f003c00980070176036c1af83c500bd003e009877f00120acc0118ac904261d9c3b9800d000205740038427291a190c011801308d6119c45d853b00150036003800300023bec78f874b1e99002e99294c3014a0242003c0090002001c2ab815d001a002c0818bd0801b001c09683f90521002e003812d0002001c009803300120acc028820d0ede1cec39887670ee60a441ef9451084e003ca468040800f008c003842700220024000800b020602e2005c03300120acc0098ac904261dbc3de8017000e003400b8013001600cc00482b31592084c3b6879b0002008200bc013000e004400482b30002007c00b802307f205b4564807916061d24249967e802f007c00880130016002415980010046451c0b68ac925962c0c0718016803f00440098007084e002c019800905660004011816d15922c0c10980550ece1e2c00f8ff1095a1fdc1f7802a800f0044000800700462c0c0b64007801600cc00482b30002004c00380231592084c3b7876d0f7a1e6c010954d00162272010d1bd232e450c90d922305e202aa003c01300160024159802d1592001ca4691bd2286013406b400780260084000800b005a2b2401980090566084c3b3876f0f7a009439d816d07f21f2c0148005000e29e416383530fc500ae8cb922322861bf490a4029929e0fbc0719197228605fc121402599663fe2010c013001600cc00482b3000200b456482130ece1dbc3b987bd196646f48cb92050e96450a00bd0151f6e3fe47e88fe307363ff2007c0e3007e38da005c0230042109c0058013006600241598ca90ede1ef4008800102da0d6c00680110042109c000816d06b6004c007800b006600241598ca90eda1e6c00b402180120acc007948d0016004c0198ca90eda1e6c0088001004605b4010825b0056094c123802912460092015c001006600241598ca90ece52340b6876d0f361df435d80291246072c10f802480430024159948d006632a43b6879b033a018c00bc6bb0051003e00580130022003c01183df007a00040b683df006600241598ca90ede1cec0ce82c700c60e241a9802109fe0cb2007c01304fe002e007800b07f201da005c00f00160044000802d02da2c0c009802b00861fd400b402b801e002c0088001005a05b45818013005e0a1c7f8400f8016109c0088001005a05b4581801307be007c2eb87cb1fe212b424b81b10056001c007402b858e079c2a1856a803f0f7c07383df00220004016816d1606004c004819d07120d4c01d8b2105c9002e0088001005a142c009811100120acc005948d003e09bc002804307f23604015404384b600040b68b03006600241598ca90ece1dcc35d95b4803f0024159948d000200b40b68b03006632a43b38773033a0b1c1a986bb003e01041fc807c80833ec47f78fd70e963f32005c3df001600f6003807280170f7c0088001005a05b45818013001206741c48353007629e4000802d02da0f7c0ce838900120d4c005803b865e584411d85971045002e1ef8001005a05b4005835e805f004c01786bb002f004c0198009056632a43b787bd0ece1e2c38c801100021d2425692fb2cfa134400b402f80120acca4680330d76007e00482b3003d0096000917b224645dc8aa802522b900a60008ffb1f623f5c7e68ff5004b1adc0ac94b2804300844068c5a80430fbc1f98ff4803f16e40328fbe80170044581800905c6004c235803300120acc654876f0e761d9c3c5800107de0fa400b92c1101a002c8bd91231296392c8aa40179ff63ec47eb8fcd1fde1bf441f8ff280230004011815c801f123c046400d8dd654fc1bd4009816600040048023249d0026059800d014604b4009950100460022006c00104090026000809900d6067c3fa818a800b007c04e40018026001400780b300a2008c000801129fa04f2002c00d001e02cc0118009000209bc0148087000a28fc001878d037e1452006c00f00024c0405980230be6021c002804110561dbc00682c905ae0c64b63400f8002008c159800f0012001c1ef801f00420bb42f980630bc617ac00b402180a200944778ab70c79005e0008009000e0f7c00f82ed02020acc010802f0256005c14f88050539005e0048007003e0f7c0288001036e50cc2d38017035e545c02e839511e900be02881310c460b3c06f40218002002400383df003e0bb4159829b02be033c00b8053008606840cb8157025d005e0288025022a10e2007c00f001209bc159802300020a0c01d8017095e3214107876d103a00f401785eb00420a7c14e825f018d008600081b7286619643d08515128e008200bc03b0012008c0008abd00920a7c0638016809300ec0118001001e1a740db403b801e00241378283007612bc01e804f005d00f61ef83348077142c007800904de000401182ed022217cc1b3802b0c8e0322007d6bd052e0a6c004826f0002008c17681110566096c01d8125007a01241bf85e30bd62b24067820f0ece1dcc0af800f0ed2017491f81850d7613ea007c947012a338c007404996ea2d6c519813716dd00f61ef859f04fe4fec95b8abe8077) (ReplayFast.packedGroup 5 0x4c0968ac901c2019c0018113004a00fc010802b009a54fc01a87b50f7e1ee43b98733102e0884034858b001a0004310400b800a004c003809d0016019c00e8b7680170274002812d0046004c358800b0226000c01f801d004200ac26b80351466034400080388017027400381250015001601180e1000e013c0028011000e019c15380208023057400285f3010e1b3c3378011008d003e03a8ce68017021402f8302800f038400583df0096001c00181130026008c01f80250042383ca9f84d7009a1ed43b982210b1a15ba003c0070016038402580d3005a004c011801701ea024c1fe806d2d7a009c09496c9093a1ba2003c00b01c2012c06983df002617ac0118ac90032000c089803f0056008400780252a7e001c02687bf007a1ccc2ec80710362020404540198016008c00980e1009600b42578063095e338c0af806a802f00a400c801f005e1a4400b40278bc617ac0098063053a01cc018808300861be41ba82fb004e076c0298338806301ec0328ab4805b17cc005c09d005a002c0708ccf06665af4009859f00625af46c093fb00de015495b400b813a002c016c2e50005002e052809d01c2004c011800b024a0174715400b8026027401b8e2b00b200b4005403780c600da01cc8470b1e0692016c05700b5003e1ef8003007e383c015802102da04a40038001108e00f42c785f90ade003c26580390059022e001803f00661c6c0124037806e03da044c2b3015d021e07b82b30151013e15980a28097013c07b40018002012a041c735016501f60b380f680db01b407b407b8002022a013c027016501e6159811c80eb0acc1884073819e03da037cabf01ed01ae00082be80cf0acc51f4065800222e2031d5dd0165017e15995b880bb0004acf405b800226fa02ac2970165014e11a80f680a3096c11d4049800242f2021c2dd0165010600090da807f000486c403d8002438a01dc0011dbd00ce0008f9a805f0004881402d8002437a015c00121c900a600090b2804b000485440218002439a00fc0011de500660009118802f000488f40118c8e03da007c00121b9003604f8070801700040ef815c80130004ab04007806a1124074858f043500060118007000205b4581815c800f004c3bf80090566001c028820d0ede1ef43b38773025a514414883f9084e0f7caa6800c800f004c3bf800700060024159800100462b2410987670ee6002c0078f1f1d623d5c00680190cba0fe47a986b71929003e00583df0026001c00482b301765232005c00b0002003c6c08013000e000c05d8a9f00224bbc62f8309183e0aac24a80be80230004011815d0016004c004800f000e))) (q (ReplayFast.packedGroup 3 0x4c242498044800700049778001000601fc08d80050002052c03b8009000201dc00d80130b3e0144003400994ea01840834007844e0fbc02440058002000c03f811b260204140a5801b000a02b40da828b0182045c3494005800201dc08d859f00a200ec1138495020d000e000811b26020414568814b00260014291800328a202e40048b828007000400d862700050016000801b0a565af419a4003811a18d45d18b59172a2e6c2b68b9e800303840038013004600140968ac900160f7c2f98001001e000c0898025007e0084026953f006a1ed43df87730e6652940348041001a1c6c01982ad00fa23d2000c3df0046) (q (ReplayFast.packedGroup 1 0x224053400780020014084800125de000400280150a16025c00180f10516022412c400580024bbc09180010006013c38a801b011a27f41538079063e) (ReplayFast.packedGroup 0 0x20014084800125de00040028097000e000c285801501de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35321 : (runProg 6 (evenMask 217) (s35321,get4 s35321 0) p35321).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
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
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h40 h62 h76 h84 h86 h88 h104 h106 h112 h116 h126
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u88 (R u84 Z1003 84) 88) 116)
  have u82 := (R u116 (R u88 (R u84 Z1009 84) 88) 116)
  have u92 := (R u116 (R u88 (R u84 Z1014 84) 88) 116)
  have u68 := (R u116 (R u88 (R u84 Z1015 84) 88) 116)
  have u24 := (R u88 Z1182 88)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s35321 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3743,Z7014,(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4886 u106 106),Z7736,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1873,(R (R Z5580 u62 62) u126 126),Z1873,Z1873⟩,⟨(R u49 Z2719 49),Z6306,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4078 u76 76),Z7131,(R u65 Z226 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5010 u76 76),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R Z2029 u111 111),(R (R Z5751 u62 62) u126 126),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2989,Z6654,Z2989,Z2989⟩⟩,⟨⟨(R u65 Z440 65),Z4460,(R Z7253 u82 82),(R u65 Z440 65)⟩,⟨(R (R Z1392 u83 83) u92 92),(R (R Z5156 u62 62) u126 126),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨(R Z2236 u111 111),(R (R (R Z5846 u62 62) u106 106) u126 126),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u127 Z3259 127),(R (R Z6775 u68 68) u83 83),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z682,(R (R Z4726 u62 62) u126 126),Z7460,Z682⟩,⟨Z1629,(R Z5388 u86 86),Z1629,Z1629⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),Z6082,(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,⟨Z3528,(R Z6889 u92 92),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3828,(R Z7043 u82 82),(R u65 Z28 65)⟩,⟨(R Z940 u20 20),(R Z4913 u76 76),Z7765,(R Z940 u20 20)⟩,⟨Z1920,Z5611,Z1920,Z1920⟩,⟨(R Z2778 u62 62),Z6442,(R Z2778 u62 62),(R Z2778 u62 62)⟩⟩,⟨⟨Z272,Z4144,Z7166,Z272⟩,⟨Z1271,(R (R Z5029 u76 76) u106 106),Z1271,Z1271⟩,⟨Z2084,(R Z5771 u106 106),Z2084,Z2084⟩,⟨(R u127 Z3050 127),Z6711,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z482,Z4544,(R Z7296 u83 83),Z482⟩,⟨Z1464,(R (R Z5192 u62 62) u126 126),Z1464,Z1464⟩,⟨(R Z2264 u48 48),(R Z5887 u82 82),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3324,(R Z6809 u68 68),Z3324,Z3324⟩⟩,⟨⟨Z708,Z4757,Z7626,Z708⟩,⟨Z1723,(R (R (R Z5416 u62 62) u86 86) u126 126),Z1723,Z1723⟩,⟨(R u113 Z2531 113),Z6138,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3595,(R Z6908 u82 82),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3875,Z7071,(R u1 Z45 1)⟩,⟨Z1075,(R (R (R (R Z4951 u62 62) u76 76) u86 86) u126 126),Z7845,Z1075⟩,⟨(R u40 Z1937 40),(R (R Z5662 u62 62) u126 126),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u127 Z2847 127),Z6514,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4274 u86 86),(R Z7194 u82 82),(R u15 Z308 15)⟩,⟨Z1295,(R Z5054 u76 76),Z1295,Z1295⟩,⟨Z2139,(R Z5799 u106 106),Z2139,Z2139⟩,⟨(R Z3097 u52 52),(R (R Z6731 u68 68) u82 82),(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4588 u62 62) u126 126),(R Z7357 u83 83),(R u79 Z550 79)⟩,⟨Z1503,(R Z5341 u86 86),Z1503,Z1503⟩,⟨Z2329,(R (R Z5982 u68 68) u92 92),Z2329,Z2329⟩,⟨Z3397,(R Z6831 u68 68),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z726 15),Z4816,(R Z7654 u92 92),(R u15 Z726 15)⟩,⟨Z1786,(R (R (R Z5493 u62 62) u106 106) u126 126),Z1786,Z1786⟩,⟨(R u116 (R u113 Z2568 113) 116),(R Z6190 u82 82),(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3642,Z6937,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z159,Z4012,(R Z7110 u92 92),Z159⟩,⟨(R Z1153 u24 24),(R Z4981 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1970,(R Z5725 u106 106),Z1970,Z1970⟩,⟨(R u49 Z2929 49),Z6562,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u40 Z360 40),(R (R Z4366 u62 62) u126 126),(R (R Z7233 u82 82) u92 92),(R u40 Z360 40)⟩,⟨Z1324,Z5116,Z1324,Z1324⟩,⟨Z2155,(R (R (R Z5822 u62 62) u106 106) u126 126),Z2155,Z2155⟩,⟨(R Z3175 u126 126),(R (R Z6751 u68 68) u82 82),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨Z618,(R Z4652 u106 106),(R Z7426 u92 92),Z618⟩,⟨(R (R Z1550 u86 86) u126 126),(R (R Z5366 u86 86) u106 106),(R (R Z1550 u86 86) u126 126),(R (R Z1550 u86 86) u126 126)⟩,⟨(R (R Z2374 u48 48) u62 62),(R Z6027 u68 68),(R (R Z2374 u48 48) u62 62),(R (R Z2374 u48 48) u62 62)⟩,⟨Z3464,(R Z6855 u68 68),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z751 79),Z4860,(R Z7687 u92 92),(R u79 Z751 79)⟩,⟨(R u40 Z1819 40),Z5539,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u116 (R u84 Z2682 84) 116),(R Z6242 u83 83),(R u116 (R u84 Z2682 84) 116),(R u116 (R u84 Z2682 84) 116)⟩,⟨Z3697,(R Z6978 u92 92),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3749,Z7025,(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4892,Z7742,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1896,(R Z5591 u106 106),Z1896,Z1896⟩,⟨(R u113 Z2733 113),Z6326,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4096 u76 76) u106 106),Z7136,(R u65 Z237 65)⟩,⟨Z1242,(R (R Z5014 u76 76) u106 106),Z1242,Z1242⟩,⟨(R u40 Z2036 40),Z5755,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R (R Z3012 u106 106) u126 126),Z6667,(R (R Z3012 u106 106) u126 126),(R (R Z3012 u106 106) u126 126)⟩⟩,⟨⟨(R u65 Z449 65),Z4476,(R Z7263 u82 82),(R u65 Z449 65)⟩,⟨Z1400,Z5166,Z1400,Z1400⟩,⟨(R Z2241 u111 111),Z5854,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u63 Z3269 63),(R Z6782 u68 68),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z691,(R Z4733 u76 76),Z7488,Z691⟩,⟨(R u88 Z1647 88),(R Z5395 u86 86),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2512 49),Z6095,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3542,Z6893,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3842,(R Z7048 u82 82),(R u65 Z32 65)⟩,⟨Z1038,(R (R (R Z4920 u62 62) u76 76) u126 126),Z7789,Z1038⟩,⟨(R u40 Z1925 40),Z5623,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R (R Z2803 u86 86) u126 126),(R Z6455 u92 92),(R (R Z2803 u86 86) u126 126),(R (R Z2803 u86 86) u126 126)⟩⟩,⟨⟨Z282,Z4172,(R (R (R Z7176 u82 82) u83 83) u92 92),Z282⟩,⟨Z1282,(R Z5034 u76 76),Z1282,Z1282⟩,⟨Z2108,Z5777,Z2108,Z2108⟩,⟨(R u127 Z3061 127),(R Z6716 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z491,Z4554,(R Z7331 u83 83),Z491⟩,⟨Z1479,(R (R Z5320 u86 86) u106 106),Z1479,Z1479⟩,⟨(R u112 Z2285 112),Z5931,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3328,(R Z6817 u68 68),Z3328,Z3328⟩⟩,⟨⟨Z712,(R (R Z4767 u62 62) u126 126),(R Z7635 u92 92),Z712⟩,⟨Z1734,Z5432,Z1734,Z1734⟩,⟨(R u113 Z2535 113),Z6150,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3615,(R Z6916 u82 82),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3883,Z7080,(R (R Z87 u68 68) u82 82)⟩,⟨Z1084,(R (R (R Z4965 u62 62) u76 76) u126 126),Z1084,Z1084⟩,⟨Z1941,(R (R (R Z5692 u62 62) u106 106) u126 126),Z1941,Z1941⟩,⟨Z2855,Z6530,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z331 79),(R Z4296 u86 86),(R Z7201 u82 82),(R u79 Z331 79)⟩,⟨Z1299,(R Z5075 u86 86),Z1299,Z1299⟩,⟨Z2143,Z5804,Z2143,Z2143⟩,⟨(R u116 Z3108 116),(R (R Z6736 u68 68) u92 92),(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R u79 Z557 79),Z4598,(R Z7387 u83 83),(R u79 Z557 79)⟩,⟨Z1511,(R Z5346 u86 86),Z1511,Z1511⟩,⟨(R Z2342 u111 111),(R Z5995 u68 68),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3420,(R Z6837 u68 68),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z732 15),Z4827,(R Z7662 u92 92),(R u15 Z732 15)⟩,⟨Z1796,Z5510,Z1796,Z1796⟩,⟨(R u113 Z2573 113),(R Z6202 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3649,Z6945,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4024 u106 106),(R Z7116 u92 92),(R Z165 u20 20)⟩,⟨(R u88 Z1165 88),(R Z4985 u76 76),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z1974 u104 104),Z5730,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u113 Z2946 113),Z6570,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z374 u24 24),Z4410,(R Z7238 u82 82),(R Z374 u24 24)⟩,⟨(R (R Z1338 u82 82) u92 92),Z5128,(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨Z2211,(R (R Z5827 u62 62) u126 126),Z2211,Z2211⟩,⟨(R u63 Z3238 63),(R (R Z6755 u68 68) u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4668 u106 106),(R Z7432 u92 92),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5373 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u112 Z2389 112),(R Z6035 u82 82),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3489,(R Z6862 u68 68),Z3489,Z3489⟩⟩,⟨⟨Z758,Z4868,Z7693,Z758⟩,⟨(R u40 Z1825 40),(R Z5544 u106 106),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u116 (R u84 Z2688 84) 116),(R Z6255 u83 83),(R u116 (R u84 Z2688 84) 116),(R u116 (R u84 Z2688 84) 116)⟩,⟨Z3704,Z6987,Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3773,Z7032,(R u65 Z20 65)⟩,⟨(R Z887 u20 20),Z4901,Z7754,(R Z887 u20 20)⟩,⟨Z1901,Z5599,Z1901,Z1901⟩,⟨(R u113 Z2744 113),Z6347,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z249,(R Z4112 u76 76),Z7150,Z249⟩,⟨Z1257,(R Z5019 u76 76),Z1257,Z1257⟩,⟨(R u40 Z2043 40),(R (R Z5760 u62 62) u126 126),(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R (R Z3016 u106 106) u126 126),Z6675,(R (R Z3016 u106 106) u126 126),(R (R Z3016 u106 106) u126 126)⟩⟩,⟨⟨Z459,Z4506,(R Z7278 u82 82),Z459⟩,⟨Z1407,(R (R Z5171 u62 62) u126 126),Z1407,Z1407⟩,⟨Z2246,(R (R Z5862 u62 62) u126 126),Z2246,Z2246⟩,⟨(R u127 Z3297 127),(R Z6787 u68 68),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z695,(R Z4740 u76 76),(R Z7576 u92 92),Z695⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5400 u86 86) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2522 49),(R Z6106 u83 83),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3559,Z6899,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3849,(R (R Z7056 u83 83) u92 92),(R u1 Z37 1)⟩,⟨Z1049,(R (R Z4941 u76 76) u86 86),Z7811,Z1049⟩,⟨Z1929,(R (R Z5642 u62 62) u126 126),Z1929,Z1929⟩,⟨(R u63 Z2811 63),(R Z6478 u92 92),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z291,(R Z4258 u86 86),(R (R Z7180 u82 82) u83 83),Z291⟩,⟨Z1287,(R (R Z5039 u76 76) u106 106),Z1287,Z1287⟩,⟨Z2125,(R (R Z5788 u62 62) u126 126),Z2125,Z2125⟩,⟨Z3071,(R Z6721 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4562 u106 106),(R (R Z7339 u83 83) u92 92),(R (R Z508 u76 76) u106 106)⟩,⟨Z1494,(R Z5329 u86 86),Z1494,Z1494⟩,⟨Z2312,(R Z5955 u68 68),Z2312,Z2312⟩,⟨Z3357,(R (R Z6821 u68 68) u92 92),Z3357,Z3357⟩⟩,⟨⟨Z716,(R Z4789 u86 86),(R Z7642 u92 92),Z716⟩,⟨Z1751,(R Z5457 u106 106),Z1751,Z1751⟩,⟨(R u113 Z2540 113),Z6162,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3619,(R Z6922 u83 83),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3979,Z7097,(R u1 Z101 1)⟩,⟨Z1094,(R Z4970 u76 76),Z1094,Z1094⟩,⟨Z1956,Z5715,Z1956,Z1956⟩,⟨(R u116 (R u88 Z2892 88) 116),Z6538,(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4308 u86 86),(R Z7218 u82 82),(R u79 Z341 79)⟩,⟨Z1303,(R (R (R Z5087 u62 62) u86 86) u126 126),Z1303,Z1303⟩,⟨Z2147,(R (R Z5810 u62 62) u126 126),Z2147,Z2147⟩,⟨(R Z3120 u92 92),(R Z6740 u68 68),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z580,Z4614,(R Z7411 u92 92),Z580⟩,⟨(R Z1525 u62 62),(R Z5353 u86 86),(R Z1525 u62 62),(R Z1525 u62 62)⟩,⟨(R Z2347 u111 111),(R Z6007 u68 68),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3437,(R Z6842 u68 68),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4848 u62 62) u126 126),(R Z7673 u92 92),(R u15 Z741 15)⟩,⟨Z1800,Z5519,Z1800,Z1800⟩,⟨(R u49 Z2610 49),(R Z6214 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3665,Z6969,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4040,Z7120,(R u1 Z195 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z4991 u76 76),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2015,(R Z5736 u106 106),Z2015,Z2015⟩,⟨(R u113 Z2955 113),Z6595,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z406,Z4422,(R Z7243 u82 82),Z406⟩,⟨Z1343,Z5139,Z1343,Z1343⟩,⟨Z2218,(R (R Z5836 u62 62) u126 126),Z2218,Z2218⟩,⟨(R u127 Z3248 127),(R (R Z6760 u68 68) u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4684,Z7442,(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5377 u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6058,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3496,(R Z6874 u68 68),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4875 u62 62) u126 126),Z7718,(R u15 Z763 15)⟩,⟨Z1833,(R Z5559 u106 106),Z1833,Z1833⟩,⟨(R u116 (R u84 Z2692 84) 116),(R Z6274 u83 83),(R u116 (R u84 Z2692 84) 116),(R u116 (R u84 Z2692 84) 116)⟩,⟨Z3722,Z6993,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3816,(R Z7038 u82 82),(R u65 Z24 65)⟩,⟨Z935,(R Z4907 u76 76),Z7759,Z935⟩,⟨Z1913,Z5605,Z1913,Z1913⟩,⟨Z2766,Z6411,Z2766,Z2766⟩⟩,⟨⟨Z267,(R (R (R Z4120 u62 62) u76 76) u126 126),Z7161,Z267⟩,⟨Z1264,(R Z5023 u76 76),Z1264,Z1264⟩,⟨(R (R u40 Z2052 40) u48 48),Z5766,(R (R u40 Z2052 40) u48 48),(R (R u40 Z2052 40) u48 48)⟩,⟨(R u63 Z3025 63),Z6687,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z472,Z4520,(R Z7285 u82 82),Z472⟩,⟨(R Z1416 u20 20),(R (R Z5182 u62 62) u126 126),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨Z2256,(R (R Z5872 u62 62) u126 126),Z2256,Z2256⟩,⟨Z3318,(R Z6792 u68 68),Z3318,Z3318⟩⟩,⟨⟨Z704,(R (R Z4744 u76 76) u106 106),Z7596,Z704⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5406 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2527 113),(R Z6122 u92 92),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3579,(R Z6904 u82 82),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3863,(R Z7063 u83 83),(R u1 Z41 1)⟩,⟨(R Z1070 u86 86),(R (R (R Z4945 u76 76) u86 86) u106 106),Z7835,(R Z1070 u86 86)⟩,⟨Z1933,(R (R Z5652 u62 62) u126 126),Z1933,Z1933⟩,⟨(R u127 Z2834 127),Z6494,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z297 u86 86),(R Z4263 u86 86),(R (R Z7190 u82 82) u92 92),(R Z297 u86 86)⟩,⟨Z1291,(R Z5045 u76 76),Z1291,Z1291⟩,⟨(R Z2134 u106 106),Z5794,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3093 u52 52),(R Z6726 u68 68),(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨Z512,Z4572,(R Z7351 u83 83),Z512⟩,⟨Z1499,(R Z5334 u86 86),Z1499,Z1499⟩,⟨Z2319,(R (R Z5963 u68 68) u82 82),Z2319,Z2319⟩,⟨Z3375,(R (R Z6827 u68 68) u92 92),Z3375,Z3375⟩⟩,⟨⟨Z720,(R Z4797 u86 86),(R Z7647 u92 92),Z720⟩,⟨(R Z1762 u106 106),(R (R Z5472 u62 62) u126 126),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2548 49),(R (R Z6170 u82 82) u83 83),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3635,Z6933,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4000,Z7106,(R u65 Z129 65)⟩,⟨(R Z1100 u24 24),(R Z4977 u76 76),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z1960,Z5720,Z1960,Z1960⟩,⟨Z2912,Z6550,Z2912,Z2912⟩⟩,⟨⟨Z349,Z4324,(R (R Z7228 u82 82) u92 92),Z349⟩,⟨Z1307,Z5105,Z1307,Z1307⟩,⟨Z2151,(R Z5817 u106 106),Z2151,Z2151⟩,⟨(R u127 Z3163 127),(R Z6746 u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z585,Z4640,Z7422,Z585⟩,⟨Z1538,(R (R (R Z5362 u62 62) u86 86) u126 126),Z1538,Z1538⟩,⟨Z2366,(R Z6015 u68 68),Z2366,Z2366⟩,⟨Z3456,(R Z6850 u68 68),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z745 79),Z4856,(R Z7680 u92 92),(R u79 Z745 79)⟩,⟨Z1814,Z5532,Z1814,Z1814⟩,⟨(R u113 Z2632 113),(R Z6227 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3690,(R Z6973 u92 92),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z4058 u76 76) u86 86),Z7126,(R u1 Z207 1)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5003 u76 76),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R (R Z2024 u104 104) u111 111),(R (R Z5742 u62 62) u126 126),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨Z2965,Z6615,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z420 1),(R Z4444 u106 106),(R Z7248 u82 82),(R u1 Z420 1)⟩,⟨Z1383,Z5149,Z1383,Z1383⟩,⟨Z2225,(R Z5841 u106 106),Z2225,Z2225⟩,⟨(R u127 Z3253 127),(R (R (R Z6767 u68 68) u83 83) u92 92),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4702,Z7451,(R u79 Z660 79)⟩,⟨Z1606,(R Z5382 u86 86),Z1606,Z1606⟩,⟨(R u112 (R (R Z2501 u104 104) u111 111) 112),Z6067,(R u112 (R (R Z2501 u104 104) u111 111) 112),(R u112 (R (R Z2501 u104 104) u111 111) 112)⟩,⟨Z3505,(R Z6883 u68 68),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z787 79),Z4881,Z7726,(R u79 Z787 79)⟩,⟨(R u116 Z1852 116),(R Z5569 u106 106),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u49 Z2706 49),(R Z6290 u83 83),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3729,Z6999,Z3729,Z3729⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3745,Z7015,(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4887 u106 106),Z7737,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1892,(R (R Z5585 u62 62) u126 126),Z1892,Z1892⟩,⟨(R u113 Z2727 113),Z6310,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4084 u76 76),Z7132,(R u65 Z227 65)⟩,⟨Z1235,(R (R (R Z5011 u62 62) u76 76) u126 126),Z1235,Z1235⟩,⟨(R u40 Z2031 40),(R (R Z5752 u62 62) u126 126),(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨(R Z2990 u62 62),Z6655,(R Z2990 u62 62),(R Z2990 u62 62)⟩⟩,⟨⟨(R u65 Z441 65),Z4462,(R Z7255 u82 82),(R u65 Z441 65)⟩,⟨Z1395,Z5157,Z1395,Z1395⟩,⟨(R Z2237 u111 111),(R Z5850 u106 106),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u127 Z3261 127),(R (R Z6778 u68 68) u83 83),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z688,(R (R Z4728 u62 62) u126 126),Z7477,Z688⟩,⟨(R Z1630 u24 24),(R (R (R Z5389 u62 62) u86 86) u126 126),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2509 49),Z6083,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3536,Z6890,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3829,(R Z7044 u82 82),(R u65 Z29 65)⟩,⟨(R Z941 u20 20),(R (R Z4914 u76 76) u106 106),Z7768,(R Z941 u20 20)⟩,⟨Z1922,Z5615,Z1922,Z1922⟩,⟨(R Z2800 u126 126),Z6446,(R Z2800 u126 126),(R Z2800 u126 126)⟩⟩,⟨⟨Z273,Z4152,Z7169,Z273⟩,⟨Z1273,(R Z5030 u76 76),Z1273,Z1273⟩,⟨Z2104,(R Z5772 u106 106),Z2104,Z2104⟩,⟨(R u127 Z3051 127),(R Z6713 u68 68),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z483,Z4546,(R Z7297 u83 83),Z483⟩,⟨Z1465,(R Z5313 u86 86),Z1465,Z1465⟩,⟨(R u112 Z2273 112),Z5903,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3325,(R Z6810 u68 68),Z3325,Z3325⟩⟩,⟨⟨Z709,Z4760,Z7629,Z709⟩,⟨Z1726,(R (R (R Z5417 u62 62) u86 86) u126 126),Z1726,Z1726⟩,⟨(R u113 Z2532 113),Z6139,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3602,(R Z6911 u82 82),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3880,Z7072,(R u65 Z66 65)⟩,⟨Z1081,(R Z4953 u76 76),Z7848,Z1081⟩,⟨(R u40 Z1938 40),(R (R Z5671 u62 62) u126 126),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R u127 Z2849 127),Z6518,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4276 u86 86),(R Z7196 u82 82),(R u15 Z309 15)⟩,⟨Z1296,(R (R (R Z5055 u62 62) u76 76) u126 126),Z1296,Z1296⟩,⟨Z2140,(R Z5800 u106 106),Z2140,Z2140⟩,⟨(R u116 Z3099 116),(R (R Z6732 u68 68) u83 83),(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R u79 Z551 79),Z4590,(R Z7360 u83 83),(R u79 Z551 79)⟩,⟨Z1505,(R Z5342 u86 86),Z1505,Z1505⟩,⟨Z2330,(R Z5986 u68 68),Z2330,Z2330⟩,⟨Z3412,(R Z6833 u68 68),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z728 15),Z4818,(R Z7655 u92 92),(R u15 Z728 15)⟩,⟨Z1787,(R (R Z5507 u62 62) u126 126),Z1787,Z1787⟩,⟨(R u116 (R u113 Z2569 113) 116),(R Z6194 u82 82),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3644,Z6940,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4014,(R Z7112 u92 92),(R Z162 u20 20)⟩,⟨(R Z1154 u24 24),(R Z4982 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z1971 u104 104),Z5726,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u49 Z2932 49),Z6563,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u40 Z366 40),(R (R Z4368 u62 62) u126 126),(R (R Z7234 u82 82) u92 92),(R u40 Z366 40)⟩,⟨Z1333,(R Z5120 u106 106),Z1333,Z1333⟩,⟨Z2156,Z5823,Z2156,Z2156⟩,⟨(R u63 Z3232 63),(R (R (R Z6752 u68 68) u82 82) u92 92),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4654 u106 106),(R Z7428 u92 92),(R u15 Z621 15)⟩,⟨(R (R Z1551 u86 86) u126 126),(R Z5370 u86 86),(R (R Z1551 u86 86) u126 126),(R (R Z1551 u86 86) u126 126)⟩,⟨(R u112 Z2376 112),Z6030,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3465,(R Z6857 u68 68),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z752 79),(R Z4861 u106 106),Z7688,(R u79 Z752 79)⟩,⟨Z1820,Z5540,Z1820,Z1820⟩,⟨(R u116 (R u84 Z2683 84) 116),(R (R Z6246 u83 83) u92 92),(R u116 (R u84 Z2683 84) 116),(R u116 (R u84 Z2683 84) 116)⟩,⟨Z3699,(R Z6980 u92 92),Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3756,Z7026,(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4893 u62 62) u126 126),Z7744,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1897,Z5596,Z1897,Z1897⟩,⟨(R u113 Z2738 113),Z6330,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4098 u76 76),Z7139,(R u65 Z238 65)⟩,⟨Z1247,(R Z5015 u76 76),Z1247,Z1247⟩,⟨(R u40 Z2037 40),Z5756,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R Z3013 u126 126),Z6670,(R Z3013 u126 126),(R Z3013 u126 126)⟩⟩,⟨⟨(R u65 Z450 65),Z4480,(R Z7264 u82 82),(R u65 Z450 65)⟩,⟨Z1401,Z5167,Z1401,Z1401⟩,⟨Z2242,Z5855,Z2242,Z2242⟩,⟨(R u63 Z3271 63),(R Z6783 u68 68),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z692,(R (R Z4735 u76 76) u86 86),(R Z7567 u92 92),Z692⟩,⟨(R Z1655 u92 92),(R (R (R Z5396 u62 62) u86 86) u126 126),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u49 Z2514 49),Z6098,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3553,Z6895,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3845,(R Z7049 u82 82),(R u65 Z34 65)⟩,⟨Z1045,(R (R Z4938 u76 76) u86 86),Z7796,Z1045⟩,⟨(R u40 Z1926 40),(R (R Z5624 u62 62) u126 126),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R (R Z2804 u86 86) u126 126),(R Z6462 u92 92),(R (R Z2804 u86 86) u126 126),(R (R Z2804 u86 86) u126 126)⟩⟩,⟨⟨Z284,(R (R Z4186 u62 62) u126 126),(R (R Z7177 u82 82) u83 83),Z284⟩,⟨Z1283,(R (R (R Z5035 u62 62) u76 76) u126 126),Z1283,Z1283⟩,⟨Z2109,(R (R Z5778 u62 62) u126 126),Z2109,Z2109⟩,⟨(R u127 Z3062 127),(R Z6718 u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z502,Z4556,(R (R Z7332 u83 83) u92 92),Z502⟩,⟨Z1480,(R (R (R Z5326 u62 62) u86 86) u126 126),Z1480,Z1480⟩,⟨(R (R Z2292 u76 76) u106 106),Z5947,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3351,(R (R Z6818 u68 68) u92 92),Z3351,Z3351⟩⟩,⟨⟨Z713,(R Z4785 u86 86),(R Z7637 u92 92),Z713⟩,⟨Z1735,(R Z5436 u106 106),Z1735,Z1735⟩,⟨(R u113 Z2536 113),Z6151,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3616,(R Z6917 u83 83),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z88,Z3885,Z7081,Z88⟩,⟨Z1085,(R Z4966 u76 76),Z1085,Z1085⟩,⟨Z1942,(R (R Z5706 u62 62) u126 126),Z1942,Z1942⟩,⟨Z2859,Z6531,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z334 79),(R Z4302 u86 86),(R (R Z7215 u82 82) u92 92),(R u79 Z334 79)⟩,⟨Z1300,(R Z5078 u86 86),Z1300,Z1300⟩,⟨Z2144,Z5805,Z2144,Z2144⟩,⟨Z3109,(R Z6737 u68 68),Z3109,Z3109⟩⟩,⟨⟨(R Z562 u76 76),Z4600,(R Z7390 u83 83),(R Z562 u76 76)⟩,⟨Z1512,(R Z5350 u86 86),Z1512,Z1512⟩,⟨(R Z2343 u111 111),(R Z5998 u68 68),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3432,(R Z6838 u68 68),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z734 15),Z4829,(R Z7663 u92 92),(R u15 Z734 15)⟩,⟨Z1797,Z5511,Z1797,Z1797⟩,⟨(R u113 Z2575 113),(R Z6203 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3651,(R Z6959 u92 92),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4028,(R Z7117 u92 92),(R Z166 u20 20)⟩,⟨Z1171,(R Z4988 u76 76),Z1171,Z1171⟩,⟨(R Z1976 u104 104),(R (R Z5731 u62 62) u126 126),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u113 Z2947 113),Z6579,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4418 u62 62) u126 126),(R Z7239 u82 82),(R u88 Z382 88)⟩,⟨(R Z1339 u82 82),Z5136,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2212,Z5830,Z2212,Z2212⟩,⟨(R u63 Z3242 63),(R (R Z6756 u68 68) u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4670 u62 62) u106 106) u126 126),(R Z7433 u92 92),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5374 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2399 u106 106) u126 126),(R Z6038 u83 83),(R (R Z2399 u106 106) u126 126),(R (R Z2399 u106 106) u126 126)⟩,⟨Z3491,(R Z6869 u68 68),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z759 15),(R Z4869 u106 106),Z7695,(R u15 Z759 15)⟩,⟨Z1827,Z5548,Z1827,Z1827⟩,⟨(R u116 (R u84 Z2689 84) 116),(R Z6258 u83 83),(R u116 (R u84 Z2689 84) 116),(R u116 (R u84 Z2689 84) 116)⟩,⟨Z3706,Z6990,Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3774,Z7033,(R u65 Z21 65)⟩,⟨(R Z888 u20 20),(R (R Z4902 u62 62) u126 126),Z7755,(R Z888 u20 20)⟩,⟨Z1905,Z5600,Z1905,Z1905⟩,⟨(R u113 Z2745 113),(R Z6402 u92 92),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z261,(R Z4114 u76 76),Z7151,Z261⟩,⟨Z1259,(R (R (R Z5020 u62 62) u76 76) u126 126),Z1259,Z1259⟩,⟨(R u40 Z2046 40),(R Z5761 u106 106),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R (R Z3017 u106 106) u126 126),Z6682,(R (R Z3017 u106 106) u126 126),(R (R Z3017 u106 106) u126 126)⟩⟩,⟨⟨Z462,(R (R Z4510 u62 62) u126 126),(R Z7279 u82 82),Z462⟩,⟨Z1410,(R Z5175 u106 106),Z1410,Z1410⟩,⟨Z2250,Z5866,Z2250,Z2250⟩,⟨(R u127 (R u112 Z3298 112) 127),(R Z6788 u68 68),(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨Z696,(R Z4741 u76 76),(R Z7577 u92 92),Z696⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5401 u86 86) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2524 49),Z6110,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3561,Z6900,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3854,(R Z7057 u83 83),(R u1 Z38 1)⟩,⟨Z1063,(R (R Z4942 u76 76) u86 86),Z7814,Z1063⟩,⟨Z1930,Z5645,Z1930,Z1930⟩,⟨(R u63 Z2814 63),(R Z6486 u92 92),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4259 u86 86),(R (R Z7186 u82 82) u83 83),(R Z294 u86 86)⟩,⟨Z1288,(R (R Z5040 u76 76) u106 106),Z1288,Z1288⟩,⟨(R Z2130 u106 106),(R Z5789 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3075,(R Z6722 u68 68),Z3075,Z3075⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4564 u106 106),(R (R Z7341 u83 83) u92 92),(R (R Z509 u76 76) u106 106)⟩,⟨Z1495,(R Z5330 u86 86),Z1495,Z1495⟩,⟨Z2313,(R Z5958 u68 68),Z2313,Z2313⟩,⟨Z3359,(R (R Z6823 u68 68) u92 92),Z3359,Z3359⟩⟩,⟨⟨Z717,(R Z4790 u86 86),(R Z7643 u92 92),Z717⟩,⟨(R Z1759 u106 106),Z5462,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2541,Z6163,Z2541,Z2541⟩,⟨Z3620,(R Z6923 u83 83),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3986 u86 86),Z7098,(R u1 Z103 1)⟩,⟨Z1095,(R Z4971 u76 76),Z1095,Z1095⟩,⟨Z1957,(R (R Z5716 u62 62) u126 126),Z1957,Z1957⟩,⟨(R u116 Z2896 116),Z6539,(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨(R u79 Z343 79),(R (R (R Z4310 u62 62) u86 86) u126 126),(R Z7225 u82 82),(R u79 Z343 79)⟩,⟨Z1304,Z5102,Z1304,Z1304⟩,⟨Z2148,Z5814,Z2148,Z2148⟩,⟨Z3124,(R Z6742 u68 68),Z3124,Z3124⟩⟩,⟨⟨Z581,(R (R Z4620 u62 62) u126 126),Z7412,Z581⟩,⟨Z1527,(R (R Z5356 u86 86) u106 106),Z1527,Z1527⟩,⟨Z2348,(R Z6010 u68 68),Z2348,Z2348⟩,⟨Z3439,(R Z6843 u68 68),Z3439,Z3439⟩⟩,⟨⟨(R u79 Z742 79),Z4851,(R Z7674 u92 92),(R u79 Z742 79)⟩,⟨Z1808,(R (R Z5520 u62 62) u126 126),Z1808,Z1808⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z6218 u82 82),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3666,Z6970,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z4046 u62 62) u126 126),Z7122,(R u1 Z199 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5000 u76 76),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2016,(R (R (R Z5737 u62 62) u106 106) u126 126),Z2016,Z2016⟩,⟨(R u113 Z2956 113),Z6599,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z411 1),Z4426,(R Z7244 u82 82),(R u1 Z411 1)⟩,⟨Z1355,Z5146,Z1355,Z1355⟩,⟨Z2219,(R (R Z5837 u62 62) u126 126),Z2219,Z2219⟩,⟨(R u127 Z3249 127),(R (R Z6762 u68 68) u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4688,Z7444,(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5379 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u112 Z2492 112),Z6062,(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3498,(R Z6876 u68 68),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z764 15),(R Z4876 u106 106),Z7721,(R u15 Z764 15)⟩,⟨(R u40 Z1836 40),Z5560,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u116 (R u84 Z2693 84) 116),(R Z6278 u83 83),(R u116 (R u84 Z2693 84) 116),(R u116 (R u84 Z2693 84) 116)⟩,⟨Z3724,Z6995,Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3817,(R Z7040 u82 82),(R u65 Z25 65)⟩,⟨Z936,(R Z4908 u76 76),Z7761,Z936⟩,⟨Z1917,Z5606,Z1917,Z1917⟩,⟨Z2769,Z6418,Z2769,Z2769⟩⟩,⟨⟨Z269,Z4132,Z7162,Z269⟩,⟨Z1265,(R Z5026 u76 76),Z1265,Z1265⟩,⟨(R u40 Z2053 40),(R (R Z5767 u62 62) u126 126),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u63 Z3037 63),Z6695,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z475,Z4522,(R Z7286 u82 82),Z475⟩,⟨(R Z1418 u20 20),Z5185,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨Z2257,(R Z5875 u68 68),Z2257,Z2257⟩,⟨Z3319,(R (R Z6806 u68 68) u92 92),Z3319,Z3319⟩⟩,⟨⟨Z705,(R Z4748 u76 76),Z7604,Z705⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5407 u62 62) u86 86) u126 126),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2528 113),Z6126,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3585,(R (R Z6905 u82 82) u92 92),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3864,(R Z7067 u83 83),(R u1 Z42 1)⟩,⟨(R Z1071 u86 86),(R (R Z4946 u76 76) u86 86),Z7836,(R Z1071 u86 86)⟩,⟨Z1934,Z5653,Z1934,Z1934⟩,⟨(R u127 Z2837 127),Z6495,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z298 u86 86),(R Z4266 u86 86),(R Z7191 u82 82),(R Z298 u86 86)⟩,⟨Z1292,(R (R (R Z5046 u62 62) u76 76) u126 126),Z1292,Z1292⟩,⟨Z2135,(R (R Z5795 u62 62) u126 126),Z2135,Z2135⟩,⟨Z3094,(R Z6727 u68 68),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z518 15),Z4578,(R Z7352 u83 83),(R u15 Z518 15)⟩,⟨Z1500,(R Z5335 u86 86),Z1500,Z1500⟩,⟨Z2326,(R (R Z5966 u68 68) u83 83),Z2326,Z2326⟩,⟨Z3378,(R (R Z6828 u68 68) u92 92),Z3378,Z3378⟩⟩,⟨⟨Z721,(R (R (R Z4798 u62 62) u86 86) u126 126),(R Z7648 u92 92),Z721⟩,⟨(R Z1763 u106 106),Z5479,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2549 49),(R Z6174 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3637,(R Z6934 u92 92),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z4004,(R Z7107 u92 92),(R (R Z139 u68 68) u83 83)⟩,⟨Z1129,(R (R (R Z4978 u62 62) u76 76) u126 126),Z1129,Z1129⟩,⟨Z1967,Z5722,Z1967,Z1967⟩,⟨(R u49 Z2920 49),Z6551,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z353,Z4332,(R (R Z7229 u82 82) u92 92),Z353⟩,⟨Z1308,Z5107,Z1308,Z1308⟩,⟨Z2152,(R Z5818 u106 106),Z2152,Z2152⟩,⟨(R u127 Z3164 127),(R Z6747 u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z587,Z4642,(R Z7423 u92 92),Z587⟩,⟨(R Z1547 u86 86),(R Z5363 u86 86),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R (R Z2369 u48 48) u62 62),(R Z6022 u68 68),(R (R Z2369 u48 48) u62 62),(R (R Z2369 u48 48) u62 62)⟩,⟨Z3460,(R Z6851 u68 68),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z747 79),Z4857,(R Z7681 u92 92),(R u79 Z747 79)⟩,⟨Z1815,Z5533,Z1815,Z1815⟩,⟨(R u113 Z2634 113),(R Z6230 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3691,(R Z6974 u92 92),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4070 u76 76),Z7127,(R u1 Z213 1)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5004 u76 76),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R (R Z2025 u104 104) u111 111),Z5745,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨Z2981,Z6622,Z2981,Z2981⟩⟩,⟨⟨(R u1 Z426 1),Z4448,(R Z7249 u82 82),(R u1 Z426 1)⟩,⟨(R (R Z1388 u83 83) u92 92),(R Z5150 u106 106),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2229,(R (R (R Z5842 u62 62) u106 106) u126 126),Z2229,Z2229⟩,⟨(R u127 Z3254 127),(R (R Z6769 u68 68) u83 83),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z669,(R (R Z4706 u62 62) u126 126),Z7452,Z669⟩,⟨Z1625,(R (R Z5383 u86 86) u106 106),Z1625,Z1625⟩,⟨(R u112 (R (R Z2502 u104 104) u111 111) 112),Z6071,(R u112 (R (R Z2502 u104 104) u111 111) 112),(R u112 (R (R Z2502 u104 104) u111 111) 112)⟩,⟨Z3506,(R Z6884 u82 82),Z3506,Z3506⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R (R Z4882 u62 62) u126 126),Z7729,(R u112 (R u79 Z788 79) 112)⟩,⟨(R u116 Z1858 116),(R (R (R Z5571 u62 62) u106 106) u126 126),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u49 Z2707 49),(R Z6291 u83 83),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3735,Z7000,Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3746,Z7022,(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z4888 u62 62) u106 106) u126 126),Z7739,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1893,(R (R Z5586 u62 62) u126 126),Z1893,Z1893⟩,⟨(R u113 Z2731 113),Z6311,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4092 u76 76),Z7133,(R u65 Z232 65)⟩,⟨Z1236,(R Z5012 u76 76),Z1236,Z1236⟩,⟨(R u40 Z2033 40),Z5753,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z2995,Z6658,Z2995,Z2995⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4466 u62 62) u126 126),(R Z7256 u82 82),(R u65 Z446 65)⟩,⟨Z1397,Z5162,Z1397,Z1397⟩,⟨(R Z2238 u111 111),(R (R (R Z5851 u62 62) u106 106) u126 126),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z6780 u68 68),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨Z689,(R (R Z4730 u62 62) u126 126),Z7481,Z689⟩,⟨(R Z1631 u24 24),(R (R Z5390 u86 86) u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2510 49),Z6087,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3538,Z6891,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3830,(R Z7045 u82 82),(R u65 Z30 65)⟩,⟨Z1023,(R Z4918 u76 76),Z7775,Z1023⟩,⟨Z1923,(R (R Z5616 u62 62) u126 126),Z1923,Z1923⟩,⟨(R (R Z2801 u86 86) u126 126),(R Z6450 u92 92),(R (R Z2801 u86 86) u126 126),(R (R Z2801 u86 86) u126 126)⟩⟩,⟨⟨Z275,(R Z4164 u106 106),Z7172,Z275⟩,⟨Z1274,(R Z5031 u76 76),Z1274,Z1274⟩,⟨Z2105,(R (R (R Z5773 u62 62) u106 106) u126 126),Z2105,Z2105⟩,⟨(R u127 Z3056 127),(R (R Z6714 u68 68) u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z484,(R (R Z4550 u62 62) u126 126),(R Z7298 u83 83),Z484⟩,⟨Z1471,(R Z5314 u86 86),Z1471,Z1471⟩,⟨(R u112 Z2274 112),(R Z5907 u92 92),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3326,(R Z6812 u68 68),Z3326,Z3326⟩⟩,⟨⟨Z710,(R Z4761 u106 106),Z7632,Z710⟩,⟨Z1727,(R Z5424 u106 106),Z1727,Z1727⟩,⟨(R u113 Z2533 113),Z6146,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3613,(R Z6912 u82 82),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3881,Z7073,(R u65 Z68 65)⟩,⟨Z1082,(R Z4955 u76 76),Z1082,Z1082⟩,⟨(R u40 Z1939 40),(R (R Z5679 u62 62) u126 126),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u127 Z2850 127),Z6519,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4282 u86 86),(R Z7197 u82 82),(R u15 Z320 15)⟩,⟨Z1297,(R (R (R Z5056 u62 62) u76 76) u126 126),Z1297,Z1297⟩,⟨Z2141,(R (R (R Z5801 u62 62) u106 106) u126 126),Z2141,Z2141⟩,⟨Z3100,(R Z6733 u68 68),Z3100,Z3100⟩⟩,⟨⟨(R u79 Z555 79),(R Z4594 u106 106),(R Z7361 u83 83),(R u79 Z555 79)⟩,⟨Z1506,(R Z5343 u86 86),Z1506,Z1506⟩,⟨Z2338,(R Z5990 u68 68),Z2338,Z2338⟩,⟨Z3417,(R Z6834 u68 68),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z730 15),Z4823,(R Z7658 u92 92),(R u15 Z730 15)⟩,⟨Z1788,(R (R Z5508 u62 62) u126 126),Z1788,Z1788⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z6195 u82 82),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3645,Z6941,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z163,Z4020,(R Z7113 u92 92),Z163⟩,⟨(R u88 Z1158 88),(R Z4983 u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z1972 u104 104),Z5727,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2940 113),Z6566,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u40 Z368 40),Z4376,(R (R Z7236 u82 82) u92 92),(R u40 Z368 40)⟩,⟨(R (R Z1335 u82 82) u92 92),Z5125,(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨Z2189,Z5825,Z2189,Z2189⟩,⟨(R u63 Z3233 63),(R (R Z6753 u68 68) u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4664 u106 106),(R Z7429 u92 92),(R u15 Z622 15)⟩,⟨(R (R Z1552 u86 86) u126 126),(R Z5371 u86 86),(R (R Z1552 u86 86) u126 126),(R (R Z1552 u86 86) u126 126)⟩,⟨(R u112 Z2378 112),Z6031,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3467,(R Z6859 u68 68),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z754 79),Z4862,Z7691,(R u79 Z754 79)⟩,⟨Z1822,(R (R Z5541 u62 62) u126 126),Z1822,Z1822⟩,⟨(R u116 Z2684 116),(R Z6250 u83 83),(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3701,(R Z6981 u92 92),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3763,Z7029,(R u1 Z18 1)⟩,⟨(R Z885 u20 20),Z4896,Z7746,(R Z885 u20 20)⟩,⟨Z1899,(R (R Z5597 u62 62) u126 126),Z1899,Z1899⟩,⟨(R u113 Z2739 113),Z6342,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4100 u76 76),Z7144,(R u65 Z239 65)⟩,⟨Z1248,(R Z5016 u76 76),Z1248,Z1248⟩,⟨(R u40 Z2040 40),Z5758,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R (R Z3014 u106 106) u126 126),Z6671,(R (R Z3014 u106 106) u126 126),(R (R Z3014 u106 106) u126 126)⟩⟩,⟨⟨(R u65 Z452 65),Z4484,(R Z7270 u82 82),(R u65 Z452 65)⟩,⟨Z1404,Z5169,Z1404,Z1404⟩,⟨Z2244,(R (R Z5856 u62 62) u126 126),Z2244,Z2244⟩,⟨(R u63 Z3273 63),(R Z6784 u68 68),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z693,(R Z4737 u76 76),(R Z7568 u92 92),Z693⟩,⟨Z1659,(R (R Z5397 u86 86) u106 106),Z1659,Z1659⟩,⟨(R u49 Z2515 49),Z6099,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3555,Z6896,Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z35,Z3847,(R Z7051 u82 82),Z35⟩,⟨Z1046,(R (R Z4939 u76 76) u86 86),Z7804,Z1046⟩,⟨(R u40 Z1927 40),Z5630,(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R (R Z2805 u86 86) u126 126),(R Z6470 u92 92),(R (R Z2805 u86 86) u126 126),(R (R Z2805 u86 86) u126 126)⟩⟩,⟨⟨Z286,(R (R Z4188 u62 62) u126 126),(R (R Z7178 u82 82) u83 83),Z286⟩,⟨Z1285,(R (R Z5036 u76 76) u106 106),Z1285,Z1285⟩,⟨Z2121,(R (R Z5782 u62 62) u126 126),Z2121,Z2121⟩,⟨(R u127 Z3063 127),(R (R Z6719 u68 68) u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z506 u76 76),Z4558,(R (R Z7333 u83 83) u92 92),(R Z506 u76 76)⟩,⟨Z1481,(R Z5327 u86 86),Z1481,Z1481⟩,⟨Z2295,Z5951,Z2295,Z2295⟩,⟨Z3352,(R (R Z6819 u68 68) u92 92),Z3352,Z3352⟩⟩,⟨⟨Z714,(R Z4786 u86 86),(R Z7638 u92 92),Z714⟩,⟨Z1736,Z5441,Z1736,Z1736⟩,⟨(R u113 Z2537 113),Z6154,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3617,(R (R Z6920 u83 83) u92 92),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3886,(R Z7095 u92 92),(R u1 Z91 1)⟩,⟨Z1086,(R Z4968 u76 76),Z1086,Z1086⟩,⟨Z1943,Z5708,Z1943,Z1943⟩,⟨(R (R Z2881 u24 24) u52 52),Z6534,(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4304 u86 86),(R Z7216 u82 82),(R u79 Z335 79)⟩,⟨Z1301,(R (R Z5081 u86 86) u106 106),Z1301,Z1301⟩,⟨Z2145,(R (R Z5806 u62 62) u126 126),Z2145,Z2145⟩,⟨(R u116 Z3111 116),(R Z6738 u68 68),(R u116 Z3111 116),(R u116 Z3111 116)⟩⟩,⟨⟨Z573,Z4604,(R Z7391 u83 83),Z573⟩,⟨Z1514,(R (R (R Z5351 u62 62) u86 86) u126 126),Z1514,Z1514⟩,⟨(R Z2344 u111 111),(R Z5999 u68 68),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3433,(R Z6839 u68 68),Z3433,Z3433⟩⟩,⟨⟨(R u15 Z737 15),Z4836,(R Z7665 u92 92),(R u15 Z737 15)⟩,⟨Z1798,(R Z5514 u106 106),Z1798,Z1798⟩,⟨Z2594,(R Z6210 u82 82),Z2594,Z2594⟩,⟨Z3661,Z6961,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z4032,Z7118,(R Z167 u20 20)⟩,⟨(R Z1181 u83 83),(R Z4989 u76 76),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z1977,(R Z5732 u106 106),Z1977,Z1977⟩,⟨(R u113 Z2952 113),Z6587,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4419 u62 62) u126 126),(R Z7240 u82 82),(R u88 Z393 88)⟩,⟨(R (R Z1340 u82 82) u92 92),(R (R Z5137 u62 62) u126 126),(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨Z2214,(R (R Z5831 u62 62) u126 126),Z2214,Z2214⟩,⟨(R u63 Z3244 63),(R (R Z6758 u68 68) u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4672 u62 62) u106 106) u126 126),Z7434,(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5375 u86 86) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6050,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3493,(R Z6870 u68 68),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z760 15),Z4870,Z7696,(R u15 Z760 15)⟩,⟨(R u40 Z1829 40),(R (R Z5550 u62 62) u126 126),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u116 Z2690 116),(R Z6262 u83 83),(R u116 Z2690 116),(R u116 Z2690 116)⟩,⟨Z3718,Z6991,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3810,Z7036,(R u65 Z22 65)⟩,⟨Z889,(R (R Z4903 u62 62) u126 126),Z7757,Z889⟩,⟨Z1911,(R Z5601 u106 106),Z1911,Z1911⟩,⟨Z2750,Z6406,Z2750,Z2750⟩⟩,⟨⟨Z262,(R Z4116 u76 76),Z7158,Z262⟩,⟨Z1260,(R Z5021 u76 76),Z1260,Z1260⟩,⟨(R u40 Z2049 40),Z5762,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z3018,Z6683,Z3018,Z3018⟩⟩,⟨⟨Z463,(R (R Z4512 u62 62) u126 126),(R Z7281 u82 82),Z463⟩,⟨Z1413,(R Z5176 u106 106),Z1413,Z1413⟩,⟨Z2251,(R (R Z5867 u62 62) u126 126),Z2251,Z2251⟩,⟨(R u127 (R u112 Z3300 112) 127),(R Z6789 u68 68),(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨Z697,(R Z4742 u76 76),Z7587,Z697⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R (R Z5402 u62 62) u86 86) u106 106) u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2525 113),Z6118,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3572,(R (R Z6901 u82 82) u83 83),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3860,(R Z7058 u83 83),(R u1 Z39 1)⟩,⟨Z1064,(R (R Z4943 u76 76) u86 86),Z7817,Z1064⟩,⟨Z1931,(R (R Z5646 u62 62) u126 126),Z1931,Z1931⟩,⟨(R u63 Z2815 63),(R Z6490 u92 92),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z295,(R Z4260 u86 86),(R (R Z7187 u82 82) u83 83),Z295⟩,⟨Z1289,(R (R (R (R Z5041 u62 62) u76 76) u106 106) u126 126),Z1289,Z1289⟩,⟨(R Z2131 u106 106),Z5790,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3084,(R Z6723 u68 68),Z3084,Z3084⟩⟩,⟨⟨(R Z510 u106 106),Z4568,(R Z7343 u83 83),(R Z510 u106 106)⟩,⟨Z1496,(R Z5331 u86 86),Z1496,Z1496⟩,⟨Z2314,(R Z5959 u68 68),Z2314,Z2314⟩,⟨Z3372,(R (R Z6824 u68 68) u92 92),Z3372,Z3372⟩⟩,⟨⟨Z718,(R (R Z4792 u86 86) u106 106),(R Z7644 u92 92),Z718⟩,⟨(R Z1760 u106 106),Z5464,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2546 49),Z6166,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3632,(R Z6927 u83 83),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3988 u86 86),Z7101,(R u1 Z104 1)⟩,⟨Z1096,(R (R Z4972 u76 76) u106 106),Z1096,Z1096⟩,⟨Z1958,(R Z5718 u106 106),Z1958,Z1958⟩,⟨(R u116 (R u88 Z2898 88) 116),Z6546,(R u116 (R u88 Z2898 88) 116),(R u116 (R u88 Z2898 88) 116)⟩⟩,⟨⟨(R u79 Z344 79),(R (R (R Z4312 u62 62) u86 86) u126 126),(R Z7226 u82 82),(R u79 Z344 79)⟩,⟨Z1305,Z5103,Z1305,Z1305⟩,⟨Z2149,(R (R Z5815 u62 62) u126 126),Z2149,Z2149⟩,⟨(R u63 Z3140 63),(R Z6743 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z582,(R Z4622 u106 106),Z7413,Z582⟩,⟨Z1529,(R Z5358 u86 86),Z1529,Z1529⟩,⟨Z2353,(R Z6011 u68 68),Z2353,Z2353⟩,⟨Z3451,(R Z6846 u68 68),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z743 79),(R Z4852 u106 106),(R Z7676 u92 92),(R u79 Z743 79)⟩,⟨Z1812,(R Z5525 u106 106),Z1812,Z1812⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z6219 u82 82),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3670,(R Z6971 u92 92),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4048 u62 62) u126 126),Z7123,(R u1 Z200 1)⟩,⟨(R u88 Z1216 88),(R (R (R Z5001 u62 62) u76 76) u126 126),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2019,Z5738,Z2019,Z2019⟩,⟨(R u113 Z2958 113),Z6607,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4432,(R Z7246 u82 82),(R u1 Z414 1)⟩,⟨Z1356,(R (R Z5147 u62 62) u126 126),Z1356,Z1356⟩,⟨Z2223,(R Z5838 u106 106),Z2223,Z2223⟩,⟨(R u127 Z3250 127),(R (R Z6763 u68 68) u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4692 u62 62) u126 126),Z7447,(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5380 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u112 Z2493 112),Z6063,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3500,(R Z6877 u68 68),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z766 15),Z4877,Z7722,(R u15 Z766 15)⟩,⟨Z1846,Z5563,Z1846,Z1846⟩,⟨(R u116 Z2694 116),(R Z6286 u83 83),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3725,Z6996,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3823,(R (R Z7041 u82 82) u92 92),(R u65 Z26 65)⟩,⟨Z937,(R Z4910 u76 76),Z7762,Z937⟩,⟨Z1918,(R (R Z5607 u62 62) u126 126),Z1918,Z1918⟩,⟨(R Z2775 u62 62),Z6430,(R Z2775 u62 62),(R Z2775 u62 62)⟩⟩,⟨⟨Z270,Z4136,Z7163,Z270⟩,⟨Z1267,(R Z5027 u76 76),Z1267,Z1267⟩,⟨(R (R u40 Z2055 40) u48 48),(R Z5768 u106 106),(R (R u40 Z2055 40) u48 48),(R (R u40 Z2055 40) u48 48)⟩,⟨(R u127 Z3045 127),Z6698,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z478,Z4524,(R Z7289 u82 82),Z478⟩,⟨Z1447,(R (R Z5186 u62 62) u126 126),Z1447,Z1447⟩,⟨Z2258,Z5879,Z2258,Z2258⟩,⟨Z3320,(R Z6807 u68 68),Z3320,Z3320⟩⟩,⟨⟨Z706,(R Z4749 u76 76),Z7611,Z706⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5410 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2529 113),Z6130,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3589,(R Z6906 u82 82),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3866,Z7069,(R u1 Z43 1)⟩,⟨(R Z1072 u86 86),(R (R Z4947 u76 76) u86 86),Z7839,(R Z1072 u86 86)⟩,⟨(R u40 Z1935 40),(R Z5656 u106 106),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u127 Z2840 127),Z6502,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z299 u86 86),(R Z4268 u86 86),(R Z7192 u82 82),(R Z299 u86 86)⟩,⟨Z1293,(R Z5049 u76 76),Z1293,Z1293⟩,⟨Z2137,(R Z5796 u106 106),Z2137,Z2137⟩,⟨(R Z3095 u52 52),(R Z6729 u68 68),(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨(R u15 Z519 15),Z4580,(R Z7353 u83 83),(R u15 Z519 15)⟩,⟨Z1501,(R (R (R Z5339 u62 62) u86 86) u126 126),Z1501,Z1501⟩,⟨Z2327,(R Z5970 u68 68),Z2327,Z2327⟩,⟨Z3380,(R Z6829 u68 68),Z3380,Z3380⟩⟩,⟨⟨Z722,(R (R Z4812 u62 62) u126 126),(R Z7650 u92 92),Z722⟩,⟨Z1765,(R (R Z5480 u62 62) u126 126),Z1765,Z1765⟩,⟨(R u49 Z2550 49),(R Z6182 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3639,Z6935,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z146,Z4008,(R Z7108 u92 92),Z146⟩,⟨Z1141,(R Z4979 u76 76),Z1141,Z1141⟩,⟨Z1968,Z5723,Z1968,Z1968⟩,⟨(R u49 Z2921 49),Z6554,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z354,Z4340,(R (R Z7230 u82 82) u92 92),Z354⟩,⟨Z1320,Z5112,Z1320,Z1320⟩,⟨Z2153,(R Z5820 u106 106),Z2153,Z2153⟩,⟨(R u127 Z3165 127),(R (R (R Z6748 u68 68) u82 82) u83 83),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z588,(R (R Z4646 u62 62) u126 126),(R Z7424 u92 92),Z588⟩,⟨(R (R Z1548 u86 86) u126 126),(R Z5364 u86 86),(R (R Z1548 u86 86) u126 126),(R (R Z1548 u86 86) u126 126)⟩,⟨(R Z2370 u48 48),(R Z6023 u68 68),(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨Z3462,(R Z6852 u68 68),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4858 u62 62) u126 126),(R Z7683 u92 92),(R u79 Z748 79)⟩,⟨Z1817,Z5534,Z1817,Z1817⟩,⟨(R u116 Z2678 116),(R Z6231 u82 82),(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3692,(R Z6976 u92 92),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4074 u76 76),Z7128,(R u65 Z221 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5006 u76 76),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R (R Z2027 u104 104) u111 111),(R (R Z5746 u62 62) u126 126),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R Z2986 u62 62),Z6623,(R Z2986 u62 62),(R Z2986 u62 62)⟩⟩,⟨⟨(R u65 Z434 65),Z4452,(R Z7251 u82 82),(R u65 Z434 65)⟩,⟨(R (R Z1389 u83 83) u92 92),Z5151,(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2230,(R Z5844 u106 106),Z2230,Z2230⟩,⟨(R u127 Z3256 127),(R (R Z6770 u68 68) u83 83),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z671,(R (R Z4708 u62 62) u126 126),Z7455,Z671⟩,⟨(R Z1627 u24 24),(R Z5384 u86 86),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u112 (R Z2503 u111 111) 112),Z6078,(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨Z3517,Z6886,Z3517,Z3517⟩⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R Z4883 u106 106),Z7732,(R u112 (R u79 Z793 79) 112)⟩,⟨(R (R Z1866 u68 68) u104 104),Z5574,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u49 Z2712 49),Z6298,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3737,Z7007,Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3747,Z7023,(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4889,Z7740,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1894,Z5587,Z1894,Z1894⟩,⟨(R u113 Z2732 113),Z6319,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4094 u76 76) u106 106),Z7135,(R u65 Z233 65)⟩,⟨Z1241,(R Z5013 u76 76),Z1241,Z1241⟩,⟨(R u40 Z2034 40),(R Z5754 u106 106),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨Z3006,Z6659,Z3006,Z3006⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4468 u62 62) u126 126),(R Z7260 u82 82),(R u65 Z447 65)⟩,⟨Z1398,(R (R Z5164 u62 62) u126 126),Z1398,Z1398⟩,⟨(R Z2240 u111 111),(R (R (R Z5852 u62 62) u106 106) u126 126),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3264,(R (R Z6781 u68 68) u92 92),Z3264,Z3264⟩⟩,⟨⟨Z690,(R (R Z4732 u62 62) u126 126),Z7484,Z690⟩,⟨(R u88 Z1646 88),(R Z5392 u86 86),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u49 Z2511 49),Z6094,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3540,Z6892,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3832,(R Z7047 u82 82),(R u65 Z31 65)⟩,⟨Z1025,(R Z4919 u76 76),Z7786,Z1025⟩,⟨Z1924,Z5622,Z1924,Z1924⟩,⟨(R Z2802 u86 86),(R Z6454 u92 92),(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨Z277,Z4168,(R (R Z7173 u82 82) u83 83),Z277⟩,⟨Z1280,(R Z5033 u76 76),Z1280,Z1280⟩,⟨Z2107,Z5774,Z2107,Z2107⟩,⟨(R u127 Z3057 127),(R (R Z6715 u68 68) u83 83),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z485,(R (R Z4552 u62 62) u126 126),(R Z7305 u83 83),Z485⟩,⟨Z1478,(R Z5316 u86 86),Z1478,Z1478⟩,⟨Z2276,Z5915,Z2276,Z2276⟩,⟨Z3327,(R Z6814 u68 68),Z3327,Z3327⟩⟩,⟨⟨Z711,Z4762,(R Z7633 u92 92),Z711⟩,⟨Z1733,(R (R Z5430 u62 62) u126 126),Z1733,Z1733⟩,⟨(R u113 Z2534 113),Z6147,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3614,(R Z6915 u82 82),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3882,Z7077,(R u65 Z70 65)⟩,⟨Z1083,(R Z4964 u76 76),Z1083,Z1083⟩,⟨(R u40 Z1940 40),(R (R Z5686 u62 62) u126 126),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u127 Z2852 127),Z6526,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4284 u86 86),(R Z7200 u82 82),(R u79 Z328 79)⟩,⟨Z1298,(R Z5074 u86 86),Z1298,Z1298⟩,⟨Z2142,Z5802,Z2142,Z2142⟩,⟨(R u116 Z3105 116),(R Z6735 u68 68),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4596 u106 106),(R Z7368 u83 83),(R u79 Z556 79)⟩,⟨Z1508,(R (R Z5345 u86 86) u106 106),Z1508,Z1508⟩,⟨Z2340,(R Z5991 u68 68),Z2340,Z2340⟩,⟨Z3418,(R Z6835 u68 68),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4825 u62 62) u126 126),(R Z7659 u92 92),(R u15 Z731 15)⟩,⟨Z1789,Z5509,Z1789,Z1789⟩,⟨(R u113 Z2572 113),(R Z6198 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3647,Z6944,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4022 u106 106),(R Z7114 u92 92),(R Z164 u20 20)⟩,⟨(R u88 Z1159 88),(R (R Z4984 u76 76) u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z1973 u104 104),Z5729,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u113 Z2943 113),Z6567,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u40 Z371 40),Z4384,(R (R Z7237 u82 82) u92 92),(R u40 Z371 40)⟩,⟨(R (R Z1336 u82 82) u92 92),Z5127,(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨Z2191,Z5826,Z2191,Z2191⟩,⟨(R u63 Z3235 63),(R (R Z6754 u68 68) u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4666 u106 106),(R Z7430 u92 92),(R u15 Z630 15)⟩,⟨Z1553,(R (R (R Z5372 u62 62) u86 86) u126 126),Z1553,Z1553⟩,⟨Z2383,(R Z6034 u82 82),Z2383,Z2383⟩,⟨Z3488,(R Z6861 u68 68),Z3488,Z3488⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R Z4867 u62 62) u126 126),Z7692,(R (R u79 Z757 79) u111 111)⟩,⟨(R u40 Z1823 40),Z5543,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u116 (R u84 Z2686 84) 116),(R Z6254 u83 83),(R u116 (R u84 Z2686 84) 116),(R u116 (R u84 Z2686 84) 116)⟩,⟨Z3703,Z6982,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3765,Z7030,(R u65 Z19 65)⟩,⟨(R Z886 u20 20),(R (R Z4897 u62 62) u126 126),Z7747,(R Z886 u20 20)⟩,⟨Z1900,Z5598,Z1900,Z1900⟩,⟨(R u113 Z2743 113),Z6346,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z247,(R Z4104 u76 76),Z7146,Z247⟩,⟨Z1256,(R Z5018 u76 76),Z1256,Z1256⟩,⟨(R u40 Z2042 40),Z5759,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R Z3015 u106 106),Z6674,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z455,Z4504,(R Z7271 u82 82),Z455⟩,⟨Z1406,Z5170,Z1406,Z1406⟩,⟨Z2245,(R (R Z5861 u62 62) u126 126),Z2245,Z2245⟩,⟨(R u127 (R u112 Z3296 112) 127),(R Z6785 u68 68),(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨Z694,(R Z4738 u76 76),(R Z7573 u92 92),Z694⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5398 u86 86) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2518 49),(R Z6102 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3557,Z6897,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3848,(R Z7052 u82 82),(R u1 Z36 1)⟩,⟨Z1048,(R (R Z4940 u76 76) u86 86),Z7807,Z1048⟩,⟨(R u40 Z1928 40),(R (R (R Z5637 u62 62) u106 106) u126 126),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u63 Z2808 63),(R Z6474 u92 92),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z288,(R Z4256 u86 86),(R (R Z7179 u82 82) u83 83),Z288⟩,⟨Z1286,(R (R Z5037 u76 76) u106 106),Z1286,Z1286⟩,⟨Z2122,(R (R Z5787 u62 62) u126 126),Z2122,Z2122⟩,⟨Z3068,(R Z6720 u68 68),Z3068,Z3068⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4560,(R (R Z7338 u83 83) u92 92),(R (R Z507 u76 76) u106 106)⟩,⟨Z1482,(R Z5328 u86 86),Z1482,Z1482⟩,⟨Z2300,(R Z5954 u68 68),Z2300,Z2300⟩,⟨Z3353,(R (R Z6820 u68 68) u92 92),Z3353,Z3353⟩⟩,⟨⟨Z715,(R Z4788 u86 86),(R Z7641 u92 92),Z715⟩,⟨Z1737,(R (R Z5442 u62 62) u126 126),Z1737,Z1737⟩,⟨(R u113 Z2538 113),Z6155,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3618,(R Z6921 u83 83),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3976 u76 76),Z7096,(R u1 Z92 1)⟩,⟨Z1093,(R Z4969 u76 76),Z1093,Z1093⟩,⟨Z1955,(R Z5710 u106 106),Z1955,Z1955⟩,⟨(R u116 Z2886 116),Z6535,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4306 u86 86),(R Z7217 u82 82),(R u79 Z340 79)⟩,⟨Z1302,(R Z5086 u86 86),Z1302,Z1302⟩,⟨Z2146,Z5809,Z2146,Z2146⟩,⟨(R u116 Z3114 116),(R Z6739 u68 68),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨Z579,Z4610,(R Z7397 u83 83),Z579⟩,⟨Z1517,(R Z5352 u86 86),Z1517,Z1517⟩,⟨(R Z2345 u111 111),(R Z6006 u68 68),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3434,(R Z6840 u68 68),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4837 u62 62) u126 126),(R Z7666 u92 92),(R u15 Z739 15)⟩,⟨Z1799,Z5518,Z1799,Z1799⟩,⟨(R u49 Z2609 49),(R Z6211 u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3663,Z6966,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z194,Z4038,Z7119,Z194⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R (R Z4990 u62 62) u76 76) u126 126),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u40 Z1978 40),(R Z5733 u106 106),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u113 Z2953 113),Z6594,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R (R Z4420 u62 62) u126 126),(R Z7242 u82 82),(R (R Z401 u68 68) u104 104)⟩,⟨Z1341,Z5138,Z1341,Z1341⟩,⟨Z2217,Z5835,Z2217,Z2217⟩,⟨(R u63 Z3247 63),(R (R Z6759 u68 68) u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4676,Z7439,(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5376 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6054 u92 92),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3495,(R Z6873 u68 68),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z761 15),Z4873,Z7700,(R u15 Z761 15)⟩,⟨(R u40 Z1831 40),(R (R Z5558 u62 62) u126 126),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u116 (R u84 Z2691 84) 116),(R Z6270 u83 83),(R u116 (R u84 Z2691 84) 116),(R u116 (R u84 Z2691 84) 116)⟩,⟨Z3719,Z6992,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3813,(R (R Z7037 u82 82) u83 83),(R u65 Z23 65)⟩,⟨Z934,(R (R Z4905 u76 76) u86 86),Z7758,Z934⟩,⟨Z1912,Z5603,Z1912,Z1912⟩,⟨Z2753,Z6410,Z2753,Z2753⟩⟩,⟨⟨Z263,(R (R (R Z4118 u62 62) u76 76) u126 126),Z7159,Z263⟩,⟨Z1262,(R (R Z5022 u76 76) u106 106),Z1262,Z1262⟩,⟨(R (R u40 Z2051 40) u48 48),Z5765,(R (R u40 Z2051 40) u48 48),(R (R u40 Z2051 40) u48 48)⟩,⟨(R u63 Z3024 63),Z6686,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z471,Z4518,(R Z7282 u82 82),Z471⟩,⟨(R Z1415 u20 20),(R (R (R Z5177 u62 62) u106 106) u126 126),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨Z2252,(R (R Z5868 u62 62) u126 126),Z2252,Z2252⟩,⟨Z3317,(R Z6791 u68 68),Z3317,Z3317⟩⟩,⟨⟨Z702,(R Z4743 u76 76),Z7595,Z702⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5403 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2526 113),(R Z6121 u92 92),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3575,(R Z6902 u82 82),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3861,(R Z7062 u83 83),(R u1 Z40 1)⟩,⟨Z1065,(R (R Z4944 u76 76) u86 86),Z7833,Z1065⟩,⟨Z1932,Z5650,Z1932,Z1932⟩,⟨(R u63 Z2826 63),(R Z6491 u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z296 u86 86),(R Z4262 u86 86),(R Z7189 u82 82),(R Z296 u86 86)⟩,⟨Z1290,(R Z5042 u76 76),Z1290,Z1290⟩,⟨(R Z2133 u106 106),Z5793,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3087,(R Z6725 u68 68),Z3087,Z3087⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4570,(R Z7344 u83 83),(R (R Z511 u76 76) u106 106)⟩,⟨Z1497,(R (R Z5333 u86 86) u106 106),Z1497,Z1497⟩,⟨Z2318,(R (R Z5962 u68 68) u82 82),Z2318,Z2318⟩,⟨Z3373,(R (R Z6825 u68 68) u92 92),Z3373,Z3373⟩⟩,⟨⟨Z719,(R Z4793 u86 86),(R Z7646 u92 92),Z719⟩,⟨Z1761,Z5465,Z1761,Z1761⟩,⟨(R u49 Z2547 49),Z6167,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3633,(R Z6930 u83 83),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3992,Z7102,(R u65 Z127 65)⟩,⟨(R Z1098 u24 24),(R Z4976 u76 76),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z1959,Z5719,Z1959,Z1959⟩,⟨(R u116 (R u88 Z2903 88) 116),Z6547,(R u116 (R u88 Z2903 88) 116),(R u116 (R u88 Z2903 88) 116)⟩⟩,⟨⟨(R u79 Z346 79),Z4316,(R (R Z7227 u82 82) u92 92),(R u79 Z346 79)⟩,⟨Z1306,Z5104,Z1306,Z1306⟩,⟨Z2150,(R (R Z5816 u62 62) u126 126),Z2150,Z2150⟩,⟨(R u127 Z3162 127),(R Z6744 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z583,Z4638,Z7414,Z583⟩,⟨Z1532,(R Z5361 u86 86),Z1532,Z1532⟩,⟨Z2355,(R Z6013 u68 68),Z2355,Z2355⟩,⟨Z3452,(R Z6847 u68 68),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z744 79),Z4854,(R Z7677 u92 92),(R u79 Z744 79)⟩,⟨Z1813,(R (R Z5531 u62 62) u126 126),Z1813,Z1813⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z6226 u82 82),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3689,(R Z6972 u92 92),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4050 u76 76),Z7124,(R u1 Z201 1)⟩,⟨(R u88 Z1218 88),(R Z5002 u76 76),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2022,Z5741,Z2022,Z2022⟩,⟨Z2961,Z6610,Z2961,Z2961⟩⟩,⟨⟨(R u1 Z415 1),Z4440,(R Z7247 u82 82),(R u1 Z415 1)⟩,⟨Z1364,Z5148,Z1364,Z1364⟩,⟨Z2224,(R Z5840 u106 106),Z2224,Z2224⟩,⟨(R u127 Z3252 127),(R (R Z6764 u68 68) u83 83),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4700,Z7448,(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5381 u62 62) u86 86) u126 126),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u112 Z2496 112),Z6066,(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨Z3503,(R Z6880 u68 68),Z3503,Z3503⟩⟩,⟨⟨(R u79 Z786 79),Z4880,Z7725,(R u79 Z786 79)⟩,⟨(R u116 Z1847 116),(R (R Z5565 u62 62) u126 126),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2700,(R Z6287 u83 83),Z2700,Z2700⟩,⟨Z3726,Z6997,Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3826,(R Z7042 u82 82),(R u65 Z27 65)⟩,⟨(R Z938 u20 20),(R Z4911 u76 76),Z7764,(R Z938 u20 20)⟩,⟨Z1919,Z5608,Z1919,Z1919⟩,⟨Z2776,Z6434,Z2776,Z2776⟩⟩,⟨⟨Z271,Z4138,Z7165,Z271⟩,⟨Z1268,(R (R (R Z5028 u62 62) u76 76) u126 126),Z1268,Z1268⟩,⟨Z2083,(R Z5769 u106 106),Z2083,Z2083⟩,⟨(R u127 Z3049 127),Z6699,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z481,(R Z4526 u106 106),(R Z7292 u82 82),Z481⟩,⟨Z1452,(R (R Z5191 u62 62) u126 126),Z1452,Z1452⟩,⟨Z2262,Z5883,Z2262,Z2262⟩,⟨Z3321,(R Z6808 u68 68),Z3321,Z3321⟩⟩,⟨⟨Z707,(R (R (R Z4750 u62 62) u76 76) u126 126),Z7622,Z707⟩,⟨Z1712,(R (R (R Z5411 u62 62) u86 86) u126 126),Z1712,Z1712⟩,⟨(R u113 Z2530 113),Z6131,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3591,(R Z6907 u82 82),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3868,(R Z7070 u92 92),(R u1 Z44 1)⟩,⟨(R Z1074 u86 86),(R (R Z4950 u76 76) u86 86),Z7842,(R Z1074 u86 86)⟩,⟨(R u40 Z1936 40),Z5661,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u127 Z2846 127),Z6510,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z300,(R Z4270 u86 86),(R Z7193 u82 82),Z300⟩,⟨Z1294,(R (R (R Z5050 u62 62) u76 76) u126 126),Z1294,Z1294⟩,⟨Z2138,(R Z5797 u106 106),Z2138,Z2138⟩,⟨(R Z3096 u52 52),(R Z6730 u68 68),(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4586 u62 62) u126 126),(R Z7356 u83 83),(R u15 Z531 15)⟩,⟨Z1502,(R Z5340 u86 86),Z1502,Z1502⟩,⟨Z2328,(R Z5978 u68 68),Z2328,Z2328⟩,⟨Z3392,(R Z6830 u68 68),Z3392,Z3392⟩⟩,⟨⟨Z723,Z4815,(R Z7651 u92 92),Z723⟩,⟨Z1770,(R (R Z5487 u62 62) u126 126),Z1770,Z1770⟩,⟨(R u49 Z2551 49),(R (R Z6186 u82 82) u92 92),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3641,Z6936,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z156,Z4010,(R Z7109 u92 92),Z156⟩,⟨Z1142,(R Z4980 u76 76),Z1142,Z1142⟩,⟨Z1969,(R (R Z5724 u62 62) u126 126),Z1969,Z1969⟩,⟨(R u49 Z2927 49),Z6555,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u40 Z357 40),Z4360,(R (R Z7232 u82 82) u92 92),(R u40 Z357 40)⟩,⟨Z1321,(R (R Z5114 u62 62) u126 126),Z1321,Z1321⟩,⟨Z2154,(R Z5821 u106 106),Z2154,Z2154⟩,⟨(R u127 Z3166 127),(R (R Z6749 u68 68) u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z590,(R (R Z4648 u62 62) u126 126),(R Z7425 u92 92),Z590⟩,⟨(R Z1549 u126 126),(R Z5365 u86 86),(R Z1549 u126 126),(R Z1549 u126 126)⟩,⟨(R (R Z2372 u48 48) u62 62),(R Z6026 u68 68),(R (R Z2372 u48 48) u62 62),(R (R Z2372 u48 48) u62 62)⟩,⟨Z3463,(R Z6854 u68 68),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z749 79),Z4859,(R Z7684 u92 92),(R u79 Z749 79)⟩,⟨Z1818,(R Z5535 u106 106),Z1818,Z1818⟩,⟨(R u116 (R u84 Z2680 84) 116),(R Z6234 u83 83),(R u116 (R u84 Z2680 84) 116),(R u116 (R u84 Z2680 84) 116)⟩,⟨Z3696,(R Z6977 u92 92),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4076 u76 76),Z7129,(R u65 Z225 65)⟩,⟨(R u88 Z1228 88),(R Z5009 u76 76),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R (R Z2028 u104 104) u111 111),Z5750,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R Z2987 u62 62),Z6627,(R Z2987 u62 62),(R Z2987 u62 62)⟩⟩,⟨⟨(R u65 Z437 65),Z4458,(R Z7252 u82 82),(R u65 Z437 65)⟩,⟨(R Z1390 u92 92),Z5154,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2235,(R Z5845 u106 106),Z2235,Z2235⟩,⟨(R u127 Z3257 127),(R (R Z6773 u68 68) u83 83),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z676,Z4722,Z7459,Z676⟩,⟨(R Z1628 u24 24),(R Z5387 u86 86),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),Z6079,(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,⟨Z3521,Z6888,Z3521,Z3521⟩⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R Z4884 u106 106),Z7735,(R u112 (R u79 Z794 79) 112)⟩,⟨Z1871,(R (R Z5576 u62 62) u126 126),Z1871,Z1871⟩,⟨(R u49 Z2717 49),(R Z6302 u92 92),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3739,Z7010,Z3739,Z3739⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35321 ok35321)
