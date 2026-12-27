import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s31829 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490079) (lf 8559955859918876213260) (lf 90117)) (node (lf 2214830097) (lf 138551552344128) (lf 8707854098070271393852) (lf 2214830097)) (node (lf 729097) (lf 963856087936303132) (lf 729097) (lf 729097)) (node (lf 1925351) (lf 882810539720867852) (lf 1925351) (lf 1925351))) (node (node (lf 5033517067) (lf 3318163) (lf 7231871355800711905300) (lf 5033517067)) (node (lf 1548453) (lf 1008889885857349648) (lf 1548453) (lf 1548453)) (node (lf 1071978770998051014) (lf 1008926169741606964) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16846250155) (lf 1044940128051331110) (lf 16846250155) (lf 16846250155))) (node (node (lf 46732801187861) (lf 13086916624) (lf 8117369123332002562084) (lf 46732801187861)) (node (lf 93696104730989123407855638) (lf 113255335444496) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415315) (lf 1135043453861691456) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577781975) (lf 1062960575552520266) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537361547) (lf 13087146030) (lf 7305793452179133595690) (lf 10537361547)) (node (lf 16980091037) (lf 1008889885857677336) (lf 16980091037) (lf 16980091037)) (node (lf 51133398294557) (lf 9150566962934502342742) (lf 51133398294557) (lf 51133398294557)) (node (lf 909407) (lf 828755793682972680) (lf 909407) (lf 909407)))) (node (node (node (lf 1597575) (lf 3506479) (lf 8560090967907697573900) (lf 1597575)) (node (lf 352291) (lf 113262784806990) (lf 8707836088069808390212) (lf 352291)) (node (lf 120410416439435) (lf 100059182432302) (lf 120410416439435) (lf 120410416439435)) (node (lf 7315693637) (lf 860277698713649172) (lf 7315693637) (lf 7315693637))) (node (node (lf 81000833945388945089052676) (lf 3309933) (lf 6936804515414115024916) (lf 81000833945388945089052676)) (node (lf 1466419) (lf 3490037776) (lf 1466419) (lf 1466419)) (node (lf 925773) (lf 1008906378532257846) (lf 925773) (lf 925773)) (node (lf 1135037413930598604) (lf 990896933328093234) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1677910023) (lf 89620398735384) (lf 8117414159328276348964) (lf 1677910023)) (node (lf 66524816023607) (lf 1117010363385823248) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332287348761) (lf 963882477960216652) (lf 53332287348761) (lf 53332287348761)) (node (lf 1121531562716496056) (lf 1044956072647655516) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 85835946946058649289785356) (lf 119857706909748) (lf 8560136024794692288562) (lf 85835946946058649289785356)) (node (lf 614467) (lf 963853888913047576) (lf 614467) (lf 614467)) (node (lf 105181121531399715324264476) (lf 105012756471820) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 9445859000902036996286) (lf 945857082320945160) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 4630683653) (lf 3408193) (lf 7969876222341210996748) (lf 4630683653)) (node (lf 56628003266567) (lf 1008923977362178134) (lf 8560280157574954451026) (lf 56628003266567)) (node (lf 59928551710733) (lf 100061195714612) (lf 59928551710733) (lf 59928551710733)) (node (lf 6912794663) (lf 990873288258060308) (lf 6912794663) (lf 6912794663))) (node (node (lf 5301723147) (lf 3391869) (lf 8707709960891962720276) (lf 5301723147)) (node (lf 8929061901273685835922) (lf 123151745187856) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 102158438020455122562727954) (lf 981886980865081402) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8255332403) (lf 945860937725395004) (lf 8255332403) (lf 8255332403))) (node (node (lf 31337759285257) (lf 89620667072540) (lf 8117513238520078680100) (lf 31337759285257)) (node (lf 67623924949035) (lf 7600761203478323494936) (lf 67623924949035) (lf 67623924949035)) (node (lf 136903762043033) (lf 1117005965339295822) (lf 136903762043033) (lf 136903762043033)) (node (lf 16846250171) (lf 972854491231649800) (lf 16846250171) (lf 16846250171))) (node (node (lf 121506572181645) (lf 1008913531129298998) (lf 7453367412465659838520) (lf 121506572181645)) (node (lf 125357547602052) (lf 1116976278525575192) (lf 125357547602052) (lf 125357547602052)) (node (lf 1826911) (lf 122606686879752) (lf 1826911) (lf 1826911)) (node (lf 3162371) (lf 972885277557686280) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355901063) (lf 3162451) (lf 8560280119092047478796) (lf 13355901063)) (node (lf 58827831894059) (lf 1117015865977405536) (lf 58827831894059) (lf 58827831894059)) (node (lf 130305886871693) (lf 136347495432244) (lf 130305886871693) (lf 130305886871693)) (node (lf 136355080093924) (lf 945860936114782244) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 5570453523) (lf 85766403489808) (lf 8707836061681529323540) (lf 5570453523)) (node (lf 3825639445) (lf 1135009369000722448) (lf 3825639445) (lf 3825639445)) (node (lf 5704933445) (lf 113257214492736) (lf 5704933445) (lf 5704933445)) (node (lf 13724936103172049240116) (lf 909835989198389318) (lf 13724936103172049240116) (lf 13724936103172049240116))) (node (node (lf 119309428007061) (lf 107212853608476) (lf 8707709970787567370278) (lf 119309428007061)) (node (lf 35738222026805) (lf 1008889885857579032) (lf 35738222026805) (lf 35738222026805)) (node (lf 121510733439131) (lf 1008923970718318676) (lf 121510733439131) (lf 121510733439131)) (node (lf 141304224653501) (lf 1044916484389896200) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 778263) (lf 1116994973108994106) (lf 7453367414664683094076) (lf 778263)) (node (lf 5973270597) (lf 9297996768450533867548) (lf 5973270597) (lf 5973270597)) (node (lf 141302345441441) (lf 118753631862792) (lf 141302345441441) (lf 141302345441441)) (node (lf 3326221) (lf 1062964968028782600) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 548871) (lf 3227941) (lf 6936714439023520940044) (lf 548871)) (node (lf 4362346521) (lf 981896879892283468) (lf 8117459212916736180292) (lf 4362346521)) (node (lf 50033081294923) (lf 1116978477548601372) (lf 50033081294923) (lf 50033081294923)) (node (lf 1990891) (lf 909832137485139980) (lf 1990891) (lf 1990891))) (node (node (lf 13624254603) (lf 3490145) (lf 6936741465019331723284) (lf 13624254603)) (node (lf 1941693) (lf 85765396856848) (lf 1941693) (lf 1941693)) (node (lf 8781650092016033906830) (lf 1135030259721961524) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 110016824881924623630630988) (lf 882810541734133802) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 83418980840614172431630340) (lf 119859854393360) (lf 7231952429390097743908) (lf 83418980840614172431630340)) (node (lf 135802102669491) (lf 113257214492688) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076798002144061571270) (lf 8265069198701746569292) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121032793) (lf 1044950575089516626) (lf 8121032793) (lf 8121032793))) (node (node (lf 14698111123) (lf 100060054863924) (lf 8117540263416377835562) (lf 14698111123)) (node (lf 516155) (lf 918817892505059352) (lf 516155) (lf 516155)) (node (lf 53332555767885) (lf 9298167937122211463254) (lf 53332555767885) (lf 53332555767885)) (node (lf 2105583) (lf 945849385739436040) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1335443) (lf 3424565) (lf 7453313345080875483148) (lf 1335443)) (node (lf 1400995) (lf 119857706909780) (lf 7969939304621831503942) (lf 1400995)) (node (lf 8634058123378647646346) (lf 7516618798) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 6778560549) (lf 828743699524943892) (lf 6778560549) (lf 6778560549))) (node (node (lf 9887797112474236461060) (lf 3539313) (lf 7748461254658811691028) (lf 9887797112474236461060)) (node (lf 63225878437907) (lf 123151745138704) (lf 63225878437907) (lf 63225878437907)) (node (lf 7583932433) (lf 9150593966940080570422) (lf 7583932433) (lf 7583932433)) (node (lf 7449927727) (lf 860290895269298232) (lf 7449927727) (lf 7449927727))) (node (node (lf 5838921751) (lf 927848735823216664) (lf 7453367401470543560740) (lf 5838921751)) (node (lf 66524279119897) (lf 1117012562409111568) (lf 66524279119897) (lf 66524279119897)) (node (lf 6510288981) (lf 981896876469731404) (lf 6510288981) (lf 6510288981)) (node (lf 8389615707) (lf 1062970465587028060) (lf 8389615707) (lf 8389615707))) (node (node (lf 85837127663780156267462668) (lf 10939662388) (lf 7969885250431186681906) (lf 85837127663780156267462668)) (node (lf 1663171) (lf 1116976278525345816) (lf 1663171) (lf 1663171)) (node (lf 139103053766861) (lf 118760074371160) (lf 139103053766861) (lf 139103053766861)) (node (lf 8658067553) (lf 1062950674377408520) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 11074183301) (lf 3547567) (lf 8560181039900245147660) (lf 11074183301)) (node (lf 15503646887) (lf 1117010368419266646) (lf 8707908156658962727000) (lf 15503646887)) (node (lf 7315628109) (lf 1135007169977434164) (lf 7315628109) (lf 7315628109)) (node (lf 15638257831) (lf 1062954525352886292) (lf 15638257831) (lf 15638257831))) (node (node (lf 13892706443) (lf 3383707) (lf 7969876226739257507860) (lf 13892706443)) (node (lf 3825639475) (lf 100059853537296) (lf 3825639475) (lf 3825639475)) (node (lf 133605092909203) (lf 9298167921729048674362) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846315731) (lf 891820484734795844) (lf 16846315731) (lf 16846315731))) (node (node (lf 48932092846089) (lf 89620667170844) (lf 8560262117887677497380) (lf 48932092846089)) (node (lf 94905178124558541550600218) (lf 702645112269930520) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1117015867454570648) (lf 9150548944137946316878) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 8389615725) (lf 738671705165299720) (lf 8389615725) (lf 8389615725))) (node (node (lf 8117288054694580748428) (lf 1135007172595253302) (lf 8560172056890246201400) (lf 8117288054694580748428)) (node (lf 5839052807) (lf 837755296490618908) (lf 5839052807) (lf 5839052807)) (node (lf 778319) (lf 105015977410568) (lf 778319) (lf 778319)) (node (lf 3285391) (lf 945864778902454280) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1677795335) (lf 3342675) (lf 6272631656766815633428) (lf 1677795335)) (node (lf 12550758539) (lf 136352529055856) (lf 12550758539) (lf 12550758539)) (node (lf 130306960629901) (lf 981896874993221684) (lf 130306960629901) (lf 130306960629901)) (node (lf 7315742795) (lf 1044940127917113380) (lf 7315742795) (lf 7315742795))) (node (node (lf 14161191059) (lf 13086654480) (lf 6936723459416915230756) (lf 14161191059)) (node (lf 3557072917) (lf 123151745286160) (lf 3557072917) (lf 3557072917)) (node (lf 6241853525) (lf 123151745450048) (lf 6241853525) (lf 6241853525)) (node (lf 8121147479) (lf 1044943978019749958) (lf 8121147479) (lf 8121147479))) (node (node (lf 7969822190145161576596) (lf 10939170862) (lf 6936777505910978658346) (lf 7969822190145161576596)) (node (lf 68723570860085) (lf 7527091320773662916632) (lf 68723570860085) (lf 68723570860085)) (node (lf 9224371956933029675210) (lf 1008926169741606996) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153060609606910140) (lf 801730896981164040) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1319055) (lf 112161125400640) (lf 8560172059089269456956) (lf 1319055)) (node (lf 860231) (lf 85769423683612) (lf 860231) (lf 860231)) (node (lf 1153045214564941984) (lf 127550328922120) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3293461) (lf 1044956066809085960) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162407) (lf 8117306059743079727116) (lf 77978150488493595035746308)) (node (lf 6510092321) (lf 112161125695564) (lf 8560199085085080240196) (lf 6510092321)) (node (lf 99740291233316286277107722) (lf 8265123215508996046876) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1990819) (lf 972882532268441612) (lf 1990819) (lf 1990819))) (node (node (lf 13624369291) (lf 3228003) (lf 8560054943508725055508) (lf 13624369291)) (node (lf 15906152589) (lf 927827290380009488) (lf 15906152589) (lf 15906152589)) (node (lf 5302231057) (lf 918834384642506806) (lf 5302231057) (lf 5302231057)) (node (lf 13429788193594314358860) (lf 1044940128319766570) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 86321931657349) (lf 13087146000) (lf 8117396144929766834212) (lf 86321931657349)) (node (lf 9076653869361651925142) (lf 119852807913488) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798001593970114710) (lf 963882476215369804) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775456473) (lf 1062964968028889170) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 8043618171440365453450) (lf 4496818228) (lf 7305739413381651562546) (lf 8043618171440365453450)) (node (lf 1564855) (lf 918817894384107544) (lf 1564855) (lf 1564855)) (node (lf 53332555702301) (lf 9298167939321234718810) (lf 53332555702301) (lf 53332555702301)) (node (lf 2056431) (lf 882803388063301640) (lf 2056431) (lf 2056431)))) (node (node (node (lf 872488965) (lf 3359035) (lf 8707691942095406694412) (lf 872488965)) (node (lf 1315106070263537698) (lf 10939662420) (lf 8707908146763358076998) (lf 1315106070263537698)) (node (lf 6241755211) (lf 112157702848558) (lf 6241755211) (lf 6241755211)) (node (lf 15906676933) (lf 882786897200971796) (lf 15906676933) (lf 15906676933))) (node (node (lf 10537246853) (lf 3342709) (lf 8707691946493453205524) (lf 10537246853)) (node (lf 92487031319406406267060242) (lf 100059182432272) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 7584096273) (lf 1008908577555349562) (lf 7584096273) (lf 7584096273)) (node (lf 131407344877774) (lf 972882535221231672) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 14429659287) (lf 1008895936929988632) (lf 8560172045895129923620) (lf 14429659287)) (node (lf 136901614297241) (lf 1135030259721961488) (lf 136901614297241) (lf 136901614297241)) (node (lf 5973385241) (lf 9298167931624653324364) (lf 5973385241) (lf 5973385241)) (node (lf 8255135803) (lf 666609712007053320) (lf 8255135803) (lf 8255135803))) (node (node (lf 121506572230805) (lf 138546787147828) (lf 8560262125584258891826) (lf 121506572230805)) (node (lf 6778691653) (lf 963853890657894424) (lf 6778691653) (lf 6778691653)) (node (lf 123709890863261) (lf 129755190755423) (lf 123709890863261) (lf 123709890863261)) (node (lf 8658034753) (lf 945859281344233480) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 2617319431) (lf 3293509) (lf 8707773006888699510796) (lf 2617319431)) (node (lf 1908903) (lf 119857707090010) (lf 1908903) (lf 1908903)) (node (lf 51132458639373) (lf 1008908577555300404) (lf 51132458639373) (lf 51132458639373)) (node (lf 16577781927) (lf 860285396368900132) (lf 16577781927) (lf 16577781927))) (node (node (lf 2214731789) (lf 3539327) (lf 8560181044298291658772) (lf 2214731789)) (node (lf 29140480991253) (lf 100063074762768) (lf 29140480991253) (lf 29140480991253)) (node (lf 1089988771729391762) (lf 963882476215304256) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8389550133) (lf 945863680263340100) (lf 8389550133) (lf 8389550133))) (node (node (lf 84628054252196339615170568) (lf 927848736091652124) (lf 8707908128071660404772) (lf 84628054252196339615170568)) (node (lf 102816351084699) (lf 819738698689445912) (lf 102816351084699) (lf 102816351084699)) (node (lf 1794139) (lf 9150566958536455831630) (lf 1794139) (lf 1794139)) (node (lf 8389500989) (lf 828743699054886920) (lf 8389500989) (lf 8389500989))) (node (node (lf 8117414157133615890572) (lf 927848738104918074) (lf 7969903268128231079992) (lf 8117414157133615890572)) (node (lf 127008023109831) (lf 1008892084880834588) (lf 127008023109831) (lf 127008023109831)) (node (lf 1827023) (lf 108858027065352) (lf 1827023) (lf 1827023)) (node (lf 3211529) (lf 1062958370958917640) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1138699) (lf 3359067) (lf 7231862348601457147924) (lf 1138699)) (node (lf 1548459) (lf 702645106632753168) (lf 1548459) (lf 1548459)) (node (lf 1062970472097464460) (lf 1008919572671742004) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7181262891) (lf 860280998456541222) (lf 7181262891) (lf 7181262891))) (node (node (lf 14161240211) (lf 107214866432016) (lf 6936741473815424745508) (lf 14161240211)) (node (lf 65424767508531) (lf 927853678659469328) (lf 65424767508531) (lf 65424767508531)) (node (lf 6241820741) (lf 981902372551442496) (lf 6241820741) (lf 6241820741)) (node (lf 7986798647) (lf 945866985240674378) (lf 7986798647) (lf 7986798647))) (node (node (lf 1269787) (lf 10939269166) (lf 7231952432688632627242) (lf 1269787)) (node (lf 68723839311901) (lf 9150404799263056248856) (lf 68723839311901) (lf 68723839311901)) (node (lf 9224371956382669815962) (lf 123152819290196) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153060608667254972) (lf 891802890870751240) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 1269903) (lf 117658683621440) (lf 8117477222917199183932) (lf 1269903)) (node (lf 7047012361) (lf 7896125283639350624284) (lf 7047012361) (lf 7047012361)) (node (lf 942183) (lf 860268902083624972) (lf 942183) (lf 942183)) (node (lf 3424537) (lf 6124985642184786214924) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1335429) (lf 3309867) (lf 6789167508031340363788) (lf 1335429)) (node (lf 123156108116120) (lf 113262784577614) (lf 8560235113882099269700) (lf 123156108116120)) (node (lf 113813212455051) (lf 9150593952646429409308) (lf 113813212455051) (lf 113813212455051)) (node (lf 860261) (lf 1044912086343999500) (lf 860261) (lf 860261))) (node (node (lf 15944059559947) (lf 3211625) (lf 7305712375291212873748) (lf 15944059559947)) (node (lf 61026049810471) (lf 1008892084880637968) (lf 61026049810471) (lf 61026049810471)) (node (lf 7584096335) (lf 1116992771199598646) (lf 7584096335) (lf 7584096335)) (node (lf 139104127590605) (lf 882810542271004722) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 83572884127876) (lf 878287699444989976) (lf 7305757420083579682852) (lf 83572884127876)) (node (lf 35737953558581) (lf 138546787287056) (lf 35737953558581) (lf 35737953558581)) (node (lf 66526426882133) (lf 1117004865827668044) (lf 66526426882133) (lf 66526426882133)) (node (lf 136904835801273) (lf 1044953867785855064) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 33537050976269) (lf 113262784528436) (lf 8707691962986127622194) (lf 33537050976269)) (node (lf 11806492703664705601568) (lf 7896134288639582126104) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 68725718556701) (lf 1135030259722092640) (lf 68725718556701) (lf 68725718556701)) (node (lf 2023647) (lf 846777889042399240) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1409392645) (lf 3522875) (lf 8707709956493916209164) (lf 1409392645)) (node (lf 1351813) (lf 136352529055828) (lf 8707908148962381332554) (lf 1351813)) (node (lf 59928551710789) (lf 138546787516462) (lf 59928551710789) (lf 59928551710789)) (node (lf 7047274567) (lf 945860935041040404) (lf 7047274567) (lf 7047274567))) (node (node (lf 1171471) (lf 3506553) (lf 7748479269057321205780) (lf 1171471)) (node (lf 837769598262853778) (lf 113254932578320) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 50033618214931) (lf 9298077849736501100602) (lf 50033618214931) (lf 50033618214931)) (node (lf 1990771) (lf 1044957721445335096) (lf 1990771) (lf 1990771))) (node (node (lf 14429642887) (lf 1116982327987077144) (lf 8560181053094384680996) (lf 14429642887)) (node (lf 33539064487979) (lf 702645108243398680) (lf 33539064487979) (lf 33539064487979)) (node (lf 66526963769369) (lf 963883575726997582) (lf 66526963769369) (lf 66526963769369)) (node (lf 16980598971) (lf 882782497342062600) (lf 16980598971) (lf 16980598971))) (node (node (lf 103914654638229) (lf 107214598045750) (lf 7969840217733447778360) (lf 103914654638229)) (node (lf 125907840311429) (lf 9298140881439586730008) (lf 125907840311429) (lf 125907840311429)) (node (lf 1008927827197264028) (lf 81370235961352) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 17249050873) (lf 1062952873400696840) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4765048839) (lf 3244363) (lf 8707809035685718540300) (lf 4765048839)) (node (lf 1908921) (lf 1135026965952036954) (lf 1908921) (lf 1908921)) (node (lf 130305886871749) (lf 5637668916) (lf 130305886871749) (lf 130305886871749)) (node (lf 8121098345) (lf 882810541331480612) (lf 8121098345) (lf 8121098345))) (node (node (lf 5570207763) (lf 10939662403) (lf 8560235087493820203028) (lf 5570207763)) (node (lf 33538930286613) (lf 102260219002896) (lf 33538930286613) (lf 33538930286613)) (node (lf 5973385299) (lf 1135019264605519936) (lf 5973385299) (lf 5973385299)) (node (lf 8120868917) (lf 1044942872669577284) (lf 8120868917) (lf 8120868917))) (node (node (lf 119307280507029) (lf 981891931620196380) (lf 6936804525309719674918) (lf 119307280507029)) (node (lf 9224227824150620029082) (lf 927825091356950552) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 104576584825608357357895706) (lf 9298167932724164952142) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067180253) (lf 909808493555515400) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 778273) (lf 981891933633462330) (lf 8707836081472738623544) (lf 778273)) (node (lf 1035941177349128326) (lf 7527109337371195686940) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 106390194929471084095537184) (lf 115461539381256) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3195149) (lf 1062960569982205960) (lf 3195149) (lf 3195149)))) (node (node (node (lf 5033271307) (lf 3539291) (lf 8117306064141126238228) (lf 5033271307)) (node (lf 11476967565) (lf 918817891967762448) (lf 11476967565) (lf 11476967565)) (node (lf 131405532717255) (lf 7516880948) (lf 131405532717255) (lf 131405532717255)) (node (lf 15906726059) (lf 846767995786592294) (lf 15906726059) (lf 15906726059))) (node (node (lf 46731190509587) (lf 112163272884240) (lf 7231925407792333471780) (lf 46731190509587)) (node (lf 65424633258023) (lf 1008918473160097808) (lf 65424633258023) (lf 65424633258023)) (node (lf 48934106587207) (lf 1117015860944044096) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712130775) (lf 990902975072010314) (lf 16712130775) (lf 16712130775))) (node (node (lf 6107127827) (lf 119857706909742) (lf 8560118005998136262698) (lf 6107127827)) (node (lf 11658900734477227950108) (lf 918817891968090136) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 68725987057755) (lf 138546787516500) (lf 68725987057755) (lf 68725987057755)) (node (lf 1007735) (lf 990882084149297160) (lf 1007735) (lf 1007735))) (node (node (lf 1564823) (lf 13087146048) (lf 8707809062073997606972) (lf 1564823)) (node (lf 7047159877) (lf 9298077833243826683932) (lf 7047159877) (lf 7047159877)) (node (lf 1925349) (lf 860280996711710732) (lf 1925349) (lf 1925349)) (node (lf 3490077) (lf 7453151215494289850380) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 155653) (lf 3522847) (lf 8707529812508821061644) (lf 155653)) (node (lf 4362346525) (lf 927853686511222860) (lf 8707908141265799938108) (lf 4362346525)) (node (lf 860169) (lf 981870486714220572) (lf 860169) (lf 860169)) (node (lf 1990887) (lf 882782499154460684) (lf 1990887) (lf 1990887))) (node (node (lf 9597722763) (lf 3375457) (lf 7748380189865518874644) (lf 9597722763)) (node (lf 1351821) (lf 83570400100368) (lf 1351821) (lf 1351821)) (node (lf 999912930287337614) (lf 119854284357684) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 15772246187) (lf 1044957720237375526) (lf 15772246187) (lf 15772246187))) (node (node (lf 83417800140907063963435012) (lf 117658683621392) (lf 8560090981101837107236) (lf 83417800140907063963435012)) (node (lf 93696104730989123407757334) (lf 963883575726948368) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441748119) (lf 927853679062138956) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577781943) (lf 972892981051457618) (lf 16577781943) (lf 16577781943))) (node (node (lf 12550643867) (lf 136350381572142) (lf 8560172049193664806954) (lf 12550643867)) (node (lf 138551150198940) (lf 83570400428056) (lf 138551150198940) (lf 138551150198940)) (node (lf 68725718605901) (lf 9298140915524447191126) (lf 68725718605901) (lf 68725718605901)) (node (lf 115457138689183988937637950) (lf 846770192460890120) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1204363) (lf 3162419) (lf 8707664920497642422284) (lf 1204363)) (node (lf 417827) (lf 1117005970372755534) (lf 8560280149878373056580) (lf 417827)) (node (lf 8634058124478226456770) (lf 102258474123310) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7315693605) (lf 860278798225293332) (lf 7315693605) (lf 7315693605))) (node (node (lf 9887797105876965343236) (lf 3342701) (lf 7231952420594004721684) (lf 9887797105876965343236)) (node (lf 32439284441139) (lf 4295344144) (lf 32439284441139) (lf 32439284441139)) (node (lf 630801) (lf 100063075008566) (lf 630801) (lf 630801)) (node (lf 1957999) (lf 1044940128856637490) (lf 1957999) (lf 1957999))) (node (node (lf 3691192343) (lf 107212584779800) (lf 8560136017098110894116) (lf 3691192343)) (node (lf 66524279136281) (lf 1135024762163740688) (lf 66524279136281) (lf 66524279136281)) (node (lf 8120901719) (lf 9150548943038434689100) (lf 8120901719) (lf 8120901719)) (node (lf 9445854497302006923448) (lf 1044956066809110620) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 85837127537679366701088780) (lf 119859854393396) (lf 8707709977384637136946) (lf 85837127537679366701088780)) (node (lf 680003) (lf 981868287690965016) (lf 680003) (lf 680003)) (node (lf 123709890977997) (lf 105014501302310) (lf 123709890977997) (lf 123709890977997)) (node (lf 2105473) (lf 972878680487821320) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4630814725) (lf 3440961) (lf 8117450174931155845132) (lf 4630814725)) (node (lf 56628540137479) (lf 117658683834454) (lf 8707854110164899299410) (lf 56628540137479)) (node (lf 6241755205) (lf 1008906378532012084) (lf 6241755205) (lf 6241755205)) (node (lf 16040927463) (lf 1044940126843371540) (lf 16040927463) (lf 16040927463))) (node (node (lf 3154239495) (lf 3416479) (lf 7305793440084505690132) (lf 3154239495)) (node (lf 33538930286643) (lf 7516618768) (lf 33538930286643) (lf 33538930286643)) (node (lf 102158438020456222074355730) (lf 9150566947541339553850) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7718199347) (lf 972882535489667132) (lf 7718199347) (lf 7718199347))) (node (node (lf 48929945329673) (lf 107212853116956) (lf 8560235096289913225252) (lf 48929945329673)) (node (lf 67623924883483) (lf 702645110390882328) (lf 67623924883483) (lf 67623924883483)) (node (lf 136904298930329) (lf 1135020364117213262) (lf 136904298930329) (lf 136904298930329)) (node (lf 16846119099) (lf 990868890009567240) (lf 16846119099) (lf 16846119099))) (node (node (lf 121508719730837) (lf 100066497790006) (lf 7748515317645549535288) (lf 121508719730837)) (node (lf 1026932878448541828) (lf 1134990677303492632) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 794719) (lf 105014769303560) (lf 794719) (lf 794719)) (node (lf 3187075) (lf 990899676335603720) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13356032135) (lf 3227987) (lf 8707854071681992327180) (lf 13356032135)) (node (lf 10994520702000933650442) (lf 1135030262339436640) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 130306960629957) (lf 138546787123252) (lf 130306960629957) (lf 130306960629957)) (node (lf 1925227) (lf 972882533879054372) (lf 1925227) (lf 1925227))) (node (node (lf 10134659219) (lf 107212852920336) (lf 8560280123490093989908) (lf 10134659219)) (node (lf 33538661720085) (lf 112155286831120) (lf 33538661720085) (lf 33538661720085)) (node (lf 46734814781461) (lf 1135020364117164096) (lf 46734814781461) (lf 46734814781461)) (node (lf 13724918085474065219636) (lf 945864779774967878) (lf 13724918085474065219636) (lf 13724918085474065219636))) (node (node (lf 119309428072601) (lf 1116982328255512604) (lf 7453367402570055188518) (lf 119309428072601)) (node (lf 35738222026781) (lf 83570400329752) (lf 35738222026781) (lf 35738222026781)) (node (lf 138003542139083) (lf 117655261069396) (lf 138003542139083) (lf 138003542139083)) (node (lf 141304224522429) (lf 1062930883167813640) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 86441664369572614215221262) (lf 1135009371618508858) (lf 7748515319844572790844) (lf 86441664369572614215221262)) (node (lf 7047012421) (lf 918820090991345692) (lf 7047012421) (lf 7047012421)) (node (lf 1153045214564942040) (lf 120959097602056) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3490065) (lf 990910671452045320) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 155659) (lf 3260709) (lf 7231862344203410636812) (lf 155659)) (node (lf 6509830169) (lf 981896882039767116) (lf 8560181070686570725444) (lf 6509830169)) (node (lf 99740291233317385855918146) (lf 1134992876326518812) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1925315) (lf 909804096918732812) (lf 1925315) (lf 1925315))) (node (node (lf 11476787339) (lf 3514795) (lf 7231889370199221420052) (lf 11476787339)) (node (lf 1941645) (lf 837755296490422288) (lf 1941645) (lf 1941645)) (node (lf 647245) (lf 136347495825460) (lf 647245) (lf 647245)) (node (lf 13429734148749317144652) (lf 882798991828877354) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 83418980840616371454885892) (lf 123156241842192) (lf 7305739405685070168100) (lf 83418980840616371454885892)) (node (lf 100617327796375) (lf 1117005965339246608) (lf 100617327796375) (lf 100617327796375)) (node (lf 8191327264458147414166) (lf 927853680941187148) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121032761) (lf 1044950569250971730) (lf 8121032761) (lf 8121032761))) (node (node (lf 12550627467) (lf 102265520603188) (lf 8560280135584721895466) (lf 12550627467)) (node (lf 516151) (lf 7896125281440327368728) (lf 516151) (lf 516151)) (node (lf 68725987057749) (lf 1117010363386036310) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105567) (lf 1044928579017981960) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1597587) (lf 3424567) (lf 7969822179145682452492) (lf 1597587)) (node (lf 1466531) (lf 119859854393428) (lf 8560235114981610897478) (lf 1466531)) (node (lf 8634058124478159274122) (lf 138546787024942) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906709733) (lf 860288693830090772) (lf 15906709733) (lf 15906709733))) (node (node (lf 10537246859) (lf 3178869) (lf 7969822183543728963604) (lf 10537246859)) (node (lf 92487031319406406334308386) (lf 7516569616) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 925793) (lf 1116992771199991862) (lf 925793) (lf 925793)) (node (lf 7449731119) (lf 846777891391242296) (lf 7449731119) (lf 7449731119))) (node (node (lf 10268893331) (lf 107212584943640) (lf 7748515306650433257508) (lf 10268893331)) (node (lf 66524816023577) (lf 1135026961187029008) (lf 66524816023577) (lf 66524816023577)) (node (lf 66526963769429) (lf 9298140910026889052236) (lf 66526963769429) (lf 66526963769429)) (node (lf 8389615675) (lf 1062977068226936936) (lf 8389615675) (lf 8389615675))) (node (node (lf 85837127663781805736230924) (lf 7516741684) (lf 8560181060790966075442) (lf 85837127663781805736230924)) (node (lf 1728707) (lf 1134990677303263256) (lf 1728707) (lf 1728707)) (node (lf 121510733389981) (lf 120959097626716) (lf 121510733389981) (lf 121510733389981)) (node (lf 8658067521) (lf 882808885621522440) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13221666949) (lf 3178821) (lf 7969903243938975268876) (lf 13221666949)) (node (lf 1035927981061849222) (lf 1135024764781297750) (lf 8707908158857985982556) (lf 1035927981061849222)) (node (lf 6241755149) (lf 102258876825652) (lf 6241755149) (lf 6241755149)) (node (lf 16040911047) (lf 1062930883168428052) (lf 16040911047) (lf 16040911047))) (node (node (lf 13892706439) (lf 3408255) (lf 8117450179329202356244) (lf 13892706439)) (node (lf 33538661834789) (lf 100061195714576) (lf 33538661834789) (lf 33538661834789)) (node (lf 133605361344659) (lf 1135009369001164858) (lf 133605361344659) (lf 133605361344659)) (node (lf 16846315699) (lf 909834889686761540) (lf 16846315699) (lf 16846315699))) (node (node (lf 84626873552489231146975240) (lf 918823944650850332) (lf 8707836070477622345764) (lf 84626873552489231146975240)) (node (lf 103916399648939) (lf 9297861658262689251352) (lf 103916399648939) (lf 103916399648939)) (node (lf 136354006220952) (lf 9298122896727891165262) (lf 136354006220952) (lf 136354006220952)) (node (lf 8658067565) (lf 747678904554258440) (lf 8658067565) (lf 8658067565))) (node (node (lf 8117414157133615939732) (lf 102265520652346) (lf 8707746009480191049784) (lf 8117414157133615939732)) (node (lf 47834057990151) (lf 85766202359836) (lf 47834057990151) (lf 47834057990151)) (node (lf 1843423) (lf 107764957872136) (lf 1843423) (lf 1843423)) (node (lf 3293443) (lf 972886377069330440) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1677795333) (lf 3408215) (lf 6567779561946705330196) (lf 1677795333)) (node (lf 15772115115) (lf 138549404860528) (lf 15772115115) (lf 15772115115)) (node (lf 1062970472097464516) (lf 1008918473160097844) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7315742763) (lf 1044925280483532836) (lf 7315742763) (lf 7315742763))) (node (node (lf 12013723795) (lf 100066497314832) (lf 7305658340891777351716) (lf 12013723795)) (node (lf 93089501971846011145191444) (lf 7516717072) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5973385285) (lf 7516880960) (lf 5973385285) (lf 5973385285)) (node (lf 8121147447) (lf 1044943972181205062) (lf 8121147447) (lf 8121147447))) (node (node (lf 972878684850667668) (lf 13086654510) (lf 7969795174040592597034) (lf 972878684850667668)) (node (lf 68723570860061) (lf 819738700702728216) (lf 68723570860061) (lf 68723570860061)) (node (lf 8191345281055680184474) (lf 119854284357716) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153060609606779068) (lf 828752495148040200) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1564833) (lf 112163272884288) (lf 8707746011679214305340) (lf 1564833)) (node (lf 581641) (lf 1116978477548437532) (lf 581641) (lf 581641)) (node (lf 1153045214564909216) (lf 127558314950664) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3326229) (lf 1062970465587003400) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1106053) (lf 3211559) (lf 8560027917512914272268) (lf 1106053)) (node (lf 10805813401) (lf 112163273179212) (lf 8707773037675025088580) (lf 10805813401)) (node (lf 99740291233317385788735498) (lf 981870488190664732) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8929278100447367282850) (lf 990896930777956364) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13624500363) (lf 3260771) (lf 6789203541226405904404) (lf 13624500363)) (node (lf 15906349197) (lf 85767544340496) (lf 15906349197) (lf 15906349197)) (node (lf 794703) (lf 100061195796534) (lf 794703) (lf 794703)) (node (lf 139104127639757) (lf 1044957720505810986) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 702645114753925252) (lf 136350381572112) (lf 8560118002699601379364) (lf 702645114753925252)) (node (lf 9076653869361651826838) (lf 123151745450000) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777753) (lf 981896874993287244) (lf 1777753) (lf 1777753)) (node (lf 136905775325369) (lf 990910678095855704) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1286173) (lf 13086752820) (lf 7969822200036403380274) (lf 1286173)) (node (lf 11806208975238779568160) (lf 9150503878454858579992) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 68725987057693) (lf 1117012562409291866) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056415) (lf 891810587452260360) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1409359877) (lf 3391803) (lf 7231970430594467725324) (lf 1409359877)) (node (lf 1315106069256880132) (lf 7516880963) (lf 8117513259410799607882) (lf 1315106069256880132)) (node (lf 7315497035) (lf 7516880942) (lf 7315497035) (lf 7315497035)) (node (lf 15369543845) (lf 891794096455729172) (lf 15369543845) (lf 15369543845))) (node (node (lf 112710479093893) (lf 3252619) (lf 7231970434992514236436) (lf 112710479093893)) (node (lf 102816619585683) (lf 102258474123280) (lf 102816619585683) (lf 102816619585683)) (node (lf 1728595) (lf 102262098100282) (lf 1728595) (lf 1728595)) (node (lf 70926084186217) (lf 1004421476508172344) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 12282159251) (lf 1008913529116033048) (lf 8707745998485074772004) (lf 12282159251)) (node (lf 16711622809) (lf 136347495825424) (lf 16711622809) (lf 16711622809)) (node (lf 66526426865689) (lf 1117004865827897420) (lf 66526426865689) (lf 66526426865689)) (node (lf 16980599027) (lf 738667307118723080) (lf 16980599027) (lf 16980599027))) (node (node (lf 121506572230797) (lf 138551552344116) (lf 8707836078174203740210) (lf 121506572230797)) (node (lf 5704818693) (lf 9150548914451132366872) (lf 5704818693) (lf 5704818693)) (node (lf 139103322218653) (lf 105012755791880) (lf 139103322218653) (lf 139103322218653)) (node (lf 8657969249) (lf 972880879511109640) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4764803079) (lf 3342661) (lf 7969939272735994298380) (lf 4764803079)) (node (lf 1515685) (lf 119859854573658) (lf 1515685) (lf 1515685)) (node (lf 59928551661581) (lf 102262098051124) (lf 59928551661581) (lf 59928551661581)) (node (lf 15503777959) (lf 860288694903832612) (lf 15503777959) (lf 15503777959))) (node (node (lf 10035172900632860393480) (lf 10939293712) (lf 8560199058696801173524) (lf 10035172900632860393480)) (node (lf 3557187621) (lf 1116992771199516688) (lf 3557187621) (lf 3557187621)) (node (lf 1089990970752647314) (lf 1008918473160097856) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8389599317) (lf 972885278027612228) (lf 8389599317) (lf 8389599317))) (node (node (lf 84628054252200188107210760) (lf 107212853379100) (lf 6936741474914936373286) (lf 84628054252200188107210760)) (node (lf 138001260109995) (lf 837753097467363352) (lf 138001260109995) (lf 138001260109995)) (node (lf 51133398278219) (lf 9298140911126400680014) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389369917) (lf 846758097832804360) (lf 8389369917) (lf 8389369917))) (node (node (lf 270363) (lf 963872585778118714) (lf 7969939296925250109496) (lf 270363)) (node (lf 118211393151111) (lf 85769423585308) (lf 118211393151111) (lf 118211393151111)) (node (lf 1843297) (lf 122608834625544) (lf 1843297) (lf 1843297)) (node (lf 3227913) (lf 945866977925742600) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1006739467) (lf 3391835) (lf 7305649324896429572116) (lf 1006739467)) (node (lf 1400973) (lf 83566373568528) (lf 1400973) (lf 1400973)) (node (lf 1062970472097415308) (lf 113257214492724) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16040960235) (lf 860285396503117862) (lf 16040960235) (lf 16040960235))) (node (node (lf 14161436819) (lf 10939269136) (lf 7453250307880231714852) (lf 14161436819)) (node (lf 31339772698647) (lf 112155823800336) (lf 31339772698647) (lf 31339772698647)) (node (lf 6241820693) (lf 1008923970718318656) (lf 6241820693) (lf 6241820693)) (node (lf 7986667575) (lf 945866978798223434) (lf 7986667575) (lf 7986667575))) (node (node (lf 3959660571) (lf 112161125400622) (lf 7453313361573549899818) (lf 3959660571)) (node (lf 68723570810909) (lf 837753097870065688) (lf 68723570810909) (lf 68723570810909)) (node (lf 1810525) (lf 1117015860944044116) (lf 1810525) (lf 1810525)) (node (lf 1056891) (lf 909817289648668680) (lf 1056891) (lf 1056891))) (node (node (lf 1564827) (lf 123156241842240) (lf 8560199080687033729084) (lf 1564827)) (node (lf 729157) (lf 8043699236229295472668) (lf 729157) (lf 729157)) (node (lf 942187) (lf 666609717040283660) (lf 942187) (lf 942187)) (node (lf 3490073) (lf 6789068428839538032652) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1597573) (lf 3326251) (lf 6789203536828359393292) (lf 1597573)) (node (lf 1335331) (lf 1008919577168183374) (lf 8707809066472044118084) (lf 1335331)) (node (lf 129207314784459) (lf 9298167905236374257692) (lf 129207314784459) (lf 129207314784459)) (node (lf 7047258181) (lf 1044957718492545036) (lf 7047258181) (lf 7047258181))) (node (node (lf 15944059559941) (lf 3178861) (lf 7969795161945964691476) (lf 15944059559941)) (node (lf 11142112669538808283150) (lf 85769423388688) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 6510206993) (lf 7896125297933001785398) (lf 6510206993) (lf 6510206993)) (node (lf 16980484325) (lf 882803389875388466) (lf 16980484325) (lf 16980484325))) (node (node (lf 85771907383428) (lf 89620398587928) (lf 7453331372673524531236) (lf 85771907383428)) (node (lf 31339772813337) (lf 981902372551442448) (lf 31339772813337) (lf 31339772813337)) (node (lf 48934106603545) (lf 1135019264605585484) (lf 48934106603545) (lf 48934106603545)) (node (lf 1153058410315186392) (lf 1044957723592818776) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 51129237020685) (lf 13086916660) (lf 7231970451485188653106) (lf 51129237020685)) (node (lf 11806492703664705568800) (lf 8043708241229526974488) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 68725718491165) (lf 9298276029010826690656) (lf 68725718491165) (lf 68725718491165)) (node (lf 2023615) (lf 882806686598234120) (lf 2023615) (lf 2023615)))) (node (node (node (lf 2483134469) (lf 3277117) (lf 7305793435686459179020) (lf 2483134469)) (node (lf 1368103) (lf 138551552344148) (lf 8117540285406610391122) (lf 1368103)) (node (lf 42336231399437) (lf 837769590141796404) (lf 42336231399437) (lf 42336231399437)) (node (lf 7047274535) (lf 945837291984273428) (lf 7047274535) (lf 7047274535))) (node (node (lf 3154255887) (lf 3539321) (lf 7969840197942238478356) (lf 3154255887)) (node (lf 1089973376620322978) (lf 5637570576) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 102158438020456222141603906) (lf 1008908577555513402) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 942163) (lf 1062954527768805432) (lf 942163) (lf 942163))) (node (node (lf 14429905047) (lf 1116999920173121560) (lf 8117477209723059650596) (lf 14429905047)) (node (lf 67624059232307) (lf 6862891440528599253016) (lf 67624059232307) (lf 67624059232307)) (node (lf 8120901657) (lf 981897974504915022) (lf 8120901657) (lf 8120901657)) (node (lf 16846315739) (lf 891789696731021320) (lf 16846315739) (lf 16846315739))) (node (node (lf 121506840682645) (lf 107214598209590) (lf 8117414170323392626744) (lf 121506840682645)) (node (lf 125358017388738) (lf 1008889886931681304) (lf 125358017388738) (lf 125358017388738)) (node (lf 1135030266232520860) (lf 105014366601224) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17249050849) (lf 891820483057057800) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 11208351879) (lf 3260747) (lf 8117540246923703418892) (lf 11208351879)) (node (lf 127555698213028) (lf 123156241973344) (lf 127555698213028) (lf 127555698213028)) (node (lf 112713566560397) (lf 119852807749684) (lf 112713566560397) (lf 112713566560397)) (node (lf 13282196226605860044900) (lf 882795693293994020) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 3422740499) (lf 89620398407696) (lf 8707809040083765051412) (lf 3422740499)) (node (lf 4094107701) (lf 981886979388424208) (lf 4094107701) (lf 4094107701)) (node (lf 48933972369429) (lf 113255335444544) (lf 48933972369429) (lf 48933972369429)) (node (lf 8389435445) (lf 1044957722250641476) (lf 8389435445) (lf 8389435445))) (node (node (lf 119309428007063) (lf 1008895937198424092) (lf 7231970444888118886438) (lf 119309428007063)) (node (lf 9224227824150619963546) (lf 83568521281560) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 104576584825607806998102042) (lf 1117005965339525198) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 139105067180221) (lf 945837291111350280) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 221207) (lf 1008908582051905594) (lf 8560280143281303289912) (lf 221207)) (node (lf 1035945575395639430) (lf 8264979100320919928860) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 141302345474265) (lf 115455096930312) (lf 141302345474265) (lf 141302345474265)) (node (lf 3244301) (lf 972892974139195400) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2885804043) (lf 3244381) (lf 8560027921910960783380) (lf 2885804043)) (node (lf 12684976269) (lf 83568521052176) (lf 12684976269) (lf 12684976269)) (node (lf 113813078204559) (lf 138546787287092) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040943819) (lf 882810541465698342) (lf 16040943819) (lf 16040943819))) (node (node (lf 29139004497941) (lf 113260637044752) (lf 7305712384087305895972) (lf 29139004497941)) (node (lf 65424633258007) (lf 112157702848528) (lf 65424633258007) (lf 65424633258007)) (node (lf 103367511432038939215151126) (lf 1135030259721961536) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130743) (lf 1044946177043005514) (lf 16712130743) (lf 16712130743))) (node (node (lf 3959644171) (lf 123156241842222) (lf 7453331375972059414570) (lf 3959644171)) (node (lf 12685107357) (lf 927825091357048856) (lf 12685107357) (lf 12685107357)) (node (lf 53332555816989) (lf 1135043453861691476) (lf 53332555816989) (lf 53332555816989)) (node (lf 1007727) (lf 1044925280483049480) (lf 1007727) (lf 1007727))) (node (node (lf 1564815) (lf 136350381572160) (lf 8117540273311982485564) (lf 1564815)) (node (lf 5973254153) (lf 7896134290838605381660) (lf 5973254153) (lf 5973254153)) (node (lf 1990885) (lf 860285394758287372) (lf 1990885) (lf 1990885)) (node (lf 3522845) (lf 7748299120674179547148) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 90119) (lf 3178789) (lf 6567779557548658819084) (lf 90119)) (node (lf 6509830173) (lf 112163272949836) (lf 7748524331441874059332) (lf 6509830173)) (node (lf 7047159817) (lf 1008892084881096732) (lf 7047159817) (lf 7047159817)) (node (lf 1892547) (lf 891817738975625228) (lf 1892547) (lf 1892547))) (node (node (lf 10403029131) (lf 3408225) (lf 6567806583544469602324) (lf 10403029131)) (node (lf 1941669) (lf 1116976278524854288) (lf 1941669) (lf 1941669)) (node (lf 1071978770998050958) (lf 1135026961187029044) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1941613) (lf 1062954526560845862) (lf 1941613) (lf 1941613))) (node (node (lf 83418980732527781374738436) (lf 117660831105040) (lf 8707664933691781955620) (lf 83418980732527781374738436)) (node (lf 101717107957927) (lf 981897974504865808) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804250415303) (lf 7896134317226884448332) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577650871) (lf 972892974609006674) (lf 16577650871) (lf 16577650871))) (node (node (lf 14698127515) (lf 138549404860462) (lf 8560181056392919564330) (lf 14698127515)) (node (lf 1564735) (lf 1116976278525181976) (lf 1564735) (lf 1564735)) (node (lf 51133398229021) (lf 1008923971792142422) (lf 51133398229021) (lf 51133398229021)) (node (lf 2105595) (lf 882798990016725000) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1335435) (lf 3195187) (lf 6936804511016068513804) (lf 1335435)) (node (lf 1351843) (lf 1135020368882270286) (lf 8707854102468317904964) (lf 1351843)) (node (lf 8043708269824413548682) (lf 4295393326) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 827461) (lf 860280997248581652) (lf 827461) (lf 827461))) (node (node (lf 9887797112474236461066) (lf 3285391) (lf 7305739396888977145876) (lf 9887797112474236461066)) (node (lf 32439284424723) (lf 5637521424) (lf 32439284424723) (lf 32439284424723)) (node (lf 7584096333) (lf 1116992771199762486) (lf 7584096333) (lf 7584096333)) (node (lf 7584211023) (lf 1044957721042681906) (lf 7584211023) (lf 7584211023))) (node (node (lf 5838675991) (lf 918823944382414872) (lf 8707709969688055742500) (lf 5838675991)) (node (lf 35737953542169) (lf 1008926169741606928) (lf 35737953542169) (lf 35737953542169)) (node (lf 5973401625) (lf 9298122895628379537484) (lf 5973401625) (lf 5973401625)) (node (lf 1153058409375531192) (lf 1044957723861254236) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 85837127663781805736280084) (lf 123156241842228) (lf 7305793456577180106802) (lf 85837127663781805736280084)) (node (lf 1614019) (lf 1008889885857841176) (lf 1614019) (lf 1614019)) (node (lf 139103322218715) (lf 107764958093380) (lf 139103322218715) (lf 139103322218715)) (node (lf 8658067577) (lf 990893079265738760) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 10000375941) (lf 3506497) (lf 8560172032700990390284) (lf 10000375941)) (node (lf 10847144912192639614982) (lf 117660831318102) (lf 8707908153360427843666) (lf 10847144912192639614982)) (node (lf 7315497029) (lf 100063074762804) (lf 7315497029) (lf 7315497029)) (node (lf 16577798375) (lf 1044916484390510612) (lf 16577798375) (lf 16577798375))) (node (node (lf 5301723143) (lf 3539325) (lf 7453367392674450538516) (lf 5301723143)) (node (lf 31339638579237) (lf 136347495333904) (lf 31339638579237) (lf 31339638579237)) (node (lf 133605361377491) (lf 9298140900131284402234) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880275) (lf 1044938474623066172) (lf 16577880275) (lf 16577880275))) (node (node (lf 48932092846101) (lf 878301993364799516) (lf 8707809048879858073636) (lf 48932092846101)) (node (lf 94902964506261946789871642) (lf 8043483061248158040088) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 136354476007638) (lf 8265105228598277226574) (lf 136354476007638) (lf 136354476007638)) (node (lf 9298289549712696230074) (lf 1044912086343319560) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 121508719730829) (lf 107214598438966) (lf 7969876246530466807864) (lf 121508719730829)) (node (lf 5839118407) (lf 85769423536156) (lf 5839118407) (lf 5839118407)) (node (lf 778331) (lf 105015306240008) (lf 778331) (lf 778331)) (node (lf 3219847) (lf 1044942872669356040) (lf 3219847) (lf 3219847)))) (node (node (node (lf 891803995751956615) (lf 3277139) (lf 8707908114877520871436) (lf 891803995751956615)) (node (lf 10994736874783047434250) (lf 1135030264486920288) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 121509793800333) (lf 112155823800372) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449976939) (lf 972867685841567780) (lf 7449976939) (lf 7449976939))) (node (node (lf 10403094675) (lf 10939121680) (lf 8707854076080038838292) (lf 10403094675)) (node (lf 4094074917) (lf 5637668880) (lf 4094074917) (lf 4094074917)) (node (lf 5704933397) (lf 117653516222528) (lf 5704933397) (lf 5704933397)) (node (lf 13724936099872574701620) (lf 972886377539240006) (lf 13724936099872574701620) (lf 13724936099872574701620))) (node (node (lf 828750302635278484) (lf 1116999920441557020) (lf 7748515307749944885286) (lf 828750302635278484)) (node (lf 68723839311931) (lf 1116976278525083672) (lf 68723839311931) (lf 68723839311931)) (node (lf 121510733373595) (lf 1117010363385823316) (lf 121510733373595) (lf 121510733373595)) (node (lf 139104127525053) (lf 747687700647411720) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1319067) (lf 1135009369000796218) (lf 7969876248729490063420) (lf 1319067)) (node (lf 4765294601) (lf 85767544635420) (lf 4765294601) (lf 4765294601)) (node (lf 1013431976714764448) (lf 120952655151112) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3178773) (lf 1044953867785797640) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 286739) (lf 3309861) (lf 7453223273088327909388) (lf 286739)) (node (lf 4362346513) (lf 1008918477656555596) (lf 8707755023276515573828) (lf 4362346513)) (node (lf 99739700883462732043010058) (lf 8043744272225569259548) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1925283) (lf 945860934504169484) (lf 1925283) (lf 1925283))) (node (node (lf 13624270987) (lf 3162467) (lf 7969759133148945661972) (lf 13624270987)) (node (lf 12684927117) (lf 85766202163216) (lf 12684927117) (lf 12684927117)) (node (lf 6510207053) (lf 138546787516468) (lf 6510207053) (lf 6510207053)) (node (lf 13429788193594314408012) (lf 945860936517435434) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 83418980840616371656237060) (lf 123158389325840) (lf 7453313358275015016484) (lf 83418980840616371656237060)) (node (lf 7010591510958326464662) (lf 1135020364117164048) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061571222) (lf 9150512914241415659596) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8120901689) (lf 1044957723190165586) (lf 8120901689) (lf 8120901689))) (node (node (lf 14698111115) (lf 102259078152244) (lf 6936804531906789441586) (lf 14698111115)) (node (lf 516143) (lf 8043699234030272217112) (lf 516143) (lf 516143)) (node (lf 53332555767837) (lf 1135024762163953750) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105535) (lf 828760191729549320) (lf 2105535) (lf 2105535)))) (node (node (node (lf 7158066364012550996100) (lf 3506487) (lf 8117396131735627300876) (lf 7158066364012550996100)) (node (lf 1351717) (lf 123156241842260) (lf 8560262136579375169606) (lf 1351717)) (node (lf 1679437) (lf 1135009369000722478) (lf 1679437) (lf 1679437)) (node (lf 15638241477) (lf 860290892853379092) (lf 15638241477) (lf 15638241477))) (node (node (lf 112710479093899) (lf 3277173) (lf 8117396136133673811988) (lf 112710479093899)) (node (lf 92487031301390908245950482) (lf 136347495284752) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 794641) (lf 918836583665762362) (lf 794641) (lf 794641)) (node (lf 16040943823) (lf 882810542673657912) (lf 16040943823) (lf 16040943823))) (node (node (lf 10268893319) (lf 963859940656201752) (lf 7969876235535350530084) (lf 10268893319)) (node (lf 12416639129) (lf 123152819290128) (lf 12416639129) (lf 12416639129)) (node (lf 53332287332377) (lf 1008918474234003532) (lf 53332287332377) (lf 53332287332377)) (node (lf 8255332411) (lf 1062977062656868447) (lf 8255332411) (lf 8255332411))) (node (node (lf 86322065875085) (lf 13087146036) (lf 8117477217419641045042) (lf 86322065875085)) (node (lf 1613893) (lf 8043744270026546003992) (lf 1613893) (lf 1613893)) (node (lf 139103053766813) (lf 127558314950719) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658034801) (lf 891816085010481160) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13221798021) (lf 3227973) (lf 8117477196528920117260) (lf 13221798021)) (node (lf 1368229) (lf 1135024766928781398) (lf 1368229) (lf 1368229)) (node (lf 7315496973) (lf 918836583665713204) (lf 7315496973) (lf 7315496973)) (node (lf 16040911015) (lf 860278799299035172) (lf 16040911015) (lf 16040911015))) (node (node (lf 113259295359110) (lf 3473791) (lf 8560172037099036901396) (lf 113259295359110)) (node (lf 33538661834773) (lf 981884780365135888) (lf 33538661834773) (lf 33538661834773)) (node (lf 1089990970954113218) (lf 9298276008120105762874) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16309182643) (lf 909834883244310596) (lf 16309182643) (lf 16309182643))) (node (node (lf 84628054144109948558278664) (lf 918841536836894748) (lf 8560280132286187012132) (lf 84628054144109948558278664)) (node (lf 103916399648923) (lf 83566373748760) (lf 103916399648923) (lf 103916399648923)) (node (lf 1117015867454570648) (lf 8265123242996786741326) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 8658067517) (lf 765693303332175880) (lf 8658067517) (lf 8658067517))) (node (node (lf 8117414157133615939724) (lf 918836589504331834) (lf 7969885253729721565240) (lf 8117414157133615939724)) (node (lf 56630687883271) (lf 918820090991247388) (lf 56630687883271) (lf 56630687883271)) (node (lf 1827035) (lf 107758515421192) (lf 1827035) (lf 1827035)) (node (lf 3318163) (lf 990900775847247880) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1677860873) (lf 3424599) (lf 6789140490831622602772) (lf 1677860873)) (node (lf 1053944578863022218) (lf 1135043456478969976) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 990904631520952460) (lf 112157702848564) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7449960491) (lf 1044957720103157796) (lf 7449960491) (lf 7449960491))) (node (node (lf 14161207443) (lf 107214597963792) (lf 6567806592340562624548) (lf 14161207443)) (node (lf 1499191) (lf 136347495432208) (lf 1499191) (lf 1499191)) (node (lf 48933972254741) (lf 136347495596096) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986896983) (lf 1044957722384859206) (lf 7986896983) (lf 7986896983))) (node (node (lf 972878685320454294) (lf 100066497314862) (lf 8560090984400371990570) (lf 972878685320454294)) (node (lf 35738221977629) (lf 8264961083723387158552) (lf 35738221977629) (lf 35738221977629)) (node (lf 9224371956933029675162) (lf 1117012562409111636) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445872513899808129212) (lf 846766893925957640) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1826977) (lf 10939433024) (lf 7969885255928744820796) (lf 1826977)) (node (lf 7047159879) (lf 1134992876326354972) (lf 7047159879) (lf 7047159879)) (node (lf 876645) (lf 129755190755336) (lf 876645) (lf 876645)) (node (lf 3375385) (lf 1062977062656868360) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1138821) (lf 3162411) (lf 8707601870102859120652) (lf 1138821)) (node (lf 15100813469) (lf 1117004870861127756) (lf 7969939303522319876164) (lf 15100813469)) (node (lf 120410416455883) (lf 9298140883638609985564) (lf 120410416455883) (lf 120410416455883)) (node (lf 1876069) (lf 990868890211549196) (lf 1876069) (lf 1876069))) (node (node (lf 7453250302387237781643) (lf 3309923) (lf 6936777493816350752788) (lf 7453250302387237781643)) (node (lf 1062952877562298508) (lf 963856087935844368) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 925775) (lf 1008906378532094006) (lf 925775) (lf 925775)) (node (lf 16980484331) (lf 860290894866645042) (lf 16980484331) (lf 16980484331))) (node (node (lf 702645114753925252) (lf 136352529055760) (lf 8707691955289546227748) (lf 702645114753925252)) (node (lf 9076653868811560468630) (lf 7516880912) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348821) (lf 1008918473160163404) (lf 53332287348821) (lf 53332287348821)) (node (lf 141303956185305) (lf 990910671653404760) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 51129237069845) (lf 112161125400628) (lf 8117396152626348228658) (lf 51129237069845)) (node (lf 11806492703664705601592) (lf 9298077831044803428376) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 68725718556749) (lf 1135026961187209306) (lf 68725718556749) (lf 68725718556749)) (node (lf 2056383) (lf 972875381952888840) (lf 2056383) (lf 2056383)))) (node (node (node (lf 2483101701) (lf 3440955) (lf 8117414146134136815628) (lf 2483101701)) (node (lf 10773348927598900822020) (lf 13087146068) (lf 8707836091368343273546) (lf 10773348927598900822020)) (node (lf 5167996941) (lf 123152819290158) (lf 5167996941) (lf 5167996941)) (node (lf 1062977070777794724) (lf 909832138022010900) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 13758603405) (lf 3424633) (lf 7305757411287486660628) (lf 13758603405)) (node (lf 133603213631667) (lf 4295393296) (lf 133603213631667) (lf 133603213631667)) (node (lf 50033618231379) (lf 1116994970222854202) (lf 50033618231379) (lf 50033618231379)) (node (lf 7584194665) (lf 990893079467360312) (lf 7584194665) (lf 7584194665))) (node (node (lf 14429642899) (lf 89620399128600) (lf 7969885242734605287460) (lf 14429642899)) (node (lf 136351858475160) (lf 138546787516432) (lf 136351858475160) (lf 136351858475160)) (node (lf 8120967257) (lf 1135019264605814860) (lf 8120967257) (lf 8120967257)) (node (lf 16980599019) (lf 828739301008310280) (lf 16980599019) (lf 16980599019))) (node (node (lf 121508719730843) (lf 837769597188259894) (lf 8707908135768241799218) (lf 121508719730843)) (node (lf 55531042086981) (lf 8265123213309972791320) (lf 55531042086981) (lf 55531042086981)) (node (lf 139103053652125) (lf 76972189384712) (lf 139103053652125) (lf 139103053652125)) (node (lf 8657969217) (lf 990895278289027080) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 2617368583) (lf 3162439) (lf 8117513225325939146764) (lf 2617368583)) (node (lf 1908901) (lf 1117012565295038554) (lf 1908901) (lf 1908901)) (node (lf 59929625468941) (lf 1135009369000722484) (lf 59929625468941) (lf 59929625468941)) (node (lf 9076870068535266164902) (lf 860290893927120932) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1204243) (lf 89620667195420) (lf 7969939277134040809492) (lf 1204243)) (node (lf 3557187605) (lf 1135007169977434128) (lf 3557187605) (lf 3557187605)) (node (lf 8929206034056095482002) (lf 112157702848576) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8389599285) (lf 990899676537126980) (lf 8389599285) (lf 8389599285))) (node (node (lf 84628054252200188107194376) (lf 963877533110681628) (lf 6789203551122010554406) (lf 84628054252200188107194376)) (node (lf 7010609527555859234970) (lf 83567179104280) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 67626072694859) (lf 1008919573745631310) (lf 67626072694859) (lf 67626072694859)) (node (lf 68726792364093) (lf 882786895388639240) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 270359) (lf 963877535123947578) (lf 8117513249515194957880) (lf 270359)) (node (lf 1035945575865442498) (lf 1134992876326256668) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 6510321753) (lf 111063492804616) (lf 6510321753) (lf 6510321753)) (node (lf 3293449) (lf 972888576092618760) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1812045835) (lf 3440987) (lf 7748371182666264117268) (lf 1812045835)) (node (lf 1941675) (lf 819738698689216528) (lf 1941675) (lf 1941675)) (node (lf 1695823) (lf 119852807913524) (lf 1695823) (lf 1695823)) (node (lf 16846266603) (lf 860288695038050342) (lf 16846266603) (lf 16846266603))) (node (node (lf 1220629) (lf 13086752784) (lf 6789203550022498926628) (lf 1220629)) (node (lf 65424767508519) (lf 963882476215304208) (lf 65424767508519) (lf 65424767508519)) (node (lf 5704818709) (lf 1135026961187029056) (lf 5704818709) (lf 5704818709)) (node (lf 16712130803) (lf 972888583004946506) (lf 16712130803) (lf 16712130803))) (node (node (lf 6107144219) (lf 10939433006) (lf 7969822195638356869162) (lf 6107144219)) (node (lf 11658630518499585720348) (lf 837753099212242968) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 53332555817045) (lf 1135030259721961556) (lf 53332555817045) (lf 53332555817045)) (node (lf 1056887) (lf 945846087204503560) (lf 1056887) (lf 1056887))) (node (node (lf 1826971) (lf 123158389325888) (lf 8707773033276978577468) (lf 1826971)) (node (lf 860229) (lf 8265060165114212745244) (lf 860229) (lf 860229)) (node (lf 106994141370981130044981282) (lf 860277698176778252) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375389) (lf 6936642381429482881036) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1138823) (lf 3359023) (lf 6936777489418304241676) (lf 1138823)) (node (lf 303139) (lf 1008919579315667022) (lf 8117540277710028996676) (lf 303139)) (node (lf 120410282221707) (lf 1134992876326748188) (lf 120410282221707) (lf 120410282221707)) (node (lf 7047258149) (lf 1062954524816015372) (lf 7047258149) (lf 7047258149))) (node (node (lf 42333143965709) (lf 3244397) (lf 8560090972305744085012) (lf 42333143965709)) (node (lf 11142328850567594852366) (lf 1116978477548142608) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7583948817) (lf 9150503894947532996662) (lf 7583948817) (lf 7583948817)) (node (lf 15906676941) (lf 945860937054306354) (lf 15906676941) (lf 15906676941))) (node (node (lf 85772108734596) (lf 83567380430872) (lf 7748479277853414228004) (lf 85772108734596)) (node (lf 66524279136309) (lf 1008923970718318608) (lf 66524279136309) (lf 66524279136309)) (node (lf 6510288983) (lf 8043744298613848326220) (lf 6510288983) (lf 6510288983)) (node (lf 1153058410315186360) (lf 1062968272133914712) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 51131384569877) (lf 117658683621428) (lf 7969840214434912895026) (lf 51131384569877)) (node (lf 565315) (lf 8265069170114444247064) (lf 565315) (lf 565315)) (node (lf 105181121531399715726983244) (lf 1135043453861691504) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 1958111) (lf 891813885987192840) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4630618117) (lf 3350935) (lf 7453367388276404027404) (lf 4630618117)) (node (lf 30239724199943) (lf 981902379597906006) (lf 8560262143176444936274) (lf 30239724199943)) (node (lf 59929625469003) (lf 100059853537332) (lf 59929625469003) (lf 59929625469003)) (node (lf 7449927719) (lf 972882532805312532) (lf 7449927719) (lf 7449927719))) (node (node (lf 5301739535) (lf 3187075) (lf 8117414150532183326740) (lf 5301739535)) (node (lf 1089971177395601554) (lf 117653515960336) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 102157552558725185994768402) (lf 102262098264122) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 942131) (lf 882810542942093372) (lf 942131) (lf 942131))) (node (node (lf 7896026202252887867526) (lf 1134996726496591896) (lf 8707773020082839044132) (lf 7896026202252887867526)) (node (lf 33539064422427) (lf 702645109048705048) (lf 33539064422427) (lf 33539064422427)) (node (lf 136904298930391) (lf 1008919572671791182) (lf 136904298930391) (lf 136904298930391)) (node (lf 16846315707) (lf 909804095508938760) (lf 16846315707) (lf 16846315707))) (node (node (lf 121508719763613) (lf 963877534855512118) (lf 8560136028093227171896) (lf 121508719763613)) (node (lf 112163408068740) (lf 9150593950447406153752) (lf 112163408068740) (lf 112163408068740)) (node (lf 1135028616763637916) (lf 90166329114632) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 17249018081) (lf 909834881834975240) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13355835527) (lf 3293515) (lf 8560262104693537964044) (lf 13355835527)) (node (lf 1400875) (lf 123158389456992) (lf 1400875) (lf 1400875)) (node (lf 130306960629963) (lf 123151745286196) (lf 130306960629963) (lf 130306960629963)) (node (lf 16712016103) (lf 891817740586237988) (lf 16712016103) (lf 16712016103))) (node (node (lf 3422773267) (lf 107212584452112) (lf 8117540251321749930004) (lf 3422773267)) (node (lf 31339638464533) (lf 1008908577555300368) (lf 31339638464533) (lf 31339638464533)) (node (lf 6241820755) (lf 963883575726948416) (lf 6241820755) (lf 6241820755)) (node (lf 8389304373) (lf 1062957277017636932) (lf 8389304373) (lf 8389304373))) (node (node (lf 101715631349909) (lf 1008913529384468508) (lf 7453331373773036159014) (lf 101715631349909)) (node (lf 9224227823600260169882) (lf 963853888912785432) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 121510733439179) (lf 1135020364117442638) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067049149) (lf 972858889278226440) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 221199) (lf 1008913531397734458) (lf 8707854095871248138296) (lf 221199)) (node (lf 8486466157489704943750) (lf 837755300114546716) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 123709890961569) (lf 118753161895944) (lf 123709890961569) (lf 123709890961569)) (node (lf 3260685) (lf 990907372917112840) (lf 3260685) (lf 3260685)))) (node (node (node (lf 5033287691) (lf 3277149) (lf 8707601874500905631764) (lf 5033287691)) (node (lf 15906349227) (lf 963853888912556048) (lf 15906349227) (lf 15906349227)) (node (lf 131405532717199) (lf 1008923970718318644) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040943787) (lf 945860936248999974) (lf 16040943787) (lf 16040943787))) (node (node (lf 46731190542357) (lf 113262784528400) (lf 7453286336677250744356) (lf 46731190542357)) (node (lf 65424633159703) (lf 1117004865827602448) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215052822) (lf 136347495825472) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577880279) (lf 1044946171204460618) (lf 16577880279) (lf 16577880279))) (node (node (lf 6107389979) (lf 123158389325870) (lf 8117414162626811232298) (lf 6107389979)) (node (lf 16980091067) (lf 83568521379864) (lf 16980091067) (lf 16980091067)) (node (lf 51133398294605) (lf 8265123247394833252438) (lf 51133398294605) (lf 51133398294605)) (node (lf 974959) (lf 1062939679260966920) (lf 974959) (lf 974959))) (node (node (lf 8191210140627507527822) (lf 136352529055808) (lf 8560262131081817030716) (lf 8191210140627507527822)) (node (lf 7046995977) (lf 8043708243428550230044) (lf 7046995977) (lf 7046995977)) (node (lf 1876163) (lf 860288693293219852) (lf 1876163) (lf 1876163)) (node (lf 3359007) (lf 7969660049559096819724) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 155655) (lf 3195173) (lf 6789140486433576091660) (lf 155655)) (node (lf 2214797329) (lf 963882483530252364) (lf 7969885260326791331908) (lf 2214797329)) (node (lf 1663051) (lf 85769423847452) (lf 1663051) (lf 1663051)) (node (lf 1892515) (lf 891789698409218060) (lf 1892515) (lf 1892515))) (node (node (lf 11476770955) (lf 3440993) (lf 6789167512429386874900) (lf 11476770955)) (node (lf 1548429) (lf 1134990677302771728) (lf 1548429) (lf 1548429)) (node (lf 1071978770998018190) (lf 123152819290164) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 68727060930637) (lf 860290894329774122) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 83418980840616371656237074) (lf 119857706909712) (lf 6936804524210208047140) (lf 83418980840616371656237074)) (node (lf 101717107957911) (lf 1008919572671741968) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441649815) (lf 8043708269816829296716) (lf 119311441649815) (lf 119311441649815)) (node (lf 2039929) (lf 990907373118521426) (lf 2039929) (lf 2039929))) (node (node (lf 12550627475) (lf 100066497314868) (lf 8560235099588448108586) (lf 12550627475)) (node (lf 532543) (lf 1134990677303099416) (lf 532543) (lf 532543)) (node (lf 68725718605853) (lf 9150593984532266614870) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105591) (lf 891806189405683720) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1597579) (lf 3326259) (lf 7231952416195958210572) (lf 1597579)) (node (lf 1368227) (lf 117660831105108) (lf 8707908145663846449220) (lf 1368227)) (node (lf 8634004080183119200394) (lf 5637570606) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 827429) (lf 860285395295158292) (lf 827429) (lf 827429))) (node (node (lf 9887797112474035109892) (lf 3482023) (lf 7453313349478921994260) (lf 9887797112474035109892)) (node (lf 63225878470707) (lf 119852807602192) (lf 63225878470707) (lf 63225878470707)) (node (lf 6510190609) (lf 1008906379606097974) (lf 6510190609) (lf 6510190609)) (node (lf 7584210991) (lf 1062954527366152242) (lf 7584210991) (lf 7584210991))) (node (node (lf 3691175955) (lf 918841536568459288) (lf 7305793448880598712356) (lf 3691175955)) (node (lf 66524816023605) (lf 119854284357648) (lf 66524816023605) (lf 66524816023605)) (node (lf 66526426882073) (lf 8265123241897275113548) (lf 66526426882073) (lf 66526426882073)) (node (lf 2056315) (lf 1062970471157170268) (lf 2056315) (lf 2056315))) (node (node (lf 85837127663781805736280076) (lf 123158389325876) (lf 8560172053591711318066) (lf 85837127663781805736280076)) (node (lf 1630403) (lf 83570400591896) (lf 1630403) (lf 1630403)) (node (lf 123709890977949) (lf 115461539487826) (lf 123709890977949) (lf 123709890977949)) (node (lf 8658067569) (lf 1044936275599491080) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13221601413) (lf 3522881) (lf 8707745985290935238668) (lf 13221601413)) (node (lf 12282290311) (lf 1117010366271782998) (lf 8560280160873489334360) (lf 12282290311)) (node (lf 5167947789) (lf 1116992771199516724) (lf 5167947789) (lf 5167947789)) (node (lf 15638257863) (lf 1044957719029415956) (lf 15638257863) (lf 15638257863))) (node (node (lf 5301985295) (lf 3359103) (lf 7748515297854340235284) (lf 5301985295)) (node (lf 31339638579221) (lf 138546787024912) (lf 31339638579221) (lf 31339638579221)) (node (lf 120410953375891) (lf 1008908578629353530) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880243) (lf 1044957721713770556) (lf 16577880243) (lf 16577880243))) (node (node (lf 48930482233353) (lf 837759151358033948) (lf 8117540260117842952228) (lf 48930482233353)) (node (lf 94905178124558541550665754) (lf 8264843990133075312664) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123159866687640) (lf 963883577471844430) (lf 123159866687640) (lf 123159866687640)) (node (lf 2072701) (lf 1062926485121237000) (lf 2072701) (lf 2072701))) (node (node (lf 6936696433977169445004) (lf 1116999922186387510) (lf 8117450199120411656248) (lf 6936696433977169445004)) (node (lf 6912925767) (lf 819740897712701468) (lf 6912925767) (lf 6912925767)) (node (lf 778327) (lf 105015708942344) (lf 778327) (lf 778327)) (node (lf 3227907) (lf 1062957271447273480) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1140924423) (lf 3293523) (lf 6125057704176870785044) (lf 1140924423)) (node (lf 10994736881380117200906) (lf 136350381572208) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 130305886822541) (lf 963882476215304244) (lf 130305886822541) (lf 130305886822541)) (node (lf 8255283307) (lf 990896932388569124) (lf 8255283307) (lf 8255283307))) (node (node (lf 12013707411) (lf 10939170832) (lf 8707908119275567382548) (lf 12013707411)) (node (lf 4094074901) (lf 119852807749648) (lf 4094074901) (lf 4094074901)) (node (lf 51133264076869) (lf 119852807913536) (lf 51133264076869) (lf 51133264076869)) (node (lf 2023543) (lf 990900776048754758) (lf 2023543) (lf 2023543))) (node (node (lf 972865490711134356) (lf 1135014318951071772) (lf 6789203553321033809962) (lf 972865490711134356)) (node (lf 33539064504349) (lf 819738699360550936) (lf 33539064504349) (lf 33539064504349)) (node (lf 138003407855819) (lf 1135024762163740756) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153060609606910172) (lf 765702099425329160) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1319063) (lf 1135014320964337722) (lf 8117450201319434911804) (lf 1319063)) (node (lf 729159) (lf 1008892084880932892) (lf 729159) (lf 729159)) (node (lf 9445746397716005191840) (lf 127556167467016) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3277077) (lf 1062968266563715080) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 548883) (lf 3326245) (lf 7969732107153134878732) (lf 548883)) (node (lf 6509830161) (lf 1008918479804039244) (lf 8117477227315245695044) (lf 6509830161)) (node (lf 99740291179273090748661770) (lf 963856089681149980) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1990851) (lf 945832893937762316) (lf 1990851) (lf 1990851))) (node (node (lf 11476885643) (lf 3195235) (lf 8117333085738890510356) (lf 11476885643)) (node (lf 15906349221) (lf 918820090991050768) (lf 15906349221) (lf 15906349221)) (node (lf 7583948877) (lf 8264979114614571089974) (lf 7583948877) (lf 7583948877)) (node (lf 13429788191944845590604) (lf 972882534281707562) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 86321931657363) (lf 10939662352) (lf 7969822192339821985828) (lf 86321931657363)) (node (lf 9076653869361651925158) (lf 117653516222480) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061472918) (lf 9298086866831360507980) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 113643749955258445145505848) (lf 1062964973599031378) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14698373275) (lf 10939269172) (lf 7231952437086679138354) (lf 14698373275)) (node (lf 1564859) (lf 8265060162915189489688) (lf 1564859) (lf 1564859)) (node (lf 68725987057741) (lf 1008926170815397978) (lf 68725987057741) (lf 68725987057741)) (node (lf 2056439) (lf 846774590507466760) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1089541) (lf 3522871) (lf 8560117989505461846028) (lf 1089541)) (node (lf 1315079680977813508) (lf 123158389325908) (lf 8560280150977884684358) (lf 1315079680977813508)) (node (lf 5167996997) (lf 7516717102) (lf 5167996997) (lf 5167996997)) (node (lf 15638241445) (lf 882810540257738772) (lf 15638241445) (lf 15638241445))) (node (node (lf 13758472331) (lf 3309941) (lf 8560117993903508357140) (lf 13758472331)) (node (lf 92487031319405306755432466) (lf 138546786975760) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 925713) (lf 102260219052090) (lf 925713) (lf 925713)) (node (lf 16040911055) (lf 945860937456959544) (lf 16040911055) (lf 16040911055))) (node (node (lf 12282175639) (lf 963877532842246168) (lf 8117450188125295378468) (lf 12282175639)) (node (lf 16711622839) (lf 1117015860944044048) (lf 16711622839) (lf 16711622839)) (node (lf 8120901717) (lf 9150593979034708475980) (lf 8120901717) (lf 8120901717)) (node (lf 8255266875) (lf 1062977070374420584) (lf 8255266875) (lf 8255266875))) (node (node (lf 103914386186389) (lf 138549404860468) (lf 8117540267814424346674) (lf 103914386186389)) (node (lf 5704884293) (lf 8265105198911463276568) (lf 5704884293) (lf 5704884293)) (node (lf 139103322218701) (lf 127556167467103) (lf 139103322218701) (lf 139103322218701)) (node (lf 8658034785) (lf 909830483788398600) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 882795696851353733) (lf 3260741) (lf 8560199054298754662412) (lf 882795696851353733)) (node (lf 1515687) (lf 1008926176385433690) (lf 1515687) (lf 1515687)) (node (lf 59929625468997) (lf 102260219002932) (lf 59929625468997) (lf 59929625468997)) (node (lf 16577781959) (lf 860280998322323492) (lf 16577781959) (lf 16577781959))) (node (node (lf 1140957193) (lf 3506559) (lf 8707745989688981749780) (lf 1140957193)) (node (lf 4094074931) (lf 1008906378532012048) (lf 4094074931) (lf 4094074931)) (node (lf 981902380672499858) (lf 112155823800384) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1126035163082014898) (lf 945863686705791044) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 84628054252200188107210772) (lf 927831143905607708) (lf 8707854084876131860516) (lf 84628054252200188107210772)) (node (lf 138001394393267) (lf 83570400280600) (lf 138001394393267) (lf 138001394393267)) (node (lf 136354476007576) (lf 981897975981359182) (lf 136354476007576) (lf 136354476007576)) (node (lf 8389501021) (lf 801722100888010760) (lf 8389501021) (lf 8389501021))) (node (node (lf 8117414155484147122316) (lf 927843788759089210) (lf 8560181064089500958776) (lf 8117414155484147122316)) (node (lf 98531217821735768159698950) (lf 85767544537116) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1827031) (lf 108864469516296) (lf 1827031) (lf 1827031)) (node (lf 3326211) (lf 1044943972181000200) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9739988966106397196292) (lf 3490135) (lf 6936714443421567451156) (lf 9739988966106397196292)) (node (lf 1400997) (lf 1135043458626453624) (lf 1400997) (lf 1400997)) (node (lf 1062962225558880396) (lf 1135019264605519924) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8255266859) (lf 1062954526426628132) (lf 8255266859) (lf 8255266859))) (node (node (lf 12013756563) (lf 102265520603152) (lf 6789167521225479897124) (lf 12013756563)) (node (lf 31339772796967) (lf 138546787123216) (lf 31339772796967) (lf 31339772796967)) (node (lf 5973385237) (lf 138546787287104) (lf 5973385237) (lf 5973385237)) (node (lf 7986896951) (lf 1062958370959122502) (lf 7986896951) (lf 7986896951))) (node (node (lf 972878685320454292) (lf 102265520603182) (lf 6936804527508742930474) (lf 972878685320454292)) (node (lf 68723839311925) (lf 819738702581776408) (lf 68723839311925) (lf 68723839311925)) (node (lf 9224371956933029609626) (lf 1135026961187029076) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1139548160517701820) (lf 882795691481792520) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1269911) (lf 13086916672) (lf 8560181066288524214332) (lf 1269911)) (node (lf 5973270537) (lf 918820091528314908) (lf 5973270537) (lf 5973270537)) (node (lf 876647) (lf 129749620613128) (lf 876647) (lf 876647)) (node (lf 3408153) (lf 6051198665889813790732) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1204357) (lf 3195179) (lf 6936723446222775697420) (lf 1204357)) (node (lf 15100813465) (lf 1135019269370642508) (lf 8117513256112264724548) (lf 15100813465)) (node (lf 129206509478091) (lf 1008892085954936860) (lf 129206509478091) (lf 129206509478091)) (node (lf 7315726437) (lf 1044940126306500620) (lf 7315726437) (lf 7315726437))) (node (node (lf 1155085) (lf 3342691) (lf 7231925398996240449556) (lf 1155085)) (node (lf 25841409253391) (lf 981870486713761808) (lf 25841409253391) (lf 25841409253391)) (node (lf 647185) (lf 100063074844726) (lf 647185) (lf 647185)) (node (lf 15906726093) (lf 846774592856358962) (lf 15906726093) (lf 15906726093))) (node (node (lf 85772108734610) (lf 138549404860432) (lf 7231970443788607258660) (lf 85772108734610)) (node (lf 1515577) (lf 136347495596048) (lf 1515577) (lf 1515577)) (node (lf 5973401685) (lf 112157702914124) (lf 5973401685) (lf 5973401685)) (node (lf 141303956054201) (lf 1044953873624399960) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 33537319477261) (lf 112163272884276) (lf 8560118010396182773810) (lf 33537319477261)) (node (lf 96718788228421268288241696) (lf 927825091759816728) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 51132995575837) (lf 1117015860944175200) (lf 51132995575837) (lf 51132995575837)) (node (lf 2023663) (lf 1044932977064558600) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4630585349) (lf 3506491) (lf 8560136003903971360780) (lf 4630585349)) (node (lf 10773348927598900822020) (lf 136350381572180) (lf 8707854105766852788298) (lf 10773348927598900822020)) (node (lf 51132458688581) (lf 136347495825454) (lf 51132458688581) (lf 51132458688581)) (node (lf 1892455) (lf 909808494965243924) (lf 1892455) (lf 1892455))) (node (node (lf 918820095354028164) (lf 3449251) (lf 7453331363877431509012) (lf 918820095354028164)) (node (lf 133603213598867) (lf 112155286732816) (lf 133603213598867) (lf 133603213598867)) (node (lf 47834460741651) (lf 1135009369000771642) (lf 47834460741651) (lf 47834460741651)) (node (lf 13577380161132323242088) (lf 1044936275599810616) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 12282159239) (lf 107212585173016) (lf 8117459195324550135844) (lf 12282159239)) (node (lf 1531963) (lf 1135043453861691408) (lf 1531963) (lf 1531963)) (node (lf 6510288921) (lf 9298276018015710412876) (lf 6510288921) (lf 6510288921)) (node (lf 16980599003) (lf 846753699786227720) (lf 16980599003) (lf 16980599003))) (node (node (lf 88521223348365) (lf 100066497396790) (lf 7231970454783723536440) (lf 88521223348365)) (node (lf 97926681115943859833552900) (lf 981868289167409176) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1135030266232520908) (lf 105013292728328) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 8657838145) (lf 1044938474622779400) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 2617434119) (lf 3162443) (lf 8560235083095773691916) (lf 2617434119)) (node (lf 15637880997) (lf 1117012567442522202) (lf 15637880997) (lf 15637880997)) (node (lf 121509793849541) (lf 112155286831156) (lf 121509793849541) (lf 121509793849541)) (node (lf 1908841) (lf 846766896274964516) (lf 1908841) (lf 1908841))) (node (node (lf 3422724115) (lf 112161125400643) (lf 8117513229723985657876) (lf 3422724115)) (node (lf 33538930286629) (lf 102258876825616) (lf 33538930286629) (lf 33538930286629)) (node (lf 48933972369477) (lf 1117004865827602496) (lf 48933972369477) (lf 48933972369477)) (node (lf 8120999989) (lf 1044942878508122180) (lf 8120999989) (lf 8120999989))) (node (node (lf 101715094462613) (lf 981874339434151964) (lf 6936777503711955402790) (lf 101715094462613)) (node (lf 9224227824150620029098) (lf 918817891967991832) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 104576584825608357357961242) (lf 9150593980134220103758) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672121417788) (lf 891794094777597960) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 270351) (lf 981886984287633466) (lf 8560262128882793775160) (lf 270351)) (node (lf 963883583311200390) (lf 837755296893321244) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8657838173) (lf 111057050353672) (lf 8657838173) (lf 8657838173)) (node (lf 3178765) (lf 1044946171204288520) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2885787659) (lf 3490139) (lf 7969732111551181389844) (lf 2885787659)) (node (lf 12684976293) (lf 83567178874896) (lf 12684976293) (lf 12684976293)) (node (lf 5302214727) (lf 123151745450036) (lf 5302214727) (lf 5302214727)) (node (lf 15906726091) (lf 860290894061338662) (lf 15906726091) (lf 15906726091))) (node (node (lf 29138736029715) (lf 112161125400592) (lf 6936777502612443775012) (lf 29138736029715)) (node (lf 30239992635415) (lf 981896874993221648) (lf 30239992635415) (lf 30239992635415)) (node (lf 1761367) (lf 123152819290176) (lf 1761367) (lf 1761367)) (node (lf 16712130791) (lf 972888576562495562) (lf 16712130791) (lf 16712130791))) (node (node (lf 3959644179) (lf 117658683621422) (lf 8117396148228301717546) (lf 3959644179)) (node (lf 11658900736126696767540) (lf 9297996766251510611992) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 53332555817037) (lf 136347495825492) (lf 53332555817037) (lf 53332555817037)) (node (lf 1056863) (lf 972867685371379720) (lf 1056863) (lf 1056863))) (node (node (lf 1237135) (lf 10939662400) (lf 8560235109484052758588) (lf 1237135)) (node (lf 565257) (lf 918820093407363100) (lf 565257) (lf 565257)) (node (lf 1892581) (lf 860278797688422412) (lf 1892581) (lf 1892581)) (node (lf 3391773) (lf 7231790286609372577804) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204359) (lf 3457327) (lf 7969795157547918180364) (lf 1204359)) (node (lf 319523) (lf 113260637323342) (lf 8560262135479863541828) (lf 319523)) (node (lf 129207314800843) (lf 9298275991627431346204) (lf 129207314800843) (lf 129207314800843)) (node (lf 893029) (lf 1062926485121916940) (lf 893029) (lf 893029))) (node (node (lf 9887580933094851559428) (lf 3260781) (lf 8707664924895688933396) (lf 9887580933094851559428)) (node (lf 11142328850567594819598) (lf 1134992876326060048) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 794701) (lf 7896134305132256542774) (lf 794701) (lf 794701)) (node (lf 16980484301) (lf 972882534818578482) (lf 16980484301) (lf 16980484301))) (node (node (lf 1237015) (lf 878301993096364056) (lf 7969840206738331500580) (lf 1237015)) (node (lf 35737953558553) (lf 117655261069328) (lf 35737953558553) (lf 35737953558553)) (node (lf 66526963769431) (lf 8265105227498765598796) (lf 66526963769431) (lf 66526963769431)) (node (lf 1153058410315055288) (lf 1062968266563772504) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 51131384569869) (lf 117660831105076) (lf 8117414167024857743410) (lf 51131384569869)) (node (lf 581699) (lf 9298086838244058185752) (lf 581699) (lf 581699)) (node (lf 105180088500219139439820828) (lf 12818571272) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 1958079) (lf 909828284765110280) (lf 1958079) (lf 1958079)))) (node (node (node (lf 2483200005) (lf 3375425) (lf 7748515293456293724172) (lf 2483200005)) (node (lf 56628540203047) (lf 1008923975214694486) (lf 8707836095766389784658) (lf 56628540203047)) (node (lf 51132458688525) (lf 918834384642424884) (lf 51132458688525) (lf 51132458688525)) (node (lf 7986798631) (lf 972858889748545556) (lf 7986798631) (lf 7986798631))) (node (node (lf 3154239499) (lf 3219847) (lf 8560136008302017871892) (lf 3154239499)) (node (lf 1089973376418857106) (lf 119852807651344) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 102158438002440724053245970) (lf 1135009369000935482) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986896947) (lf 882808887433527356) (lf 7986896947) (lf 7986896947))) (node (node (lf 1253401) (lf 89620667023388) (lf 7969939285930133831716) (lf 1253401)) (node (lf 32439015923739) (lf 7526974227183351070744) (lf 32439015923739) (lf 32439015923739)) (node (lf 123709622509721) (lf 113257214541902) (lf 123709622509721) (lf 123709622509721)) (node (lf 16846250203) (lf 945832893064773640) (lf 16846250203) (lf 16846250203))) (node (node (lf 103914386137229) (lf 981891933365026870) (lf 7305793459875714990136) (lf 103914386137229)) (node (lf 1026932878448541828) (lf 9298167903037351002136) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1135030266232406172) (lf 105014500835336) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 141304157634784) (lf 945863679390810120) (lf 141304157634784) (lf 141304157634784)))) (node (node (node (lf 11208417415) (lf 3342667) (lf 8707836057283482812428) (lf 11208417415)) (node (lf 32438747488267) (lf 1117015863829921888) (lf 32438747488267) (lf 32438747488267)) (node (lf 121509793849485) (lf 7516717108) (lf 121509793849485) (lf 121509793849485)) (node (lf 16712016101) (lf 909832139095752740) (lf 16712016101) (lf 16712016101))) (node (node (lf 5570256915) (lf 89620666875920) (lf 8560262109091584475156) (lf 5570256915)) (node (lf 3825639461) (lf 1116994970222805008) (lf 3825639461) (lf 3825639461)) (node (lf 51132995624981) (lf 981897974504865856) (lf 51132995624981) (lf 51132995624981)) (node (lf 13724936103172049240148) (lf 1062957271447494724) (lf 13724936103172049240148) (lf 13724936103172049240148))) (node (node (lf 119307817394325) (lf 89620667564060) (lf 8560136018197622521894) (lf 119307817394325)) (node (lf 1548349) (lf 981868287690702872) (lf 1548349) (lf 1548349)) (node (lf 138003542139091) (lf 981902372551442516) (lf 138003542139091) (lf 138003542139091)) (node (lf 141304224653533) (lf 990873288056143880) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 778267) (lf 102265521045562) (lf 7305793462074738245692) (lf 778267)) (node (lf 581701) (lf 9150422815860589019164) (lf 581701) (lf 581701)) (node (lf 141302345474209) (lf 118760074313736) (lf 141302345474209) (lf 141302345474209)) (node (lf 3293453) (lf 1044950569250865160) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2885902347) (lf 3293533) (lf 6789149498030877360148) (lf 2885902347)) (node (lf 15906201741) (lf 981868287690473488) (lf 15906201741) (lf 15906201741)) (node (lf 131405532684431) (lf 1135024762163740724) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846250187) (lf 990896932522786854) (lf 16846250187) (lf 16846250187))) (node (node (lf 46732801155093) (lf 10939432976) (lf 7969795170742057713700) (lf 46732801155093)) (node (lf 93694038668630720082395158) (lf 1135019264605519888) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 119311441748167) (lf 138546787516480) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577880247) (lf 1044957722653294666) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537361555) (lf 10939662382) (lf 8560136020396645777450) (lf 10537361555)) (node (lf 139100906021021) (lf 963853888912883736) (lf 139100906021021) (lf 139100906021021)) (node (lf 68725718605909) (lf 981902374027870294) (lf 68725718605909) (lf 68725718605909)) (node (lf 974943) (lf 945847186716147720) (lf 974943) (lf 974943))) (node (node (lf 2214830105) (lf 138549404860480) (lf 8560280145480326545468) (lf 2214830105)) (node (lf 860249) (lf 927827292662120476) (lf 860249) (lf 860249)) (node (lf 1876131) (lf 860290892316508172) (lf 1876131) (lf 1876131)) (node (lf 3440927) (lf 8117234002149041668108) (lf 3440927) (lf 3440927)))))))
set_option maxRecDepth 524288 in
private def p31829 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x173c284450b8b9e142a2f3c5cb0bcd15c62e685708adb17342b6456b8b9a15aa2b7c5cd0add499e1d492668bcb172c2f245e38b96178a2f4c5cb0bd10f761d383dca6c30cc49b0533d87564cf294cc5cf2531074611581d090af0e4442b53718386045a9b7c14f110e1fc645b87f0a6db06bc0fe486f911621ba415c8b710554dae0c181c6a6d30a0c0e353678fd222ba9b2c6510c921c72412c63110490f76031865307b94d8e11587390e660b029b0c3910df604bc188535f8b861edc2ec52ed894a4bb2864d0c909b213bc27590c6a6bb0d8c9ad50c9a6ba139427090c8a6bb435427a9214a2cb1cdc2d6876a89a30eac2685083a6ba420c27a9164a6bb13942709080a6b716349a3535984060d8c0b981a4a6af139490b487189ea139490c486b8f5e171c9aa84b510e221cc46488c3110621ac98481d509f51fee42487faa68f08449a3535582fa1cc425a8556a6a71ce41ab53518b9e172c2a2534f872204bc18648b5916e22d29a6d34d269e06740cf8f30a69f3d7c0cc8f42a69b3d4c79b819b1f694d2e3c3878f0ecd134636684d0a693060405581c689a303cc26853478b861edc2ec92db07314d161d486830c254a8602392a086b30e3c1ac534383ca07bc0b2481b907a206a1e1c04d07854d0607484d2a67f173c2e58548a67b17342e784cc8c9b194432687a0855b088c156533b8426059299cc3ab01d2134299bc73906b14cd61d584d08fab22043ea533381760a7a1adc38f06b54cc61c7873906b54cbe0c181cc84c7088403b8262a65b088403b8266a6574cac90f83f1240d4cae1fe83e524593186630932b208610e4831532b98c24cac21b9046a65710f4630d051209a113c81e4c478896111c21a920e96cf19ac110807725fe099c94187d696cb2d9c5b28c61187a0cac6234c61863e0c8c6304b6596ce2d945a8832116a94ca60248112a64f1e3c3c28722a64b04c42865281874219c4940931ca64710fc21d9224a64300f498d531f83ca07bc0b3531d84420204133531b8c420eda428c88110a14c660f281ef02d94c5e06c803f05d2139494d9315a52e04223f4c8810fd14c4e42987eb907a1faa988cfdd09c23f0a987c4f309ca3f72986c6010c061d12985c10103494c2629585d8a60f1a9c1c680bb05394c163d583968ee302d4055877100b600b2981c447019e2be2980c61f006a4afa97fc07725994bf630f87510d1d4bee311866b044201dc962826525f34a0c40252f7a5ce1ee43d052f5874e17442e783dc904722f4411416f8c4e187c899416b82d6079c0b752f381e61352180c38b06014bc60448424a5df06140c08424a5db12c424c8af0a5d720fc40ec8c910391fde46187f6a5d304c40b652e78e6a1ccc30952e58cf61ac2971c089084d4b860ba8558a5bf022421452dd87021dba96dc8451113222c44452d98e6205f41a343bf80960efa0e8c6cd01e60af20e7c1cf03ca0742964c5f525921a3a955c2d509ea035c08542358c3a08d245fc8070fa322fc3e84725a5ae475c31692ab23891c8639287870e414b5e2018fa2a5ab08cc2f692d3913a2022968c045038202da967c74f08aa1a3a966c031089a033c05152cb8bea4b2644d88bd11194b1e3a784f30dc908c610e8230a58b087401d8236a58719a434552c18326042a95fc21d257b0b9411b52bb8cd61a2a95cc84d113b22cc44e52b785ca4ad63a886e4a567226c34547cd90a21f34958c80d0465215e382813b06211f0e42b87c3255f201411952ad8d6a1a2a955c3f71f454aa60cd80a6a54f215c45e8804a54b189402084f5076d4a8e30785fb254311941e1529f8d961d0c15f529d89ca0364085529b8c4e0ba411b52998e0a04ec286529790161f9e45287e6a52b215c45e87d6a5271d1c34a86e10d72184a948c047077d4a3e0cd845501514a3609286e92517054c387927d8fe6222c45c411d8e6e15b208bc11d002e045a2f5c5cb0bd51a4638887150f411a361d4927c8bdb1a442f6868ca51319a421e868ea4fb1a0c0498426a4a7039407181fc877b0e941de4771835a06dc05581fd01c6494a3b7c76f0f0a1dc2929c227016e00b40d681b724a512162e88484902b49f440a5287917a215a942c3a5078521563e18854a1e719ac33490f2a50722f440a48998cd64a0a432c13103f91f263e48864904b118c1e147c58f8a22621e0c3a50781204e40988bf10494a0e44d868ea503103c42e8818a4ff215c93ec8bd113549ee45f8812a4f3039c08d485d8f9a217240bc813117e205a93ad275201618b48094811917a204293bc0e9023549d63178633208949ce09a8139005904ce09b8133005949c6096812b0059326639b81850ad90e661c3839896e3039c15e4b6796e23264194831d16cd32665b88c9906362e125b8c32706320c945b8526f83ce07bc0e6526d972634bc2908d22a4d7084c934c12f02d9499e0c08185085149963c6878b036206ec0fe526383d207c40e6526185ca444292fc3e307fa0fe47e54233843a08ca92dd25d24be496a92ec2db24b9497e16482df21ed496e92d925d859e0b9487a525ba20e0b4c8c65259895612546845257893e128c2458b06a4ab016c929c05f03f9493e023924e89cf011408d44d789ae139c86b5251a4a2494c01880351fdd494e9288f4900763cc2928c033007200fc799524f88b60f0a926c211072d) (ReplayFast.packedGroup 6 0xc0aa0bc5270a663582a0ad1ff206e066c85f5413a8262ef42918baea827149429d8d86a82314d42948ba8a81b14dca06540f82761442a06c5350a3a2eca91bcc611196483c2299236a81714e493640ed81e203b40fe4c9b8246049464d4cc18e561ca4660540984120dbc3d58325072d501e1c7818303f950162d385e89ab7060c1ad4b0b9616125c2578d5a96172ccc24a8b0aa77301b49dc5403a7c2496aa00c04b02314ffe4198840a76f0dfc9db530584224c12697cd2f165e2ccc2528afca7fb060c99b4d2f9a5e129c2588d329a5f365c2548d2e95a70c6456953fb87021a7c2da876ea7f3083498387b5103a20fc1cd53f782ea1604985482d82521bcc0f1882d06014fb69f6818905714fd60288244a7db07449f682baa7e703ec0ff81a4a7e31ca43ab53efa7aa06929f6c6cb0ad94fae3c7929f06214fa605a837b265d4f9e05a81c6a7cb0a8c96c53e385460d1a417c129105d4f8607382b8a7bf04ec287482f8b8e0e2437982a3060220bc46353dd87560ea42b5441d883a06342b753db882a4f663c287890ade4f5e0f884848ff71fec0d353d58ff220da9e9c7f10ff94f460b08116a79f014431d92bea79b05d42ab53cb83e215ba9e4c7e110a54f1e0238824a78b1fc4421839aa6ab1cdc9aa53c3830a169c0e653c18b5e17a29dfc399034e4ef63fc8844a777230c2ac417f82fe060401653b98246054a9dbc18326614ed63c3878f0ed94ece34793b18fc2228a9d7c26d05294eb637e87a0a7571b1c3d053a98f824e9e4028236a6ff0dc49bf53a582e61cac1a448658b9e21929d1c7ab27430e643ab88ad10814e7e41e8556a73b0444087802ca73714fc974537d8f764df2645c18526a92b1664584af15894e6602383bca72f08dc4078852a72b07dc0b253938e6210242ac5391842e179a9c7c13306254e363a18570a71704bc18848c5808a02da3fdc7fb11894e260be873106914e1e0f481f702cd4e160978312a70718c41dd53818fc60e629bfc7ab07314df610a85b30bd11fbe10a85b10bd105363f7814ca6f706142b753798ca60f6a9bbc1750b0e4dd63948558a6ab10542b753338c464c8e9629321a5a61a3a98dc0fd03494c5e10193098f6a0e623f1c7e310894c163db8398a5c30a2414384729153211c45447ef8fee1fba3f9c7f310894b3e3e4884e9037206c40152c788e611bc20a85baa57f1f2c40052bd83c6225295bc0f30d9a0afa955c013003e046a94dc61f0ead4a4e34d92928ee301143b8486b8dd221aa946c52725194a3e3d79308a50300e4947524d8c3e4b1a468c627256d233e30f92ce919b17149aa48cb88824c8a464c4532641230e040928091830e3499948bd870e4c1245bc21d262d22ce1ce931a914f1714970488b807e4a6a440c627257d08d610e823490ef0104955422f843a08ba1cdc38707350a761c6829c84cf0884133426584420992209c3a108250c0e1c58302848b087c122429f871a0a7a14dc38d0535103e1d0840e85ff0e2c17f4237843a08da158c22305610abe11182ae8557088c1554849870e49321cbc387072d0e561c3839487270e1c1c943b7873a0eda25fc3a3097d0f3e1cf83ce89770e8c25d44c38746130a25ec3a3097915662e285588fff21243ff48479092211a41cc849107120be424882e83c7222c0f147f991161fe241ec88b10ed1f8e44587e28fe7222c3f94011907a0042407c83d101d1f8641e87e0904f20f441347cb91021f2a43fc88110fd1f7e44087de90cf2204433481f914e207a414c8b7105121b645b886c915b230c4604873918621ca419c8c31065224e46488928f9f23243e74831919220c2452c8a5115921f6452887c9077229441d487b916621ea42cc8b310b11f6e45987da911b22f444647c1917a1f02430c8bd10c11e0e4668782918f23443c1489791961e0a44ac8cf0f05224e46387828beb224c2fa4891912217d2447c88f0be9223644685f49007225c2fa4801912a17d20f1c80103c51ffe40181e28ffb1ffc0f147cf8ffa078a008c7cf00211f2e3e580108f8f1f1c00847c18f82004292cc21d0c3e4af21a2c38906890d1e1c4834686930e241a4455b8b8a156a2abc5c50aad13ee2e384fa89fb171c27e45d989424962206c3a1081910461d0841088170e8420544c187461302276c5c30bb1135e27684d6904b0e94412535f84224d7a9a9c38f26a504762e6811ca5430e9495043c3874a0f0a992c5cf26494d161149344a66f0e3c99b534187564d0298ec67126394bbe1d492eea5e30ea497852f38d9a4bca96fc3a925bd4a961ce92a4a58b188c962529f84564a7a96cc38925b14b8e1d492e2a547011c95143bf874a0efa948c3a525214dce31683c0993316b464c44898ba21222927c3a9249d15a62e6856887770e941dd442b875210aa212c3a90849108e1d4842296e308ac5b844838ba2120a240c5d10901121e2e88486861f0e44187431387220c4a18ac391062913361d584cc86bb0e3c1ae4357871e0d5a1aac38f06a9092e113824a857308ac15c42bd84560af226ac3ab09a9133e1d584ce87b70e9c1ed45118b9e1442287c5cf0a1d14362e7850c861b0e44186431187220c42160c22b05810aee11582ba857f08ac15f426d845209b21ecc3a707b10f561d383d487af0e9c1eb44278752109a214c3a90851134e1d584d28a13)) (q (ReplayFast.packedGroup 6 0x38b41458e6e9d1b1e543c68e8785161da245cc281297e22e41c8838f0576182415c802304da4b04a4186b901aa1a142ac8e710f2a1e343b494c11d123a347168e86a9830b8433594c10ea20a0c6ff54c180d2087c1c88c2b18c631244d8823f0642223445586e0a9070a0c6f852c1a5820a0c70052c1850637f412b8db307fa385a716c4f500820e3c1738751256a315463188af06c6520a45cc285050638722acc07d0c32189476b82551cb101f63138559297e52dc7168df11ce2383427180d91b42010c17486bb046e01f4406880b0fd2229445c4e2d9ce238b49608f0905d2138c06c8daf008608dc03e880d0fd204240a08de6a583530438394c5085a010c1c7839109ea0ba411b880d10161fa445286e30d720b0406a92c12971531602182e9272e4a923e6c7cd076d530627a80431ce20e4412c82e9046e20343f48851254a53040c9929d021a3abc09f8b64a98310b41c7839129720ae2a5dc6030bf61982716ce431c5a09647154e2d9ce238e402182871c5a0b5c11b880b114a138435d88d1297522e608486e307220c8c1958c9280fb0ba403e4559a97e380471782e9298101f611b86bb09ca03641d18069043e0e14402880d101621843f488a5097e130494e81090dc61b9429386e9024a1ca42c3817503fe1e94387928d1172014441e81e30f8201f42ac54c380a2050403754c185163b74a6082871d79530601f8e711d9e08dc40588a5256b139435d92b4a97f0e3c1c893e0a97b51ac4584087871e021aa5dc28b1c9152de1fa94b6a973005c01180b6a8e71184a3954b78806372a33cc38f0cf2021a11ac80f0469523633588cea90b154c2085477a5a61a2a774c68b1b9f523445140699dd20fa4774806928ee100c6e74ee9a90a379ca42806928ee0fac77454b5806a08caa59c66b0cd23a44a458efaa96352c401b80311c0152c66e5803d1b6538266fc948b1c1152be00983c0a95b20643ef945ca4db00fc9368db6a957036408454a98eaa51c2a53c3391d115296304826ca947035c06c8e511ce23982a50c07700f23a24a458ecaa93f0b7c11b461ba93e187430d8e58a93f3b5c3148e68a93b1804350527da4fa053aa4dc7530dc952662ae84cca92f1c1c5b283351d595256009801f0231524e15d82b90c06007c1254087810e09b2a48c0770145523e300824aa91b203c119548b871e5226341809304d921be4378894a90f10cc345540b8cd622325c7cb8f1a3e502c5c5548584a201a2a41c7e902155206338840ea4db00d40198e20971f13dc936851f0a4e2e3aa3fc62728fb0b4c11b48bf917e08caa3dc867101951e63e5880ca8ef0e44a3ac65300c6092aa39c67725bd51c6311823725a64a22a37c01d016d51b69cb83b6a8d7203c11b54698d16228ca33c80f04615196402880d10124a1c3ef889d081e028c24e868aa8c74ef40d254618e8e16faa2fc80d28b71f7c05353698aba4b7a948c0810ce21042742c079259939fe03c80a69cfb1c2427786e29cf70e3c33c8825002a09b273bc80b114a1b8273ac4450d1d39ce31683ba9ce30e3c1c88e4d81e61b341604e238cee1a826dfc62d25212d4e02593729673119c942428d82124d9c3714069851a01a47268dbf0062516a146c28d1c4639ec73b82e700d239340fc838f03d607cc1298dbf02ca39d40a08b5516a60d8c9b48b38851b01a47268e85051a0e441c793e11ce61e543c686851cf639dc3b482cf0ea2318c5ea8df786c63152146c0691c9a3a141c8838f27c239cc73e8e7100d239340c9866b28be0a340e18df71cfe01dc22a88cf2762029aa2fc6850f2a0e3c3c68e770ed20b3c3a8833918a9517603b80a6a8b70a0c6fb54598672515e335932c9cfb01a41378e4c9cf701a41408e4c80d339f473982d300d2096473d54558382139aa29c1c70332512e5e58bc906ca2f52a24c68b0cb717bc32d4e7b9cf636fa740c63108c60eea73dc4031d0101a61168069289639eca24825aa8a300fc084944fa52e08daa24c62d03f207aca24544b87ee36fa6d1c4ff26712d4627f8b4d8c8e0f6a178c0e9023101a61c88e7516ca1e343cd871d00d200bc02193731cf501a673a839116ca2d3473e8e730d7a189c3838237100a202c45286e11cea39f4739821d1b460e446df806900da2ac2034c38f070a0bc418f8c251322312c62f82a50e5601a435387a70f061f0440f80bf053d2d361c88b651cfa39cc35e86270e0e368c1c7838516aa2d445a98b4d16c60bc435387b51b7e00d411b880b114a1b843958365288e1e0c41f881f0732075c14f4e7d871e0e4415c81d127c2035473e8e2309ca0ba401f8627046e203440587e9114a0424a25813f0e0e0cd45b28e74a89b08dc37188a510153a161428e84a8970e3c1c882bb0d721b8aa24c3c100960592a11c5272845511e1c4872b11254f9e0f481f127cd511642388c68993180c1ec84c90a21510e25a84090afa48ca9d5c6cb2755510601f822ea87f027410081a6a87b1f043f28108a87707bc2b854398262059aa1bc08d010611baa1ac18f0e8615b2a19c7bd0e3d50c63de9424a85f085c9e0c7bb27811f8e3f1839aa85b05cca15c72b068d50a62d787bb0d3e0df43b654278e060c52a12c2150bcd508e09286e909f550864158834906720cc44b541f901e200aa0ec74f23fd506e2c385811ae9506619181230dd6) (ReplayFast.packedGroup 6 0x12c0268f4929b2011c0178f5f09ba0f1c7b1874f1b9e19ac7a682710ede4d340e78c0a9b9f189c6e788ce878f012c7af84dd0d7601347a48627043a10b4023802f00260e8c22c8f5900f2154ca2f94d70822216c42e87c9100212ec31b84f707b60f1c7ab463980961aec0268f490c4e0874a6c842d008e00bc00983a3255a3d8c22c84631eb23d7c03c855309ba517ca6b841110b2218c44884bb0c6e18e427b83db1ead535e338827d1e99517e7a9934d28bd4ab6a6c804d00963d2435d8627043a10b401783a30d6a4ab4a6b86691eb2115c7af92d58e9e4b52956c6270bde373c95654d9846a0eeaa6bd2cb2559517e31382e528be08daa6ac2e703324a72a69c7370ad1534630e8232a99f203c44554c183364a743f392f99016222a182c683085108d6023804d009600bc00b801500260eb431883b90c5a08d42728304a55b113495650d3889a033c054465b80f2110405143058bf617e430a830521ce41ec7b0900125f24b14402880d0fbe3a1486984290aa2400443086bb0bee4b3400594c109850c161d184031ec63d2479886bb060a4b144048807113a1f1435a8615089a196aa66c16302b607f232dc5ed0d161b4c32d54878b6e16fc93ac1850ae141962a786f90a8d103e21a840e9e7b1ec495e4c25a50e226c40dc6690d6a521a11ac02f002e005483282350806206a468c0790cd249d240dc5fb0bf218541d18f631e923cc435d8305258a2014406880b250621843ef88a50dca23443a3874f1ea63d7c40d8f4f184a154421485bd1eb2064c03c8441014d206e15f83370696515c7a64305843a17ec30a82d305ca0b7c7a78f531ea20af415f8305066e0d2c7a58f4d0c760f26335881b28ad08d62fc86150bee00bc00a8013080608d47998f7d089a1ad468b42358d7603641d1821d05d20f247a38235097e130427b855107b610a479d8f3d0c7219a42a985f51e8622943f386e5253a53163a38e7d832616f211ac2e904690f2617483c9046b08d443443c99cfa1aec06c84bf098213dc2a883db08523f447ec84f900f23f9c1e494c49cfb0ba435d80d9298e4b14402880d101621843f488a509824a743728e7d249a15440c987470b7a3f8aa65c2e7256a066445787e92539520e1f89134a8f718ec9fa52758882103a91cc305057941962fd86150bee00bc00b8013290651ec06c8615005e1aec83292492292087417494cd11161304406880b0aa21fa4452929d0dca49340c987470b7a491a832c5f90c2a17dc017801324ea45447f6906505d251ac35d80d9005e005400984bf098213dc2a883db085248c491c805300f2531293ac6bb01b218542fb94cb24ea3d14a6684bf09ee0f6c1f59048a99b0ba4a35d46b10d15316174821d0d7603641d187c100221f94455886902121b8c25f813f2989532ea638f7b089a033c57954c98fd60422a63c6bb01b2087417488b7111604fc402880b10c2229425f86e3298b13dc383854aa907439c83d8f6120024be4a4194c189ee0f6c1f590d0a5f30b4c172909d217e0afc19b834b212219ac11992f92659520e35d92c5100a203443087df097e002c966547b8a2612cca4183db09ee4a6406c94c1028651ea98ad3152589530606c86bb097e21a43f5810905aa0ba415e9102a907520c89c8fcf028622daa41c0d909f20fbca3dcf7b0d76087425f947b1115503e382940e9c1300ec01a8f389be3038416582af1be208da6fcc237048a313e93d8806984f18a40218236810f021c6138c4e9be3208c4024c4f850e3802613c0871c5a0a1c6f884f500fa37ec6138df91c120b443148043046e2034428827d076e10e470e4c2781ae0b4427a8069071e0e446208c4f2906309a9dfc203277d520e12f862900860e7410f823d2751513ea27810a984b03846124e358c52010c1194c258d861302043c0871d7a0fdc6e440879c5a01f40f581f3010e38046fd8df1038e010c31482cb046e2014406880f0fd23092715c4390cd21a3a713c069043e0e3c7134c2581ae0e745e388771c560ce46128df89c570e3c27a8c4e984b01a410f838f054e0d8c6128e27847e08f440187c10cc601c413640879c5a01f4043807d1d320b2c034838f072209cc744833918760bbc756828b04b23b74a418ed68cf3002c1574087871e19e47158e270596313c19c80869c570e3c0f581f305c6313c62c836306ca2f3c63d81cb016a16cc6328abb094e31da33cc67909ea389a33cc2cb1c5613d4043c62900863894a458679010e38d47248663087208dc404889d25f938ae1658069071e0e4419c8c3b05de13d471582590516390c72494838d6a314a45dc847117533166628cc90af62f82716c07d1cb238b472982591cd20ff46dd536980d2087c3ca878d07221d443b48c2b259208fc62452c1914a227a746c45f26d1209e1578827100539d63d8839a80f7113c4594055843e01ec02a80109c5b37d472882871caa0b0c03482ef071e0e4461d833904e6393a5e3c38f072230ec61e8363178d22e607494548ab313fc1ed407d80fa156445c8df51ce2398472c838f07220ae49f082bb01aa008c71086b90c1209b47278e2d1d1a0e0c0e282931cea399c3a78e6e9d1b398472c8e210e8e39d61498e6f0cd639d44288e8d085a4a9273ac8a11ce93a36271886710a21304952855108724b7c72f4e2d9cc239647108e551d1a))) (q (q (ReplayFast.packedGroup 6 0x66c79281930b9617342dc81991d8e066c792842d08ae3b6ca1292a505d2214c73687e11bd64bfc13b8e928fcb172c2e687470b75031658f87e51e1a2d042e585cd018a12d45ce8bb4968317342e88b9b096a2e5a3f2cb8d16b24ab472387e51c36119406284f51db51f962e6933d0c1217442e784cf004610ac77f83a10c06007c97a8eed255a391c2688ea505aa088c06a85cb16b22d043a385bb032600e403c81030fca1f040298dea97574ab47864b9d89322eda5c6cb410e8e2d645a2c5cb0b9a16da5a0cb41168a2d6458f85cf0b9a2e745c68b89096a3c3426892ad1d4a391c16a8b56973b172c2e685b70b723cbc3c9878b16be3b6c5bd8eff0882386c5cac1c50ed12dee2e685d1084a108c00a85f925092d7e9bc84391dfd2d065ac8573163e172c2e88b951c8e2d7c2da80c509ea3b6c2328e1b17562d045ce81990a2a4d1c5bd4bab8b96124c5dd849d150103162e585d1174a2e5c24c8ba68183030406287c0972b2c7c2e692ad1e1a2e545dc84b517552e5697c8b58968b2d645a28b9516be4be62da8116972b172c2e685d1172a2ed45cd848d17192e567b38eff168a2c7c2e892ad290a12d47864b458b9a174472392f91ece3bfc5a28bb9173e10245ca4b459c8e4be47b38eff16b217342e88765168a4f1c76d84f5174652165c48409172d50962e785cd008218949528853109e1fac45281090dca035406c86b909aa3c325a2cec71c8e07b40fa85cd0ba2386c0e38199167e2d142048b40a5f32d6423184691db6386c5af85b50eca13d4763819916852d7e2e585d1173e2efc24d8a8696b32d6479285cd16be3c942e585cd299e2ed25afc57929ad2d6679285cb0b9a2d645dc9485177d2d66a1292f916be391c2e582e916b13dce2e785cd1ee5537e2e785cd0ba20f541eb8601003a10aa5afcb5f022d1f3602187cc96bf0e045af54dd88a20eda5afc7930f1607b40fa8ec70eda2d7ca6e94df039a01141488e6d05963a94a70c0e70231537e08b94dd8f261e2c3b68ec71e4a172c0f681f50b9a391c0e5819d168e2d142bb869f167d536e9b386e4a9834cfc78d5425a9823ae42e5942516b32d842e88b5909322d8aa60cf250b96530479285cb0b9a2ed45dc94d78b162e8aa60d4c1177e533e2bf8ba4a98315e4a42c57517552d7e79285cb0b9a2d845af857516b54a36752928d1cd951961488e6ca8bf0c4c15d54258f261e2c3b3876b05be4c561478e6c963f173c2e88b1f26294e8602192f8a6274c4c08252bf81b21aec95f53798b9a17449788f671c36114c79747d38fb61f4a994c0a30fb61f1a419c73110664f9298ac5cb0b9e17446a28d85093a2c7258fcb1f093212c45814b1f8b9e17446a3849b163d4be61298e6ca5631ed41ca52ad8b9e17347ea528d81ce4ca27f1c71d267d3f5607484ce9ee70eac9794f678b9a17447b2c67708453d3e2e585cd0eca16da6eec7bb0b6650926e7cc0b0af2300a612c743031e0d6a457c37106d62dca453c7ab0e524e82360c6c10e560aba44fc06326f1219e19683128d1703b499a46678fd2219c0848527097d199603c843f290918e631c82d305aa3d2231ccf4f05d23da22fac0790cd251921e4c64707b10f1e3ef92b081a30f1ca6c842d009a00bc35d84e501a2116423183c9043a0ba4a60862705d2139435d80d90bae21a445884bf0dc622dc38384f7027e149c2a58fe28baf0874a6743c981b23dcc7bc80790336154c260886910c61f8442c887b0142103424d859e81a30f1c27286bb01b25364026802f002e0e8c06886030c6e175c7be861f29963db41e48639097e218c3e4886110b222ac9268f7908ae3dcc33488d10bea11dc10f8f710ca63d9231cc4e50d760364026802f002613dc31c88ab115e4a1c3f4929d03363de422b86648c7313dc30f804d005e004c92686391ef21f9422b92870ccb3dcc468847508ee0f5c7b843c98c3e0b547b482bf066e0d2c7b38221079118e627b86e302121c1c293813f0c71175e31b84e50d76036401783a3043a0ba431385d7298e4b1498a8805101a202c430888d0fd2229425f84c10cca19a4333929d249a1b9437185c7114e1d2c29386e9107a377444a45d78c4e0ba410e802f0bae4be2068c3c7009a00bc0688f7d05d2189c2eb880b046d175e27286bb01b222943f387c90dc6042425f87070a4e04fc27b854b1fcd03461e384e50d760364a6c802f0c3e03442eb82e9298e4b1498a88051016202443088a5113a12fc92686e30a4e3f947f1845710363f522ebc04d01a23dec017861f078e536421680130d6a175c22b8f7903361d3c3458891913e17b2345c4e50d76036445287e70f92041436f84bf027e1c1c38484f70c73152c7bb45d78c3e3dcc4488c2511a1034630f83c729b210b4026802f0026195c31c85d701a23de422b8f7300f22244468885f250e1f8444d80a3095e1a2a068c0d1119d224623a847707b23dc22ebc04d005e0f1c31c866b1ece187ca6582711ed903463a7819b0c3e139435d80d91136228444f88610fd21f7c43f88a5097e4a7408292810b421b7c17080d10bae4a3231cc61f09ca1aec11a82e9258a202c45286e30e0e19821e3d4d9009a012c017801307463d2410e86270d7618e47b083c708c6115c7b18f5911221f0c468847508ee0f647ab48918cd218dc32388911eae216423b88d0878f) (ReplayFast.packedGroup 6 0x1b7c0388f2501823cbc3a893711d8d037e006813f05920b7c94640c19c8e1d1c7928b45001a04fc0608193022d0306234845d1c3639fc77f40718b9a17442a985870e9e3bfc7978f6708c219dc2158e1b00e2029a02ac0bd0c4a0edc42788a51096208c429800d1b5a173c2e085cd1e1a0eac9798ea509c61af43f58625073a0b5443b80d70dca1b8c0ff81750d820abc15685870aae0dac091887510f220ac41c87ff283201549d240bd8c4a0edc42788a510a61fac4258823073a00346d685cf0b9a02f478683ab25e63a9411186bd01be3c949568e4705aa21dc06b86e303fe065415680c10b261b92060c5cb0b9e17042e685d11afa35340949423018221b43fe40df909e229442987eb0c4a037c3a385cf0b9a0eac9798ea50b964ab42dd8e47032621da06fc5cf0b9a0eac9798ea50d7a003409f85cb0dbe1c1c6af854904b902f631283b7109e22944258861001a04fc35d84bb0982036405e820b01be1b7c1e6c7070a4e5302105c00d027e1e2c3cc83170e3a082c29094c08417172c2e68d6881bf00342e585cd1ad2049410585210f524dbc27640bd8c4a0edc42588610d76130406c8e4701be0354005800d0976049442788a510a61f8409f8dad0f16172c2e087990b9a17446898d691a7609741058521267e1c1c38e86df062e164c0a7811702321fb405987cf1c3602f4050400d801a2d62082c4f509c22eac72340c58f261e2c2e585cd08ca16dc5ca85b8801b00347868b1f018a12d42e585d1020a34f46b8849d162504160068f0d163e031425a81050932126c58a41058ba234fc2588b00818b003478680c50f161e6408284e509b2391c78d81610e3a4d42006d2ad1c8e137c77f85cf0b9a133c99e801f0c0617ec97a8eed079a11dc006868509be3bfc3c9878b0ba2234470d92a11e4a1d9c279874f1a850f362e685cf099e007c99e860325ea3bb42fd8017250a4ab472383a525e63a9416a80d70d7a088c006861f09be3bfc33483a1163e216c42e8859114a200492683cd1e4a119470d807900721f1a1e2c1bf1d8d07b61749464801b003470d8f2f0b9e17340f68f0d07564bcc95684cf267a3a947238017003e180c35c85fb25ea3bb421f8f25078a119c1ef8eda878b13cc26f8eff163e17449428edb086e0f14681443f85aa172c2e68469278e10fc2db85b91db61d1c0c986250dca4d9c43b41ed801a386c79785cb0b9a1aec0f68f2508d24f1c2db85b91e9e3b6c3a3819303823b1c31284e11c8e0b9c02094db021907b626f8eff0aa61374082c5cb0b9a17446b48d3b09362c42006c4df1dfe01e479780c5001a3c9408292ad1e1a12dc5ce8edb09c21f6c01e86250fce13e44258eb902c207b478d47dba55a3c345ce8edb09c2137c77f87db1cda189c01d87e50fcd2e762318b8d8c620efa3f3c43b076d1f9601d8627272d1f6e9568f0d0d76137c77f80790b96173402488251db610ec01e862509c20edc429884f0fc2229437287470b76064c05344b7a55a3c340628b1f0b9a12dc25c825d02c23ae463a84f985be0b6c3f2425d8b9617346b4878b0f323c6c38d851f1ad907b62e885cf163e13e477683dd1d06087c26f8eff07421f040288dea820b09747238039012e172c0f681f50b9a1f6c78681050fce213c9528edb08c616e47a781c6820b036421f80390b96173408294d503263b1c3b285ba8fb710fc2e785cd07564bcc2678ea5002e035416a882502123b6c3f3884f254910fe2e785cd09ea139476d8f0d104a09f600b84ce84bb137c21a8efe801b137c77f80791e5e10fc12e8e93171a09f4723819b09e6029c3ee87df0fce2034082800d0fb509f65c684df1dfe10fc03c8b411db6189427894dd10a61f84053819f04fa3b1a5c6c039007a391c76d8b418c62199602583c084bb137c77f825d1e5e137c77f828f0cca00ec736425d84ba15cc04b87930f16172c0f681f50b9a3b1c1ad81cd0ed6067c3a98cc5182a0ce42a98ea51ee63c32332c66510120a3c73688a18c4e08ca3edcf2f0072066c279810d11160b9c3f246658ce210fc03c87db10b2199478692ad1c8e00e495444e3a55a391a26fc5cf0b9a137c78685d109c610ac01184ce8edb532442944e389be3c34304933c89bf17442e684df1c364bc422d8b5889bf07b40fa80971682228426f82810399137e5c684df1c8e138c7978b4111423c943b68049163e1e4c0fa85cd173a3b1c08d80e706ba0e0a5cec755033e302c25a8c148edb138c4508b410f261e2c140876c9143137c72384e31e5e2e34749866b0746172c2e68b9d03862ed43a3861f0b7210b422b868f1db62284270885111912ed62e585cd0b752e767978ec7173a2e3474980770cd6172c2e685b70b7610b422b81931db600f405387e111464bf25cec7930f161da25accedb07ee37aa5a0cb8d09c6025c736829509be391c2718f2f0b9617345a0842d08aa3c940e185b8968300ec2718f2f0c462e3474980771682064c1e380a69683138c7978623171a3a4c3358b590fae1f8494188a328ae1a3c19b8b40971b17342e88b7b81261a0c2154b59807652440678dea96831d1c1c147e5a62a3b1a26fc4df1e5e138e7b384591db60f7ca6f8eec89bf1f942718edb01ea025c0f681f516f637ac22b8f250392137c0678a9289c700e406c83a309c64c4c46447e583363c940c984e50fca)) (q (ReplayFast.packedGroup 6 0x221e0f7835c910b089c115830e89db07fc2768887110a1fc43fb8897a726053a439c873112d4fbe792836b02e64fbaa6bc6430cc12176357885c90931e7c3ce8848a9ab0c9421fc20901f60db421f54cf808a0452a65c50d0a1204e41ec54c987560e9c28454c184560eac3668612a90b0b5487f546da2720f948985469856a1b3aa32c18509a5513e0c281c8a85b081454654298db231baa12c57103de1442a11c6dd1589506e415830082ab03f40aa537b8b5a4dea419c5c510655066011801f0199505e09d831489f72e545d583f10c7104a609484faa67b15bc99e5411a82e50445e9541781f603f463c541181fe301a419c38b10652e565ca82d505d2440aa05cf7b05a63e5aa02c7a90b1613b29f8c59306e202929efc1ef06294f4e3f9892e89fb1ba427e533da6824c925cacb9520f52eae5d5933ca65716942b7525fa656497a9e4c3fd07e2449a9e3d3d3029d4f0e07781fca7730db405253a7831e061c26953a582760c4a9d0cac3092e31ca9cdcfed244e0f94918539783ce17aa95ac0ef25691fee101837111790f1e01d83c72921075601d83c7000106a60ba87fb27e1052e07d814a82ab06a40e981aa82a305540ea8150a727076c0d2502385a6408a9bfc2e909ea1ff29bccd97178214846c5536f9586126c643536795920c7455a535f97060ca467e53558a4614bc5d0535188ca0ef299fc2d520d14cf683982d521f54c562d48766a6274c4c20083f31edd4c4e7bb83f722594be60c7835ca5eb3ddc2019148a5e70e5c978c8bb0e1d0f2e36a83caa4bf3f9492f8fc0a5b7018428383daa56b0d3415f52ad8a6e5042954cc871ae21b746cc528d8f221e24946528f96be4332946c5af0ecd49b637581232579442e884910b1ed544d689a926d1ede0f847b8526d87de0fec89351359eee44b41f29134a2170f94885520d80663dba424d253022502a61f883fd241902969af92db1091000605480010149481e07582bc8217042c00580a6a1a7035c3ed4771844e1dc245fc035117d427631194689be31b0c6f845f5886617d2416c5c71059206e311881a879b187c1e6509985ce4ad27f1c61f29953f3e01890d29ee7081c9dc486b8a3e21aa6d6c6431b591ff631487fc9ecf00f4a6e4e2b8c4238aa7a7c57b28353cbe0be93929797170c9474137826e2f2a433c12f10cd38260218e089e4b0daca164f1b8e7250a2786c22d24d93bfe10a94049ddb080c9bf4edb842a4f0a763c5a926a9326610b939a991716ac64548c9873a2322445c21d111521263db88488b9b173464c4eb983060d72038c4e500e13a9603b866b04c93a4e2ae84289d07012473fc1c3023539b6929811a8833106406484829c8f1c149ef4e1b8c8619143d04deb830a15b26e9c2150bc9373e6e7840307d23f226e7d22b07d63f7a6e0c06107ad2cb659683f707d6481a596cfcb07be3f02583c1ef03ce0722264c01f026a1322249c493160e125c2578d54960f124c5838495165936b6339862b0c25124e25684ab09262c226bec05d03f931d663a8cc5895a12ac24f8afa98eb31d459684a115f131d625784a31a592f2e123831296bf13c427a90e296b32d7c5e58b5907d23f125e5cbcb16bf0fdc5af4bcb96b23eea5dac3eb22712eae16982e921312e5616982e921392d7e20183eb24152d661fa83df1f9d22fe45f806e96ab4eac15f492f8412053a496c92d125e184a43dc203041a0824538486390f6218a5a2ca470a42297a58fcb1f1672316407d8b7c9673040407e8b54963f2cf45e580ff17c921e625a858121ad21de1b0836317a121d634180930b6a16b4214485d8d5a184a41cc5a3082a4f6c413c5e903ca07a42b7879109092096048856508511ff6021946c8fdb1e243c887668fcf1ee438d47e5840a069a1e1c633078501c601f82e900e11f6e35e82ac8f3300fca2743dd87d20f723c9cdcf18091e2e2fd801707811b7e319804d07811b0601a94d089f3139437143dd8806173c2e88dd307ba3702271c21d104e223400193a689bf039c02281188973011c1e044b78442185ca054469864a10fe0a787f3072d10de2c98d68879b1d3c36f43cb8db235e21e2c63300920f0212ec0230225088e073811284170edc9e480a683db08443db839b25b64d7a0cac4b907961f02082c6310781030601d823280ab039c15f400d8b96173c2e68055085a003476d93790c4a2d7c77f8f2f086e10ec7928e1b020a16e42db819303821d1c723804103da01c478683ab25e64cf475286b9087d01c635d94db2539015602a8edb001b01c40608f25001a1e4c3c585cb0ba2031479787670e9e35d46a184991af103160238631167103060238825018901c60388deb1c36003406785cb1626126458a40719bd6386c00685d1019e2c02006c00d027e172c2e780c11c8e13bc03840df8f8e216446840c1801a04fc2e585cf255a3c3426c80718a8e3c6a02ac10500aa01c49d08eb880e301c478d800d027e1e2c3cc83171fc501c602a80411c8e00f470d878b0f32144c38d93a11d721c3456282db078a037a02ac625076e213c45280550d7601c406086e305d20b8473682531d71030600680550d7618941db884b10c201c406c84bf027e0f32038c00d027e172c2e780710e0e4cfc78d8539282d02f6024811880e3391c02a86bb017a18941db884f114a214c3f0800d027e) (q (ReplayFast.packedGroup 6 0x56063698abaaaff150c56286dd1aee12bc58b557da74a188c96992baaaf72cdcabcc4af1b394a5e097816482074a5c081557784b205929c0c20d2702034aabad2f1090155ce3238660aae312bc675556f8cb21c3aab6c5b11ba5549628b8a38a5e30f6c02e8484a5bb4bc41cd4df987022b6e34f876e959b0c9418f8df8905f012c1de43dd8cfe108a1cac73715ce1cdc55f8737159a2a5c4178b29164e1ed439c8adb06c20c9c1ca884511124b741ee85b304222c9296ec737159a4b7454b43dd87ba16cc5924acd8e6e20bc5948b270f6a1ce456d87270f1e0d8c98b8173107e20c41a382a1157e0c9c1518acd2a4a29fc21f8b1b0276215ca9ac24f06295496196938a905f1cdc48389092a4a20ba553d37d0b6a2c942528af6905f54d439b8aa7164e1a9c3da87370e722b6c3c287270f1e1c7438d832f157e2b344178b1b0a7a12ac59255358e6e241c48487850f1e0c5c38e95258cbe197497343dd8ae62f2c588400d87ba0032a79c2170a8604363de85ea820f04340018106a8f308740289479045d531e1b28c1c999b3334a7951cfaa6a47241ef91ce80e3189c03854c38066530a84cc61f21313f8e01c8fe290d715d4435537983824de29fec2072a494cae39b932a89931bf426453a58c4603029bdc73726f54da638293a486ff0dfc9fe52138c3e4da23e1c6230f850e7e27294c6832b0e7c0ca466781b2199a828d051088a1134219903c968b2d14222844d204d2d168e58447206124c64988b45127124c690989310a4e28fa909c5390a3e24b2828d051086a111c9095051a08e10bc828556b811e0d440778190aad3190c3584d55894235c22ecc3f523dd127e2ec849f091635520a9c1532acf1fcc1c955658b0a16446b4556389ca40faab0c4e109ea41d235bc6b72a0d4d561428768a2e719a43359172912f03f444b504b889a10cc82548a9aa0a4d5235bc8a90d6d520679d83e31e89435e04094808f3b13bc27484d921ad1a2e3cf879d0d15557e8a084e520f143ae028805321d5557685184e121513f6621784451fb1556e27a84e523855566aac8f5509c23d6aaacc4f509ca3efaaabc6bd0dc94de60229378aaab1aec3725553a2561394838555189fe2d62aa7c5230a5e289aaa6c051117d552e2a7854502621442aa3d547093e55262558a10aa8f28342508a5aaa8b43341fb8f60aa6354c47c283f51f1554c62019530aa8355047db954387ea3eaaaa0c40307ee47a2a9fd0770282443aa9ec47925c9546e938816ca47f48fc91084d9243548fe27584e1247d1b36366951aaa7700fc7aa55398c4608da9d9c66b00ee4ecc051457b8af6344aa9bc545263154d61fa83e9237d27f607684ce86470c8c4fe54e9a1ae138486552ada55a53a45d2852f1779541e3da839a8647541c1958322aa6734b41d78d70a0930f94824553187ee460a9fbd4e9255a2e0235bc7b50d6d4f563da86b711524c22666cccd06ca0dc45ed4ccd99920d8c60d49fd93fa24ea5efcccd06ca0dc45ef4ccd983e0d8c666523786ce4b649ea93f698c32a2c57748cb8f3e1e7433e826d2a02022c0fe445198c248dc465845508a2484aa97c369195954a629d9528aa5b2bbc1b98ab4aa574adca07552980da054298dc599263510fe293843e95172a2c546836b15ad549e0f385e697db0d9c1b48bec835703ec0d54a8b86ca0dc45455525841207fc54655238ce61a82a90d0a1231a0b4488353b98b1a4ee2a8fc69b0c25547657584a515c5546e07984d2aa3316943b35367a6ce5464576832914ed5466192832715094d9e5628ab5065629ca569cad326ce2bb2569cad3064e0c845584ad395a62b12a8bc4b1094e3352a8ac6d50db22c62a89d51306de0dc45445513953e0db4563551183ca17a2032c3d300c9543e10a85eaaa1b080c1b6922ca9d314eca74550b8032009405b546f802651baa84c1e7062550963c887972849541e1918321123d27f64fe831f138d4f0e3cf879d01d64f0aa80c08f2a0153ce5f38cb106d633ea9bcc0e902290bfe09182fea5e74de4a7992f3177553ce29c85271b094bce28f8bb0a20b41f416a9104996753cc62f8cb306ce2fa284fc2d3213d48b63d892f29f9748b420183e91f9548b67f283eb24594e4e2e39392aa0b54141fc84051f5554168f483fb1f6d540e1b98d00a6ab47f48f283fd1f652ece5d985250a7614c46b24bb3a6aa2ea428b8bb2aa0319f4136535fa6be317aa7fc64b07a953e62fb94f8a9fb33fc5f4836b1965538e85082d52319504e59e8373170d5036a06941297c30d841b6836f17c110fe092843e83570db4a7193bd035553ee31594d6a9f317e43584cc382ea05cc66154f784060db4a7193bd034153d61b6836f183d53cea798bd306c6314aa79c36d06c22f72a75c36d06de3072917c79f0f221e743c494ea810b48bc1f292228107021404181fca9e3004c00a80cca9df03bc1a682b8a9db01741ec54eb8c9a092a5a3cb4702022d82a74c5370a6235ca93ec3fd1e8126e61d5943514b1248e93e870e89db1634276432392460c8c4dc54e786da4fdaa72c63907d62eaaa71c20306da0e5a9dcc3272771537e30186090d6121ce2e48f2f0e6221ca44bc1ff112e0e5a45ec0fd04120dc42cc88bd112f210c42287f10ff2225aa6ec3251589536e0f3850c910f1e443cb82b5110e0c529c9c6e9288d) (ReplayFast.packedGroup 6 0x170c20b8d4d0a7a16bc69d885b9aa21b4c6a94501881a00142e285c110b6176c29e86611b5e3b643d084450a02344c2708f0a90b717142e18d270b6e16e42548aa68b3f17142e18d8f0b3e1804002853d0cc1167e33d867f081a00142e485c50b8236bc2cf85db0f4235ac6a78501082e3c2c1dd84e11db1167e2e285c31b1d15662518b24881b156442d840d0c32001495083bb0782115c017804b009a167c2018dd71b7236f42fa888a90b7103400285591b6a156442d8403000a22442798e6a9123103435a874f255e21f44484db5885a11242269285008e3852206c3f5081a3a6a2acc3f51d3512f62748ed4881b12f4216855908ce118c22c8005081a216c27984031cd5216e2018de4881b0014206859f880636d2206c59f081a100c6eb459f90b621f42018de50b8a170c2cf819b1cd719946dc487f90ba12042438089019600b242fc7bd0bc521561b893a2903739042778f148d1313a42798e3e8bdf1eec3b5459d85ca1ff2209c03b110102062e485c5010219c420944bd800a0fd420183bb1b99001625e862d0c6200147968559880637ba002c62d0ab200141e7cf19080237a211ac7bb0bc500162ac862d0bf600141e78f0b046a0ef21e7c3bd002e37a499a83eb077313fc77540058c6618b42ac8e6b0bf618542e485c7085a0ee4344845b08ae3864791803b0b3a1d3c785881b100a203440488550fbe21fc44e92af0d1e17b427985ef095e39140518da3000a0f3c775481b91164b1472282df01d204640b08eb68d1310b477e86692b72217c42d9287101e1f2444d92fd1d8a1a24785881b1e461d3c944481b88ca3864ae395c88d1317142e386bb2ba612ec2618f2309ca035473f8e448ab318cc30a83e908060ffc35a95d50ab208d41de842d1bae1aec2e285c72b721a2442f885b101e1f2425d84c30dba000ca9c8dbc8ab318cc6de8559085a375cadc92871136206a344c6692b7249fc34445598bee1562aeac3ff08060fa42fb95d52bb215661de80131ba237842ac8ddaabb317dc2fd8dd12bb61054aec55db87aa378427f8ddaabb33784a358ddaabaf3c1c27f8f14abab100c11a95d3077a115c6f255d388921672ae8c047016d573e37c871aab9b007c08a55cb88f653b2ae4c88b24ee3912ae3c03b1116496472281c31d89571640793a4ab83033c6e655bd8cd64c82a55c0451c6151f61458edea8df171c688546b89fe1332206c5c90b8a1032967c6bd05a60aaa957c5c50b86570225dc5c50b8e1aec25d44bd897a4abc1fb83f51bd14abe25e8ed91d37100c6e644bd8bf218ac9678edf097a10b422684490866380c76a8ecd01123a347688e9b10c222ac95781c1038a38c484c8ebea55f02242fc8e8d1da23a6c434880f0fd618bc72d92af2603222c08b8e30a55f04fc05b802f008a38c427282e929553a6e35d85c50b8e130c06c92d11c6112f696784bd10c73b241f58dcc8b3b17142e386bb09ba167443184ba8b3b17142e1874f09ba167225ed2cf0c5e396c30a95bd1da23a6c71884e505d212f401f946a9d374b3cade8ed10c563b7c3178e5b0c2a17dc6e68401006a3b4c96d93011c063a6c95786bb0b8a171c94388612b7212ec76684dd1daa070422f946ea60300d435d85c50b8e033c9d28805101a21843ef84c30016028a74dc0350d7636942ff85fd0c2a170402295c5100a4c0475f81bf1d3600b4041815f299d3a6e073947d1d3557162ff85fd0b8a171c94388612b72130c76680d5011200b2aded2cf2b7a3b4c2008dccab7f12bc95d55bd8bf617dcae252cf8c560fdc1f983df2b7a56fc6f0862f0bf617dc6de8dd100864b3c6ed95c589fe0f6cae1c01f26694b3e2e285c709c21aec96788b2ab831d3c2ce55bf8c5637ba967d2cf097556f62228deeab7710b41dd55b98b921714334840a881b01e420655b78bb614f4ac644bd8b8a171c06c84bcab6b115c41755b3a50601fc13381770f8156c6ac38399041201ba361c6c3055956b6a448484ab570e4437d87a0860b024c18255a580c656b2a36c2170bc9495668b84af15e5460e92a824aa303569417482d3212d3e168c0918307e23e129e4d5ab279251b2ad7c16109f556b632983d8ab573dec7b783e31ee156a6380850e97572eac56295a78a5e14ec5ad4bab8c720fbc5d555a5a0e20b5487c544da7560aea2abc4b30aad26ce313944c9337266c51d8a6f0db226ca4cdd42314721b544cd54238da6508aa1fc175287d1b1636486c50f4144ae26e912aa28313848a054419a36319436a8d1881ef01bc07b94409d674b7c3a0868306b53ac67598eb103f9568e10b87bb10ae14fc94c85e70b4a1b32ad0c62b0cc1567e3fb88410725567637b86f50c253dce106831f278a3dca0a7d3c5029d566e3b4951f8d2a547a8e9d1d309c24712accc3312709565e0fb8486a52b196c94a88d089fb049429384fc8fe71fcca83533f8f721d9a876d33f21d9565637c850eab270dc49df44cb899615c2ac8c04726e553fe1ea94ff2b1f193c3d0558d9c361982ac5c471020a11b2ac4c7bd0a86179a9d0d3a1095e125455c557f8bee0f026fcc2150b6237e42f2557b865a49aa657c36906de32ba6fcc5b11bf255fcabd5587841a0e62ac1c5fb078155ee2a1957b2b060f2c6465583ab0654562579514ab0712bc563557faafe560c25795858daa1b4c63c55838daa))))) (q (q (q (ReplayFast.packedGroup 6 0x349c50684ff098e131468a887f19c652aa6a7c41b152a170cae08af8952b106c54a84430892112c6738dbf28f912ee76884dd09762184455829305223afc72d8d438c4e13743a982e52aa9339e70193831c3d2a5620d80050776140476a8445088e3ca41458e149437493c70c486390c6106c6a948638836218c45dd46f0b8e367a431c41b0a0200142e383bb10c622ec57a84af1a4122ee2e388bb0a961ef42f482150b8e128c1d78a950b2e3b5245dd4f30942362a431c7070da6152c10b85e90f76212669284a11b191f262e385c910c5106e20d8849082a171c2e48b03095e351a3bfc32b1245106e3bf8849082a106c29e8b0a88371f243bf8849082a106c28080050b9217042e18a1b1aae1c5469e8ce71b5622ec78384e109ca3b545a98e4091770ea445d4ce78b92170c42484150efe355c69e87c90e2a286c20d83a9000a170427884dd09e636c46d28ed11177159c2628d4e8f931dfc42484150a0210340028d430b9214f46bf8d408eff212420a85010a26103400285c90efe3c8c673853f1afe336c5cb87c91175350e2e485c31afe34f2673c5c90b86339a3bfc849082a17242e1877f19cf34f436c8c7099c713d42798ed48eff1c1c42484150a02144c20680050efe17242e081d90a7e316c5cf8d4319b62e5c195922d0ea6096475a4b9f8b8200143838c5b081a17243698b9f19c60cac6d3892307d6339a5cfc5c90b822e7c62dd3c10f761cdc0f5958c90931404289840d0b8a15644248db50a7e2e8c62d8a7f095e2eda62dc5c518b6376e6c984af165136e61e8866098b710342e286d91b72369c1958c5a9b7310342e283eb00da339c491832b15cd248e3bf81d903c21ddc4914ce789e61394aeb8ee6974714fc289877f0b8a07643bb8d6d1746339c19592dc91773c2c19584ff1b4e0fac77547c9881a574c25d8f2d0f921164230884f1db238643128f668e1f1dfc0ec877706561c3c45d9506909315642e285c30a7a21245924db196a636e471d83eb09fe38ca6bfcf2309e213cc6aaced90cca3912424c5c30ab2171429e84af1b1d15662e285c71afe17142e38d548a0317142e385010ab221246bf8d55895e2c6a424c5c90b8e170c2d184151a89156628085c50b8e354c42485591a39354e2e385c3154f354c68f48498a0217242e385a5154e2124431c4a11a8d212628088630aba00141dd8d550ac6176c2d285a7154e17742e3841f1b6211f4a6b86a129e6367c6ed8445089a3b4470184e51c6201144244ddb9dbe13847884db18b82171c24381fb0f421c446cf8daf8946368659186d31641367e2518b0e9aab103477583df1db12a9e2e38d111a4a1b7463348638a0217142e385c310c6347c5538d1c90c714042e385c310c62a9c6a9c4a11b092a9e2b285630a02103400285c10bba176c1dd8aa708f611e46aa92db03fa354c6d24d558b82191c3278daf0f412a9e2e083d529fe191c6d748638a02167e2e285c70ab312846bf4501881a00142e285c10b8614042cf8aa71aaa218c2118429002a02349428ed91b4a36842438d9f0bba15626d0c5c50b82170c3c487912b1a14f42acc5591a4d218e22b8aa70b3e17142e18d4d081a3b64002853d0cc2191c4314d55954e167c280840d000a07c404884290856115c76c8db50a7a343ea6b86610c8e121a553c59f0a0210340028da11a1e07c4048842b1bb614f41ef8aa7090e535c7754aa78b3e376c29e85011b42343c048842907ee10ac00284ff07a236c46aa8661154d376e2cf8db58b8a170c6a64db189c2376a6d3c77f03b207843bb928a9b43167c2e285c30bba35366c784af1649343e68784ff07be0fdc6e84d0f8b3e14042e285c11a1e4b7c2118d4d09c2344c2238da107be367c7034d4d8b82369c6cf83df1dc5343e6a6859f0a02103400285c50b82170c22f8d5509c23c2c6d38e0f1a1e376c0678b249a1f0ea429f853d0b620974687842b1a06367c28881f729ae121a6cfc50708f607f26aac5c50b8635a429f85b1022d3536312859f0a023534216845f1aaa138425d87c9109e4a941db803d1be535561fb8dda9a9b171496f8429011a353471d8e0f09ea111c6894d4d8c4a138425d87c9109e3534223803d076d35362e08da103fa141c1ef8e06954f10347858e4509c212ec3e4884f254a10b422392df1c31167e20685631a9a167c2ed853d154e00142e0958d1aa70fdc6cf4aa787ee37a22cfcaa7084235346a9855d0b3e13d42708e3b0b864b4470793031bb5167e6a9859e954f00142808d4d1aa615742e485c325c62a9c22284471c3e383c27086a10b4a34f26a9c5c90b86354a6a6c5c90b8635346a9c5a30b52105469e8d590dba31c26a7ce1b0c2535362b1840d000a17041dd8ed91b4a56dc63a4d0f803200a408a425d802a0972686cda5081a3b6400285c1003200bc02280491c06396c22686271dbe1a843b2875f1d7e563470d82e50e0e52f49494d038c8a1bf4309459f8b86355468a45018cee140420d841f0b3e2a9c222840d000a495c300853d0776198476c4aa78b92170c68485a50a7a340c448cd0f0da634322cfc00507763b7c1fb8dee8a0319ec33b867f1122140400283bb1dbe36c42e0859f0bb61e842828eef07ca37ba2cfc5c50b86349c6b485b9088e13d470f81c11c951406448867b0cfe1804002859f07761402448c5c90b8a) (ReplayFast.packedGroup 6 0x1be437e85df000a171439f85bd1452053a2efc0810b8a1eec2f185af0bbd1dfe2e485c5117a079c0f48217042a143caca8797090e34ec66f8d5117362ff407e85330efd22f608685eb0f0e1e243dd850f2b2e1cfa280c081081a140242dc3710d9f02749df44178b8a105c2efc5df164e128457b45df894617062578d288a033c641f98ed8882f36d404085c5082e178c3de8922882f17046da8081082e17ac10b85af0b62171428086cf176e177c2988de08d9f02042e285c7095e2cac58d8ae7152e29fc37c853128660c5c45e45df964e01b45db45c19b6a16bc2e2885a882f36d42d78a090102103400285c50b821e243c687bd0bbe1cfc36780ed090e121425784cf07a235ac3308416941302042e281e9021a17ac491c7bb10b71b3c2578d6b1b261b4c6ca473f8b9217141dc8d3a8d9f2c4459486d31655105e6bf8f1908ae13ac76c414f882e184a040c5c50b8602040a78d4c8b3f3c2c27084e51aa90a4624084830f2e07dc288418d8dba31f20a7c85b0102053c00285c70b861b3c0c683ab0b3e1cfc6c48a6305211cfe42d814f01021b3c0c6859f0756001439f8a090b52354caa382908e7f02040c685c70b8613fc5cb459f8b8e170c242848103e213fc58e8d8909463b1c68f418d8d9e216c040814f000a170c50d873f074e0634242892303e2298c2b5c7370ae106360a7885b01021b3c2b585c3031a12bc2cf85a91661167e0408c74831b053c3c885710312063442d86ad01021b3c50d873f07a60e9c2b5859f000a170c52d8d99005a16a41dd8d2d2a66343476884e51c61286e2b585c70b8636242d48aa68d9f02042e385c3172e053c5d180050102167c42d86dd0b861cfc1d386cf134a248a367c0050102167c42d86d3029e2c142b98ba30f921cfc1d385050f2249d436784af14351b3e3c881d90b86365c52d8cc7182e150442e86cf1775286e3c881d90b862cbc4858a9915ba150442e8a810d9f1b3c07e8a1a974700140a7808110b6170c1d58b9909fe1314240885d173f242c2578a5a9733171c2e18b979b0a12bc58e4b058dba171c2e1856b141213fc63e4a098902120c3c893ca8ad715a42b5879127ad216e0408492904f17d496247c9831e4e322cfc0810b8615666b884af16250a46262885c8103053c2e485c7010215642cf82911a7220e46cf8d108b3f167c2e485c71a9620e4424429185221ef42ac8eff29e602040a78513081a00142e485c70f9207940f381e90bba15bc2b58d7f0f1e1e442688719090a0c445cc8bfb19ba327c18f88bc8f93156414894f30f7a02042e385e90b461f245c584a117611f2604082910f7a156477f85e90b461f242e38bf10942303a3e4c005052215642d183bb0dba1ef477f94f30102053c2e380fd18ce045c4488e308ab302042ac459f8f762e5a148c0810b8e0a442cf85a30b4a1c3c6cf85c71b5d1c3e6918d250da634422cfc5c50b8e36042cf8d1d0b5e12ee6af86d31b050a460408559029e0a449ec88268523020420680050b92171c3e48d051a7217242e38d490b8235fc3698c5b1a9502060a78513081a001429f853d09760204148885b0e1e35fc50483b9173e2c2a504cdb909011c3e002840d0a26053c29f853d0976020414885c50e1d216e002840d0a26053c29f853d0976020414885c529ae35fc387c5a31bb610342e286d3177236543878cf4877317242e2885a852317042d793c11afe07a462d829129ae1212148c5c90b8a2c146a88b9b19be01b41958da6810312ec29e853f029e00141dd829126fa1eec04083b929ae28245cbc5a52a224caa504c5c90b8a17045058d0714121204242850507a207ec97387a0877312ec00283bb081a3b642708f0b07be0ee2040c14f1122020254ac4331dbd224622184e1088e10bc27a8ef91c1638dc9bc8ef28103053c7668433086a3b7c0408e02852300141dd84bb0a7a053c20685c905221e242ed8d7f0cc2191c240889109420ebc6ae85951da90a4625d853d0522218e43194231a6d286e15093ee9247120424284ff07a207c4263857090c71b4ca144291800a0eec25d853d029e10342e485c5075e3b647668433086a10c476f8e031daa53ec14885bd038238c42728ed109fe120442d4291877614fc77f8081852209fc72d8e8b01024a9c980473fa84a1202280cb11095e35aa263c73b0e7e184a25dc53d081a17245d184bb1a8220e443f8d1889771034289853f0a7a2e8c2e4841b1072336c5cb832b1b4e01b4580441b90fe49520a7c5130a02106c43184bb0a7e14f40a784c710ff12842518b14898f1404002841b10c612ec1dd8ce30a2614fc29e814f0752128425183af1daa38c426e844908963b4476f8ce709fe03a433b9473008a4b8c262890f10fd053e00283bb24aa338c0a78b930db22d5a0a7c40d03b207843bb84c719ae53740a744c78db2248c1958c568977106c280840d0b8612ec79184c71db2110c2788d14898f12ec20680051436140420684bb1e46106c00285c30896345494284f30096391225dc41b000a0eec00283a910c6106c54a85010976131c2e1841b0a0234542788e1526063792263c5c90b8634242e28d27141a353c27f84c7098a345443f8ce309e201147204d4f8b86345427084f11e0d12ee54a8863083614041d480051daa353c7018dab1da212ecae98ede9b5717242e18d090b8a)) (q (ReplayFast.packedGroup 6 0x41022f8c03b104d0dd6825905f086a48d219ec60b0bfa1a8219dc6010bf21982156c6fb0621036e3c8835880af05fc0e34009807608bc40292831d4a0a5c3358623101222744118811101e087c1e392bb04021e9c06d82450012015c45d880281b717c431f82ad112a036c0f1409f86f2027c1ba874d041a4af2007c8491cb201a410f8da5071e0e141c888b7001e0cec75e82cb184630ec625898d05de0be417b823d1d5a096430d8dcb1566314c1188035041a02eca8386a727f21ed44028845107e078c449866f2b650cee00788491cb209c414382891d12380476e82a9a8ae4a0c40293a4801f22dc4248e590552380401d82d3001d0aa6139828710b5003e45b88491cb20e3c00783391d12522413a82731d963b7470086690882188c96294a1264620341b5945a801f003c1c8838500d236944248e59116e0cec756821f1d7a09c414382891d12380476e834129424b1497d8805101a0a643ea82a905f208f43e0899104b23b5c6e589ab0d665114ad842a9909239641438e01294201a41c889891121003e1c8838500d236944248e59116e0cec756821f001e0a941548c21067a3af4138828705123a247008edd04c2188c9628805111a18ec12c8ed6867b22dc1c882a5187a1e543c6835f06720d947448c4904ea1da219dc2ef045e308461e88051022208c5588c45041a02ec35387b5067a0ab4003817701b609140f187ff0c7e2114463833b2b0d0cf605d820d0be21cb435f82450f06224c4638057107e207c3ff9587067a0a7245bc8491cb20e3c1c88e991c9a01f49f082bb1d9e00ec71786b9116e1394174813f292e26ca448d4791b9521264248e9900d2094c75682ef071e0e4414088911d7a0b0c61d48bb8d7e4af2424c84904a63ab2448c28104de216ea538ebc909301a41c783911c9a01f4a5f8ecf294238bc1d180d909ca00e41708dcb043e01440a0943c903700e40cc80a68f87111c22190628eff19ac3474777844201dc3e0473f819e0f1a387c627297a5552344c0d909ca1aec26045df8c62388a2e4c45b2ba1167e0c282150b4e072a280c5812799131605a8472897b12bc5ff44bb8c8e0f5220fc7bb0b4a178a20bc5a502391036098840b8426059a1e7cc17095e2a621dcc0fb18ed07861398c2483b30e0c3e49435082a16fa0d5c18f0e860d620c6c3250355053e0f585e8829b2a3c2578bf6821b34cc2578afc81031abc1e88486800b0534040814f021a178c2d1800507760ee20a7c08107720204086814d03b21e1c0a7800507760f042d180130bca079c287818d07b1053e0a6810d000a20e41dd8005010204340ec87872992053c0a687bd03c1053e301860707a2053a0f0c6610a0107660a6810d0b92171c1e781d90f7a35246c588391a4612a459041d98102053408685c90b8e178c2d181d9160634142548d4683b3053408680810bc616942d185732a1e077c3bb85c703b22c3c6008d111ace216c67241d9829a02042f5821703d204342f185a50b46543c002840b0776078424286ad0d4207644488a951d9907660ef81d90b8e33445f88b8b06e23bb49de931a88170534040810d0bc616942d185c710910f3e0a6810d010200142e485c7081a105c369840b0bc617ac2d281e91a960f3c242440b882e1b4c0a6810d0b92171c3dd8d4b1072102c69243cf879e078220bc5c90b8e34e4086814d107222ea206c707029a043404085c70f12178c2d185a50e1e367c205c7070da636842548d8c879f1054942804b0d12206c2ae83cf09de139478243cf9c7e136471d41e183c213ac27484d91daa157476841e19da613842788f050aba3c520a6c081029a07841f384011ba1078677283eb1bc105360a6818d8102103432383ce829b170c2e4814d0b8e3514040800507b2004c0c694cb0df2355c2e185c91a7a0f042978f0509c23b4a0c6c3d90026020400284b307820634aed83f71da5053e42e8481090e107c0fb95a90c2505360a6810d173213141d58081000a053c0f083bb0782105400c885d090107860f08ed307be3b920f0c3e707e63b220a7c14d021a2e6426283ab010200142e183d1029e105420f855d0776184c5068a2d075e12f4769414f97320f440a6810d098a0eac04080050b9217140a783bb078210b400c802f009a21742638613090a198c0f8856f08c6102c2008ef71cca078478f440b8b9217146eb8dbd1bde07863e1840a829f063404081e0829b04340a6814f082a354a1dcc18d03c33b4c1fb8de0831b10041f98dcc829f171c2e1814d021a286c0c68d60829b0434040814d029e1e5c3c88479287614320a7c14f021a07dc242841518e9053e040814d07a20e9c08680050a1a1e3c37e814f090a107c20a861300324a142808081029a0f44002850d0df219820a7c1f108f615c2086c5c50b8604346a6414d8a1614240fb8797090d043604085c503be07640f085c70bbe053c6788d830772360408694f3042a2eb458d8c0d1abe14c407e806d06e2053498d43b98b8e17142ef84bb029f177c20b8081081a00140a7877f0e7e0ee41e886610b3d1cfe08686f929b5053e0a7873f0b8a35ac2508d128e7f020420b850d03ce17ac3c4810d0bca07dc28485df000a1cfc1e884850cc2115c280414f810217242e287870f2e17ac0f4814f090a34ea0a7c081082e1e1c2f581e70a160e9c2f1950f0e02) (ReplayFast.packedGroup 6 0x19fc2b1842885271b14269427b8aca06c42dc4263813a041a12bc55d09a5090616982e505d242520fcc4f523cd06a637d9598832f1ba4291956e82f30d8c98b40d98b0e06a2008d52b10ad00260048ec302f2065c78e80111cc6036401d81f91d1e01dc120880d0fbe113405342418022398c0cb93a51e3907e600482711d85065e00482891d8503660048ec304ae002476180d902f30a1c70840d98022398c31180d9071e00247618193070605e4789874708aa065634795c511450046004801082f30e3c33586691d1e522477a40d983260364708838f00123b0c1c187651e3a187c3a3844d050209c47318e8f02f219ac9914179871e0e4451640d980120a1c761409fa8962f845f68bd68013027c71e838f07220b9c0cb8e63007e189c0048237100a202c40788a501b23c743a8909918aa26c46248c2b1e0639c474f80d70d7a0ce40ca40d9813e38f4173800902f20362004c35f0012003c3ca878d0ed61da431892a10f2a0d7c3c687690ed61d1c0cb8e63013e38f41738009001e0e3c0f581f31c22071c0cc8bc900e23c0c7388e9f1cf60ce4747419786be1e543c69355013e38f4173828301b3027c71e835f071e07ac0f994531c21027e004800f013e0f14731409f871e0e449f08e9f05960024007804b06be1e543c681eb03e6027c78180e9023603642f38f130ed607343a98c7b1912162405a8c6e81b30024007809f1e0603a4313838f07224f8474f86bd05960d7c3ca878d173a515478e87691c221d4462a803b110203644d88c4918560a94402880f032b389c747409f871e0e449f08e9f05960d7c004800f03f21e543c6879b096614340ca8f13173a3c743b4875118aa318c63d8c7f06c612d404f8bd5190a522493a41959a86189ca3388b082f30024062800e813f3b0c7478339045a002400783a500d21e541c7878d173a3c7414a92a12546188c33585f70bfe18b4acd8f170d7a1d4431d89e509c500260048f1d050a398c0ca8e9f008618a40048f1d1b5201a41c282d30d7a090413d8ec31102201440592831046229441d809f0e8e1b8414986bd06720aac9968263055e0de41bb82f705f219b4337829701ba065c79e409f832a3a7c169817900123c7404f829384ea3a3a04fc62900862204406885104863c4c405883b0fbe20144119283032a3a7c35e82d300123c746d48069070a01dc19c82ab265a098c98e82af05ee0be4336866f052e3bd406e809f08ba286c73e427b8012095e1448f1c848713c47b342419cc6002478e8e1104820a4c761424180123c7413f8e8f032a3a7c35e82d3008618a44408339100a202c6f89283114a3c0c98e8ef50cee51cc7468a1b29363c4a0cac38f0722065417493e11c7906567388f0309c20eb403e8179888e1ff2084c38f07050366a2c82cb25062014962401185023b0a004c38f0022138427a84f11e0638f47898e7101d23a7c06c81091cc6065476180091d1e522413d8ef50be23842004c1091cc6010c00884f51c7a13c478984e11e0603a47388e9f01b21af4310839d00d2087c6d483850cd608dc402880d10124a0c411888d0fbe227431e81790fb64b3c06e834111723844229945d00121a3a0bcc069047e3a940bc41958212398c021801109ea38f42788f1309c23c0c0748e711d3e036435e86210d0a0e74034821f0f2a0e3c3c6835f0ea249643b488051012208c44e8e2b1dea522c747866b06720aac446823f1859042600884e11e0613d471e80e909e23c4c0848179a8aa3842084c01109ea38f42788f1309c23c0c0748e831d861d447388e9f0c42114c0848ef529163a3c3bf881528b1042600884f51c7a13c478984e11e0603a47418ec308a61a147388e9f01b21af41ce86692425036616982cf076e398a008c621073a0e3c1208e8f29123bd433484390b3a384401e88c900f2212c429884f250e1fac40788a5082223440088e3d1116398c06c82e704ee3b0a06cc8610cd201a410f8da9070a05e474f8e711e061aec06c84bf2aaa15540ca888d0dc6042437484fd0e9618f443741799046087c35e80d7111a1f0412187da8023203c034821f1b520e145148e63297e3a7c35e888d0c7618fc31e8f171bbe014400880e102f2095c37186e50f4a1d243a7939f1129095e0fc81fb03d607cc16482571d6128a61c78391258a0b4c514459d84f609e4761859d1cc509062228240876f3a0c761424194c6398c1208e9f0d7a188453f83b7006e377a53fc66b0c420e74034821f1096223431d82551e2d09063358621075a0e74034821f297e39c403e8e3d1e0600f403b88c901b21aec42587c1250622341208ea494c70e3c1c887fd145b0ba41698e3d14534f8474f4a1b89c213c4781855d1e252826151918c8b9f173c9d649b38bf61a82146c6bb01b20a324d5d2530232046c0ac936c932319a4219868e931b07ac0fc816693131eac0ba8587277d1de63bc834685571af419c82aa924f1bec391455f8abe13322f8c6230be12496aad955c90c7218ca2049238d9a503a45ec927124a00b245dc8bb29ba2e4a45dc32706562d5a45bc151112308249e2485b885a0e9419e90509093112c22490468d8703843614827a9f2548a401c67708511ffe5bc8c910636315a3e1c65d0cbe184a3a6c74d204e10bc814474d888e10d48e046bf8452089414a46b3888a1f0a30dc44d088a))) (q (q (ReplayFast.packedGroup 6 0x4944974571874e0eac37486eb17f9147e3d387a514d1135e2e385c5147912ce1d383ab0dd21bac4a241158a2624ac289851f022a15c45ff884b096624cc53244b39096144c28f81150ae22ffc51784b312ba00ac00d8bf7149e160426b49338a26147c08a857117fe212c51784b30056006c5f084d78236135a425c51d19c5136ea0d883489af147c1d283ab09ae432c26d92168967144c2b8851f286212cc28b85130a3e50c428e8a2e8ae3281caa78a48822b147c289860f0bfa182c30289c70ae224b452081152862212a08ac5710229147e4a9851f0a3a24cc4a9851f12fa281e291952492fb254c4be851e93130dc44c4492b874e0eac28581e729921e1c2f58ce68a3f23d428f892b144e271c5038a409257147c08ac51300560e9400d83ab144e0454864484b949214cc513451f8966147c28980270036212c4958ddd0b5e02da495c51f012e009c00d8cdf149a255405b83710b46262451e484ba9e612ca29cc4eb1095147e29c85131446147c5eb8c5b125614b467a492b972e24aa28fc5150a3e28e25ebca270a562922511c5390ba6144c5eb851d096712cc51349c78ba6183c2fe860b0c0a336c513852d125914e629c893292fb53cc2b8493b87fe482a499c4b3145d247e353897c9233085c66345398a7215c428b852329e628e242dc3a910b515c62928517125514e62898ce317ae316c4e385390ae224644b245718ae2247c63f8932923f14cc678457194c2327c49d4539874e144ca64879707520eac28581f7091207bc3c78571123e316c5eb819318ce31f466e87af0a722984511849914d114e60ff83a7075212241c58539149e287452e8a650b8a05d4352872924da031c4be4cdd926624a424c893698cf144c62d802b0042009c00d8c670b5e22f46838a0498cf144c62d8bd719ba319c678cb97145d271e671842d138e33c428983a70756142c0f783a929921e3c2b88c5b17ae34124e3c513138e338a683c513074e0eac28581ef075253243c7857118ce16f2682c5b718ce24cc67ac52b127533c62898c5b125633c429c8a2e99e3144c5eb8a3899cf144c5eb8ce70a6e14ec5304ce78a26316c5eb8cdd926614d449d4a078a26377452685b1140e0e941d58a45067a3372671ca270c1e17f4305860519c614c44964ce399c62904513852f29e62922671c529144d337e5138a4d0a260e941d58a490a5629042d88a45067a281c66ec687247d336e66d8a2f0a4224aa66dc5150a3624ca668c4a91219332e254890092cb25942d88a14998f1eec2f54cb7a8c6561a4a9c9530a262f5c1d383ab0a16532462d893b03ce1e1c64f85eb14c1327e2968b9692a7144c62d89530a7231fe295892a92a731f42898c5b126614cc51749198a2653243c38c5b12a600ac0108027003624642d888bc92a714cc50287ef12a531f628989c7a9921e1c1d383ab272e142a48fc513074e0eac62d8bd7281e247c4e385331375319e1d385130756142c0fb83a929921e5c24481ef0f1e15c462d8bd70056006c299852d14ae288c5308ddd0b5e04544b28a15122a03f404e84091ff1316e1d383ab17b907d60fa87a098ab1bec1874c5383060d52616c21d007601e49d44b1b843a188c334941f046d1f3631487cc960b2c6c5824c2b85a6464a2b4d29f0ad1308e2168027003602da610c0350c463ba260bc3a5074e2cb2607c24b04b52ffe3de939094031e3c3c2871e93f31c744fac78f0ed1264e2d48bf691eb264c50083a5075223d460789eb8d3e11aa47ac9f911ea27ac25889f493d7264c50089f911ea16bc25489ea8ad70ea41d5856a93df04c45ff499393de1b744c94c0f93d627e425488f4981b16945fb4c018a8e41942884bff874e0eac29f850a97fb2704a078a408f5f1ebc53087b314d11ebe3d687af14b925164a2940f12a92fee88082c922212fde1d483ab29a52fc6253849114392f865f085990b2628ba5f0c9530b1625725eec1310a152f5e37c94c89793085cac44bb98df214f4a644bb7a476138490e44b3875614a4298852f0a2e24cc53084b314812ec610b85e8975b06149ee4a598b2a15f452c4ba3a4463f0c5cdc3f124112e6648084a914692e5e29c8521172e28e437c8a26972f144c29094c9144d2e4e50284a514692e2e17290fe96e74ffc96c4b6f8d9213325a4d399105e0722593c213280d2c6e1b8809e960b027c5f08df69607084ca274ae7802e00540da819095bb0b9417382cf20d52ace3af87590f412a9e1bd936a952f15dc2c8858918052a5654a900d007a44a254ac03b008640f2339c6730cea1e82547d07705a6426a53fc69d0d2e184a531d411169204045b14a2da9fa28b45ee8371199528b61b194c6945307046e94a1b943644cc217913c94371114219912881e703cc94c486f8f7a543a40ac81510de0c7c18d8c5e93cb04d437149b18e164522440cb8706d22dca437cb6306322e0a428c373196d212e26c91c2902b31145b78325192d1d2e27a84eb21c11d26222843324211b8e37c850c8dc313bc866467980f2028a336c2170bd5199e38491128c7b1eec2d785e28c4302ac12e459d89b6199a133c3390cf2099a2b1d013033641ea2aac45d1c4513f695b885689c753641de44b382621be42a0850c88231c14a0b43b78aba1b321c2d4ad28ad0de63dd85e685971d4437042af8ca6093c42b824a8557) (ReplayFast.packedGroup 6 0x25d2352c22b04520dec629460f92fe0e0430786418d3e02d435f460f91ca12a44b9460b8456089484982d320d918163bc8300874b063c1d245fd81fa03fc5e645cd89fe227a2b8c521109515ae0e080891189140663b84b11575040e174888b007e040a26bc7970f121c6a25ac6f70ca9122614381ca88db2cb41d9c3f3076510261b78bf8876b09c41ae43b388020f9c7dd43b189d6136490b43ab8b0216642c68d9087530dac63143a7840a080c1008ae8874b08ac114874306b90c8e2c98756822b04541b7836d1815045663d8371179d016643d8392805718ac3504027804e3eac1f891e8804f0f941f18fb6804308243f9892e80370c8c0138115182e006c25780210a862372010c3230956016200dc01b027e00ac08a8c1702320c8c2578021004e0e941d383ab12022d6438c892487131ed47b9432386462444036838886470c8c01389371222150c2568a5c8713045460b8021004e0e941d38b590e323e6c1ef8f9c8043009c08a8c170042150c1c48a5d095a24421c4c4ab071104a637981288713045460b80270042150c02cc4af121900860108937095e2372010c059062e009c1c4825118aa183c010802b057d0e261d383a516b10e1e3c8876a867b0ff48c2405991ea0c7c47684af1389008647a831f067a23b401084ad1381008647a831f067a009c5dc89bd12660eac1d487c9137e0084302824b074a0e9c4dd84b51efe3f247df80590c820f8c1d983b1159a3f7c12a8f74867b23d419288e9067a23d4192849513590cf619e88f5064a0c5c4b58999074e0eaca07899f024a0ea43e484d7004e0e240fb829104760eac1d487c9134608241c383a7076a20840f18175128612043c489ad0962269c3f784a9132d0ed614f86a713590e261d483a709050cf647a832511d202ec4b542918df60c4a013c027022a0a442a28c168523009c1d383a907560a44249402793361aac0138a13095e23e2191c115182d009e2368b99004e1b644d64027804e0e2419183a50752414413a8289091e12a41d383a9067a4cc40f8848311f90cf625488f0804f0c8c19e8389085a009c00d80b704e616cc9db89dd096223c21c4cb9908da1b4c19e842d06460e9c1d483ab13ce1f242de885b038a123c51284810f2209cc6ad433d973210b423683a507520ed419e84510da609cc14383a707562e641c4856b0646279c4dc84b5149a503c307802b0812060c15e835488130ea41d28c2308a10e2621683890b2a14044b343b597320ed42b88289051617342be84890811173639c8bf70ed61eec4be4489876a15c41448275266207940f881ef173212d424487bb0bd112261d383a90756129452085110f2e12242478a1c8ae30ed421683a507521144013801b04e64edc05b43b597ee0c8c1d283a913b20ed422882870edd15ae1d283a9075648cc90b843924850ed65cc857d0646183c01583a707560a241458285081212d41da89d5281e0b02204c3a507520eac9199217087641521dacb990afa0c8c1d283a9096a275420491ad241e47c489d8a95076a37c2204c3a707520eac204829113a114062b98bad14b112360f287850bd10c8e191899a87130e242cd859714750e2650b859914090c8e19183ab0b9a264c606838912ba253425388e287130c8c4c98c0d022a0e242468965141d1236191856b03e230341d383a909062fc4486848d11f90e261918993181a2e4c51743238f5e15c43dd83a707524df435583890bd223d40f482170906140419189510922238a191c3231202124450c432391ea0d8c2c2846d022a183c2fe860b0c0a0c8c259892d12a624a2259c7b10965140623687b1022a00ac0108027003628144a688bd0b020d8c259c32b112d0e262b886ab0712284c1c4857126fa25841c485730f5e12cc236432391ea0d8c101846d0f6205f41d383ab281e27bc1918397108a1fe441e81a51e5e03f449444b391ea0d8c3d8817d11ea1b3c48843898ae21aac1c48ccb14090e2623687ad0ae615c4355937d0f5e1cc42e28389074e0ea41d58501129a12cc352889510e620f44a888cd05222552352c3a707521a8c352848112a1140647a85730f5e080c1b18501108a4c22280c7310ff220f49ac84e50a011ebe2b8846d1456294c3d6937d12b21aac505859702e623d448483630d9d1aae1d283a90b5e27aa2b8c46d074e0ea41d587af0ae228d452e8a5310d6291442a89810d560a445104855874e0eac4358a45281e271437587310b8615d41c4889311062f2c10789108ae321542b88a4f096224222b8c7af071211b42e28731120a15c4517891f112a20f448a8a1d093a2432094c4b5025124561d283a707520eac34f829108d629042b988cc920b12c423683a707520eac480886b120a126414888fc90ab21545078a13096223e242ac46d074e0ea41d5891510aa271c51a8a5d14a621ac1488a44938f1294668497d894a293a48ac48f122925969ae88f4922b123452e4855943a28842528a028a3f410c270905488db11b45308a6909622452236c97d08da10b44b285a314ae16bc53787290ae60e941d489150402147c237868510aa23d228fc46d085a25942d18a5702ea16bc537851f0ae6025cac988f488db0e941d4897d08d60a2c236497d94d22854254891492a70ea41d59442928b3f0c7e683e31fd124ce03688ec925741a416990849097)) (q (ReplayFast.packedGroup 6 0x5cc4a54179894e05e40b988de82f308ac114807f26a623ba05fc26502f202ec479826502f202ec46f826501ba05e498288450ff2089c112829721d208ac8ab80bf018602ec0eb817b0342164425281a505a226a20d0c265017623da0bdc227044a43a4115915700fe1d1c10d8229085a1a7c14a9161012e19ac31181a111a61a3c06b803f113a1f1a0bcc07f02f21a7c0bd81dd13d2129c47941dd909608ac1138411268e07742ff832d171d0776425822b044e10449a384a50bfe0cb4979417b80fe05e434f817b1052257a0bdc5912a9105e603f822504520a5404b81790ae61dba0bcc17902f6170c1158227082209941c68205034e1f3c3fb811f10820c34982832d13e2049449041798fea20fc3f29305129105de18a8573276903760bb80dd13e6256c132890b14b64c1c975817881bb05dc06e81d391e612c44fb40dd81ba05ee46f84b112bd037603f82650456089c114836302e6454c8b49305107e207441883490ef61cc4397872d053a02ec06180bf11a6243c48380dd094a45bc47b82ef0d3e16a447593b5061d05de115822900fe4d4c4ed88ef0962277a06ec229044a43c41159169044e454c10d825922fe3e0c31d861d006a200444787cb24f60a949fa407f80fe29ac257891680ff074c17a807f041a082446d833302ed01fe115822900fe1c9c394872b06ae275c4ef88ef0952127425889cd139e20e44ed407f83a601fc19980dd02ef239c36a891281bb12bc06e407f85ea1eac0e98317073620fc03f8177095e07744e1417784ca08ac113890f11d61a9c20887f31096240c4779393122501fe17a87ab03a60c5c1cd807f108a05dc0bd88db11a620fc41888450ff20bd40e982590ae2239c43588ef074a1a9448388df03b7161c9f9417b873620fc132838d000a225c449417784ca0e343c086a7121e24d405d812303c501fe41f8831108620ac17a81d304b20c5c132822b044a08a40ed817106aa01fc3be86a713be23641b2817702f607744e1830310d60a64878885b1f05077642580dd94ce1b544d4407f845608a40b8835503be077441f881d05ea1eac0e9825904ca0e3414f829d112618fc03f82f70de61ba4376857101ba0ac419f8f8f27ea313c17c42b1936a212c4f040dd845608947b690f727ea204c19f80dd05610be601a822f0db608ca17bc83f103a0774132829d045608a40b883551206274c17b8a4280ff20fc40e81dd04ca0a7403f829f045608a40b8835510620894113841105f2234c47788eb06ca05dc19f886b21ee216c7c742f98456089c208883f103a0774132829f071a1eac0ef8893045205c41aa84af1386277c49a82f906ca01b47c742f786ca0cfc7c791a1019e1ad480e828b23450bd64c786dd13d9074e1158225117a23340e982650456089c11487ab0ae20bdc473899d13520834ac385c70d4e211441f881d073205c417a8355061e1ebc4c5439984ca239c05d838d0456089c46e860d03c50bde115822524b5074e11582270452104446288e305ee05c41aa81d3135e27244f1836110a9074e11582270822231447182f703a608943d58571073220fc92d82f5903a08ac114817106aa09941c688e7130e26a44c593070d4e1cac19f889311820bd48c648e38456089411388cd0ae23a5c73c8eab1cae0bbc1628986919b08ac112925b135d0bde462822b044e1044132838d045223344d78a6b122e272435387b5041a0c64a838845107e225c17b889306c21c9c1ab89e2919b23141158227082208942b888cd04063bb4422883f103a496c46e42f784ca0e34115822704520c648c6915922de0bdc14b81e291bb09941c6822b11ce261c4d480bb0d4e078c14f82f705e64632466c8c50ae21eac115822708220994112925b11ce261c4d489412b0e1a9c352883f112e511c4c5457186de15c2462c22b044a22f692d898e912f20fc40e8845071a02ec10688c105fb0bf40f14895842a16c44394883895227a2439c7bd0bd121ae132822b044a086c1138229054645a487b915723420d1c7c78261047a1b0401a95b31009216e01a947890ab0c6450445718ae21a941b783711281212e1158227065e3152414c4a51295206601e945c8fe708ac113822906ae0d543c793de8c1b047c18645ff8456089c20886110bfe1834303934f18aa24c23d7c6e7288d1de61a082f705f24af23abc95b06c6276a35fc8f311de0d8c46f46ab845608a475c466f8822152a307c5b124c5105e99a84168b0b125c2578a1e8ae3263c4d7836513150d1699a8dea84cb1aac132860f127d0bae89082d3233d09964b48265020225d2132c97112d20db4101897f0f6a1afc1cb883f106221143fc884310521aac367896f02e64d642b894f7068e0bac1a287270cde00ec03b858504ca25ec40c85910fbe12c4a4846cf845608a41be93528ae325c44b4836d040625fc3da86bf072e21143fc86ab0456089c9ac82a30ae625b42b8897b0f7616143c78315023e079c09785e71236144ca6a45718456089c20889770ae625c41b6820312fe1ed435f839710861fc435585910ae225cc48d869f025e4d2c18a458592e225a41b6820312fe1ed435f8397108a1fe49ac85850ae61aac3dd82890ecd16162b986ab12fe1dbc34f8973094a16144bd89790f761cdc3b546bf92e2089c19283270632246c4c181a912d91aae4c289690dba) (q (ReplayFast.packedGroup 6 0x23ac012835f04ca0e34115822914021aac47782a327ca05f441a883710da20ac09488db0636048c17f8f8d22ce464c14b814703c504a610992e911fe240c28b81288487212c4758641121e090c35f860d1402193235fc8df0052006446d811301f6182a326c22b044a089c114813f26320d7447782a31f1a455487a86272a99090e42588eb0052006418d88db048618362a1860c8c83243c012835f062e23cc95888450ff21904489884b066623ac46d864d11de0e94367837b120e245c46f81db82ea076a326c8db024600941af82a3053e05cc46f8381122e1b7447f46418db223fa31fc4110669184e3de8485090207a42f5853d07b5183625784ab121516162c2890f095e125447d4605a5224a1c44c45ff80c235f22efc2132686071a006c23b0c9a192400645c985aa43da2e1c0cb00590e2e22c86770c62191c9428013002a0f641ed842908f20e2c1cc87a10cc21ee40e945098a12391c37e82bc8ae33f9c1fb92208abf1cdc3b44011802256949b444cb8f2e1e2438e44c781fe0c9428d812527a60e4a21fc381039d105e02582f0879b192cac7401b803629fa1d8c01b2a3d0e7e00d87c28737006cacd43998036131a1c5c01b1a05015e00d805682ff006c0bf4349803656721a0c01b271d0cfe00d951a8607006c42e42fb803636b217cc01b27390bde00d877085eb006c97b42f380364b9a099c01b02650abe00d9270854f006c939402d803600b2152c01b0c250a7e421883f105620c4302429da5021d3c3ee87e1114a228c37285f3119d0a66a4692c10799031e1158227018e26da12fcbb51ef5090e08d816a82a708240a9407f80fe11ba0fac1f303e908f6106839a840b13a41d841df80c60aba0d2c7b103490776364855e83af18941214089811217220e9c4590bbd06260c484ca834f189c1cf41a5865610fa0d0c1ff26350636104818c832f0c9ca864177871620b2093c5972ac9030e1b08bec817f080ca73407f88e616ac2154025824e009448788f7017e12944854025804a01fc061812714224df42538a5a824f0094320807e81bb14fc6ee40c3804a08a403f8225017e12c42548a0d016a1a7c14a40bf804a4df403f4025804a237c257895e804b009447380bf045600a4112801911fe046c080909505a641ba05fc025045608a403f93530d7d009606180bf00fe00943dd80dd024e05dc528817b8e6e16943b541778456089c2088265040202ec03f822926a60e3430880290d4e1ed49848843107e001445a881d260e23040bb87cf02e205cc20b89d682ef0994353822b044e1044176822900fe4d4c1c6811f061a0c5418b86e70df6224c0bd817713c105ee1158225068243dc12c91a11f1e51ec62786c082ef08ac114807f26a605da093c22b044e03742088265018602fc10080bb00fe08a49a9838d0b8a05d409386a70f6a4c244218845107e22d40f1811f061a0c5418b86e70df6224c39889e102ef065c4e9412784ca02ec1158227024e561c1c987b1062e315453341278456089c2088a430b8a09941c6884503c6047c092830d065a24d206ec0bf00fe08ac11493530052006425789df138628c408d89a90546040484a40c380fe00944fb80c30516542c2d7876e818701fc1128229052a1a7c44140bf845608a403f9353017e272c1b6898a817f0d8c1b3898e804b009406189f2804b030c4fb8025045608a403f9353017d031e9a7892081870094115822900fe4d4c3ab80c3017e257a061c22b045201fc9a9802506c61d5c4ef80bf89621afa012c0bf173e00944e184b111d500965cf8025045608a403f935313be08ac114807f26a612c4477402584ca08ac113812722ae0a8c01286a7135100961158227024e455c15180dd06820cfc1328261173e06842e1838d0186009414f81771042207c0f182fb0f0500965cf807f04ca02ec012869f034a27a2012c22704ca0374063822521d201fc3a3802504520a548b0862302f61a3c44d88a3250e203c86b8c2722ba17248ad417b844a08a40e98294818708ac113812722ae0a9415380dd06820cfc132825f04c22e7c2e1838d044a08a43db930502f2211441f80bb01861fe444986f1034e0a548b0817b03a710b4a85417b844e08948748623173e068406e807f0e8e086c96488d502f6235a0d3c227044a43a403f821b0d3e0a2c80b803b034a235c99441a5894a243a0bcd30525d60a7a093c0dd04ca097c1308b9f0342170c03f8747071a08ac112821b05320a5c11f81a521ee074c3db9305107e049c0bc8173068610b434f88d51126468c37786232591049e98288450456089487b8265047a06842e1807f071a086c0f18123024e0bcc8c681a70d3e0a2c80e8259007646847c7861d0d8222fc40284a711ae1f020d3c22b044a43dc8d1862304520a54a858f8f085a22fc2588c20834b099414b82990b860e3419f81770ef106861088205129105de3db87b313ed02fe05f890b017e27cc4ad8177141a12a452d41778456089c2088a3f0b8e080c114807f26a6276c0b98265044a1a7c14a8097121602ec0bb88452b0e0e4c3d8831718aa297a0bbc07f04ca0e3411582270ff2078c0d3811f02ed02fe115822900fe4d4c05f817102f206844a388df02fa126c4ab8ec7129d06860b8822b045201fc9a9817302ea23bc4eb849b1d8e273a0bcc22b045201fc9a98179139a) (ReplayFast.packedGroup 6 0x22647b78403226122661fa83f71ef514062808c7891072bf457986d315fd103e88d888300f2103a44bc21310c9223e17490a085eb0d2417a4883a23611dc88c486d890a124a435c17f03f92176073802c90b7216c42e8a73020229c242ec0fd01fe2a2242dca7b157603ec549485585e61d9a425c31d1929211e1908ac4906f07cc0f581c8906b06743aa8bd4821700e43f487df021520ce14883130c8a1982416c5f5274919e601d8678905752443bb87d690531b5c15e4821904212549b7482198e612ac638481f8cfe10aa2b7c7550bd90e661cc856e82131aac3b3810890270ba4547418ba00e44440cd906c830f062c0c3802c90033ecc1f291ec8feb024421447f38c5615523f2c1e927291f761c8812f03f91f3e19985430b93085c93442418482172483744ed8a5a03fc19287b706da13b23e1c7bb0b4a179a3d9c7bb0b5e179a2e2c2c90b891ebe02f805b03f91ab60f892ef24ce1ab424347ada69e4da426847a185aa434a3c1c02302311e0637381ad03f91df61698e948ef353a426e84f1218d1dc604781fc8297080c192814a828b0ccc0b541438ee205140a4814320d905167b581451e911dc6a9f8f768bff188c11845cb8b9617fa1e6c5cb07990e2e2e5838a8edb172ca2646738b9619ca149c5cb05251d5e2e58b268e63172c559472f8b9626aa348c5cb0d211cb62e594cc8e57172c4fe46f38b962d52378c5cb2b19020e2e580828d8b172c36246ef8b9653fa376c5cb23051bae2e595aa8dcf172c73646db8b96386a36bc5cb27551b3e2e5940681db172c07642f78b960bda17ac5cb05e91afe2e592528d57172c3d041fd8b9607f205fc20306da567c05f4515970214545bf46a58b9617fc1ec40a38016000c05146938f7a14f4ae7464d807600e483645d18d6a4aea28ec51d1ac9172e2e585d10925190635d84b68c23070c9e8460d819e0752305c51d1741171e53a831914ed171617786c28b370c6c64a43b5876a0e0a2c2c62705a6555a2bdd2a500821db2291cb73072514262918d6084c3082413044699622162c59543a59a12127469643459176335c5bc832918ad0c061808d271a6215fc68a43018602162c2ba8d2a8603346c2bc8d1285ff0bfc2c6857a85ff2fcc2ba8bee85fb134c399876a852f0ef41dd80130bee0f62146c0b5039d099e4578b3b06ca2cf2132d10505d2427a121d00305d24052112c6930d320d220c6c7ab0b3602740c6421b8d7a187c3a8866b0dca22ac941882304cd078e1708141051904d628481350a1504a60e887c8805300a447380290252099405d8585004a0d7c4d7838106fa263c4a0898b041a26a435387b5262e12a4422883f108e265440e869f11820a1c0f183011341078e39881e2825300a44738129005216142168265017611d4012835f1352263c35387a7041a4c24422883f108e20f440e93071182086c1bd898b0e56078c4d08839096226920f1c265071a08ac11385c502fa224c0f182fd0dce047c18a898684371d1c012838312820cdc1d288c326ee2682094c029132a12a44d440c787b62d62035d00705a6406a014c06b05fe0d144af8201052e270c06382430b0a11d4012835f045608944fb8289050e0e4c422883f107a20c4014812908d20a8c79290f50c4e086a234c9df074a1b3c5288a6b13124ddc04e88c2805308ac014822500320ccc49a811300da18e21a2c2ff004a0e0453586dd14610d0e174909285fb0bf4463430d8e6e4c52180c4150b5211c2063c0c714ce0bfe257806a85631f5ca2e42978486031c132806b0176161423a802506be0e3411582270822212c14b8a67148e27ec35385c7041a1ed495893f9108a20fc15881e30686224c37388671272131c51b42b1844e08ac208884b148e047c092830d065a24e214bc2ed004a0d7c132884b0562299c4fd83a50d4a1b3c95893f914aa258c53688450b0e05d42548729107a4eea121c0c70456089c18b824318aa4d3c49c832513f5090e03584af13ee0c644e1423f8df21c7a063c23f062e0c9c18e8329018d08fe012823f050e0a2412c870700d608ac11286d90daa090c14b8b950cb228c214bc513004a0d7c1158029044e006407a816102260cd41c0841113fe292c535893d041a1ed4130c12508d1090e115822504860984a0580cf20250986384900f019e3dda121c6d70daa08ac11482d3048609840a3916d0e1245aa130d0210e12407a121d1b50e1246ca11fc6d70daa04a403580250456089414482870436401c0678f6a84370b4c8cc901b028f1134ade93a4825308ac112822922ce0b4c877406b8456089c320806b122604a4475934f043504a60948907121e01ac48987ad04ca1a9c012835f0dd620cc47786cf028d04a603589130c8208ac1128227074a23bc094864100d6244c10dc8db06521afc0128381028f1b5448b4129827e4d3c475831d0546455487a86d72a9a3e32035c6410052006442588eb00d60e944778147025228040b5811b02d6009430880290426070c9748344828f0a8c012822b044a236c18d86bf21ea0ba430582890702070c8cc89170e9e4652094c60d121d01ae320890f120e090c094860d11b619044838243109623ac469802506be1a9447793e52842048c18d82650456089410d822704520a8c7c6916722aa43d4180806b04c208fc31382330dde507a094c5c51096)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f941fa8fc093a3100c1fb921e939f520c7bb49cd802657324e5c703061d0b064ad82c0939306442e549c78a2e2e924e2cfa50e9e3ea24e1c0ef06b5270616f82db223d223e4479106937f443c17291b8937b256c15f49bb86061202496c3ab0b1624b24dcd52f19b126de6288365191126861b0836f1971258622391ea86d7268465a836b1a01045608a896118b126d61fa8e42925724ac17490ec93670e0c4d785ba933b26741ed49af8e8609c40d5484999620da467d46b38d662122293cb0f14f6149c58b4849909248942269042935b5584aa9449d89b213bc86c449b8ce600aa24cc49b09322cc424e8d58893312642588b0c9357408c80a49a98a36362a093c1271809269e08080ff167d10262048c57179a0dc463749a5860e0d340fe424195ba0902204c40919b20dcc5f1440986da10224d1c74f2299267e4cf9043033a3fda4d0cbdf17d5267e0cf81992195267698683cc92df07bc4b7499b837a06d40fe4999857e537c379449b966a366424d8d5c92b703ac4ad49758d7e04623bcc2d3232d14d629a84f30ef1249e3de892684af3a4c3048256926b03bc07589350575124624884288cff1ee438e467ba51e2d7c4ba44918cf619fa1d2c4910749265e07d8150853b13cc14e4491a5da2bec24d8d0a891f1244254848f15711246561849118e5265619594dc9197120c24081e903ee232a4c9c3910df619ca4c7c5f72939262e6fe84531d75261e3dc876a930b0aac355498386a252941604981a43e13d486f43a5874a2be24bfc78f0f0a1c6a4bec305035652224bdcd1515e612c468b497983d6071a4bbc303090d25d6279922292e718244d9497181ae1ea24b7c1e7038d174630b85d080671394019421b859e086a02bc02500ad25b6311877e92a71b2c4a9473b808e4d422b5c45f0ad5062639d81888abb157422b85f90852008c4b5c5fb09a5003611d800c92cf080465b47a9874230b2191c7a9064512ce29984b2886b40ac21a91d08c37186c910844720bd10ae215846e92cb25944b3836f06e22f4249fc2e5059e4402442c311110a04ca483c93f120d25a6a818bea92cf31741b98be692cb306c67d836d1911258e08a896199de0dcc5f24341910a0d024afc32919d92576193832517512506193831d192124de49b89410896409a2cdc59b12ba2d8418c8b6c92bb0c7c1928c4292b703bc0fe485180122144007465b8cb64ec496145098a1235ca4accf9b08a63ea24a0c937238d065e374819690ef250443b8c5d06ce32c243bc87706da31424a0cbe710ee2f6a264c2b909920aea428c3fb1b910ea61d48c4a8187030c42842a7854e143247bc08f04d914d647b93570ef1147629485350a39241e4a08c47120d255e1f591be8b9f173c3554955a7860ae24a9c34f057525462198fbc920b0d3c37941f5830a07cc0fa81831209253e7d9840323f9253627a84e523c5252e222844d20651f763ee92b5269d25261f5912687cf0fcc1f391be801b01a40064947879a24024a1c04b2b15131e1d08b1a841308242634941988e410a04ac1ef012a04ca49fc44b0862110c81e493d85fe349c68a858117e90bfe54b82fe9277497c1f983e7127524e68bb819b210d1c063808654926f110c223902c926b0e3c0fe4933808a1b9a498d09109e6462a496c575182924a6490840307ee4722490cf9b123f0fd47d345658866413a215c42b0aca11ca48dc4031ee10fa61f483eb1ef5078e0f1923108063f420f1c3e907d63fb2019c03303c5245e42992a4922b52bc1e44913885a39ca488c2671695243ead4824a921b1c0c9c5490b8e060c522bdc4f50af51d0600983c88e3f1e5c3c4871e8e7b1cf43a0839e81e703cc42b45718ae210041f98fc692131cf41ae4907885e41323a1c74325f124163398744827b007409e4903a822298c5d344fd89fa4a62480c5cb07b523a63ae88e891ff1e3c1a7831091fb43d416a906c91f323e4a4083fd20910b4688a82d1216123ee7f3922107fa492247cd03b208a0fc479c413583a204d247bc4f50ef1166e62e859b170123d65728a7b063e2b2a33ac6750e7a0a922e7c5cf0e020a92425c84b19f1204e5478813290923ce55a8a73063e2ac2290c3ff2261145628a8b7d19ca1484674452d95262b9458993f11631145628a852d0a3633ca478c3fd07e2481426e920891df2c6455d86d5162d15e60368b8088d311a42ba8579163123b687390cf07fa3d8a076c0ed266923ae7fb84e11ff523a63b186aa91cf06f42ee821891cb3fcc279902c91c713cc27a91c691bf13c485648dd9ae635ec2c98c0891b7307c2c58c1891b30f341ec48d791ae43347b083e521a1235e46b83fd07c63d5a46bcf5507e2430a46ad0ad09ca4752381c7030dfe0a9233fc67f0d550b46168919891a71d2c91048cf9eee45241fe912c8ec3460431c83fd172904f6011813c82ef05d40bb475b8eb61d8435548cd8e261c5c35548c7918e3eb41ef8faa918f0fac1fb91de917b3e641fb91b68e1722f4385870d23f9231610981c681534e6c0548fc707c63f4219ecf85118a0cf47c348c587c60f947c548c3918a230c7db48c591860fac8f748c387d2100c7d648c186921c722ecc15902be07f2013c0270bb2477a45fd05d24fa410245ed1bd0e1246e245dc6fb0e3922d63dc8768915f477427990b091371e3c3c2871c9133) (ReplayFast.packedGroup 6 0x24fc17e81cf004a0cd41098111039a06140bf8fd52682019424980dd1bf225ca17ed26f08220c543c382fc83f307e404a825905120ce434f823518e90ce608a88a883f3025412c8275050a0a24145820506a6294c49f8cb306720ccc4bf8117130e2b744cf81f886730a2413a8205127e294c1a9828505160dac19c867b15ba19645624339851209d4102893f14a60c5c08b815d06f20ce21b5c09f06d622fc2978659033e491a2bac5190a662d7219cc28906a609d4142828b0aea21dc17583390a562b1228fd2ad13a10d4e4db8a54812b09641278275050a0a241458317012a073c0b0851f065e1c5c38986c906a608542f44353851209d4629828b039e03d49378513050a151c52d87a32aa21444527828905161a7c8b2896312f60d4c5134a5b8a8e296caa88a3705ca550252dcc532a82281c1bb84ab095a2b0a503c69f18e91e8e62c8c790f6a281a28fc1cf02c203d493181930a260c5c19a854f0a960e4410a8edb08224cbc35f86cd148e0464017937d0bd225cc3d1842d0a3e281c527c5912a81281e55d8c59140e2d6a28fca370c4e08cc406880b0fbe2294a98945d0a3e296c1fb884892c7009434d82f385e61daa364d3e116e20e663658d5a85fb073c01280e905fa3f5499c81850c0617ec4b986c9039a0e6464581eb25ca293a04ac25905124f4404a896304ea0a14144828b0a6a294c49f81f9048255044cfc09f160a166463149638e06258caa04703957612bc63c41f983f2267c04f466f849e19563378334826704cc18a409584b2093c1448275050a0a2c34d869f0d2a025463a85ef8f762ec204ad3d1009e009404a832f0e2e1c4c4c387910f2a0bcc39c87370caa1db412085ef0a6a28d22f7c4ff099902569e880250a9e025419a854b0f7614d4a07876b05e61cdc1e88f65120e31945f78ccf06da55022b3c73716dd025649f8025066a0e4438183150822079c0fb80950a921cac2b385ee9497301c2578a92933f4d34525899f07fa438c52ec19920c112361ab848d06a9296e8198d43207d28de51b84f12255296629e83d694af033c8044a4f8d8a4ce2525cfb523ce0ff48ff44e989e2292a102c4e90409292e26e9218946f4504897493da4461384920484989e213747df4331862e33a46b88c7706ee32ec6b492b1107e293c4188d7327ca0cc22c8ccaf19de0d8465f4331866232822c5cc77179e16442c98c650d3e31ea274c4e909e228da2bac289136e09d4142828b1092165c6298213039a061449e869f06ee15d42c58c84927b292c634857518d521262748a3c86ef0ddc424836f06c23322093c2ff024e24f24dbc4e909e247922e7c1310a1a1e1c2e7483ba53250321bbc9b718b90ce68c481ed235e0ddc19c86d319690bf68b282fc86ef416c8c4914703da46bc2098339101620ec1bb4a53984a1b345294205840a2eda52ad1fb09d6479a2cbc5970b1216342c58bcd0d3e2f522cbcbd10b32165c644869f18d5294e1ab83550d924e9a0fcc1f92179209e49e857d0b2e30420fac82703e9294660d857f1821293e36a8d74949b1ce43b645cf8f1e1e5c2e74a4b8b1215f46404a4996e20af40958166927f24fc3664a47839e4cbc02a493f984a4ada175c93f05d5291661293ec94870b3c7b44a4185ce41ea51fc709202528ee51d8a3d859e2e2a51dd19d05a6447a51cc78f0f2e1e6c2e747f58cee1fd249ac9350579142628e8508946f137490a4a3598f22aec2548c6492934484837819b201124362fb86010c06015448645df9292177a438c87121b213848664a3183864d2a510ca3514420c9c18c8ca491d728c44754a359442324c18e8cec946313d4ab14a2f888a10cc8f04a2b83e207ec4a34a279eca241a4e4c99d003a007c4e44a258cd619a48bd4a2390962b1462e8321188528865628c590642310250fc2e105924252045c08b0bb1287610b929694330bcc3b44a178b9607f435280c9005928562e581fd011600b2425c84b06320c9c6544a138e064e12502ca051bd928464b284ad11c5283e00f83da929302c405582af2675250666b894118ad1dc604587708bff17b496985fe816702cc4a48f6e81670f7c1fb8f70815b02cc05682ae941b039c3794a0b97522df41938b5a8b8f171c4794455815223e422a8453174522fe45f8a0b1e8a0fe479c4a0b87f610148224a0995262c442c38b18940f01b445b4a0593d2370a501c3e713ef3e8c4fb91c493ff007c066895a93a71bdc4e9499ba66a2492340c99b0b7d0d4e1e8854683570d4c3404139835616da032c13900c927f69b4854693d319ac4f449fb89ea3d724fbc3e523990196065806491c7544ca968a8c91bf238c46f90a292b3256479a49f3811a10a24f8c08d03f927ae85682e922211e864f589f10f422e024f8c329064a33e24f7cd5b184a0f724f6c2cf05ce424a4f5cac518ba0cac5b047a1864e2ef2361c7a10d8642a21a0d4b9299d02de05880ab0681020e04180b68a7314e48e949e98c4651dc11b49e785d23d42266c6c50999278e16490f893c30b7c1648f6893bf463c169910893bb09ac1524801900247924edc01307b5244631192d48e8b4bc425d426784ce24445c3836316ed0dae5ef836a8d031a043a249d5ab4a27524e0c04b0dcd26fe4e089be93b3191c48049d78d4e05e24ead36907aa3704327831293a71be41ed49d193a2)) (q (ReplayFast.packedGroup 6 0x2964246809f118512363de85e903ca12341ad87910d9619d491c84b485fb26d434f804f08c611642c5827505120a2c3188259129e0bf45d8946d07821e1429f8013097a230c1eb88390afd12f604f88e306b607c44c284bc85fb013c318828b05120a1413a858b136a1164231869f129e1e0c12c83c10a96005c19a824f082224fc17e85690afd0bf6208869f0052027c47182b500360bf425ed3a1095e125c25e836d19c115fe2bf934d080650522bfca4b107612bc4c68c1d0afe304a41dca9d0da62a7a25ec4bd1522125441d49b798c22a2c5708363153d1e0e2f285e303ca07a43c2878906b6121419a809f049e1e0c9d08bb3130d253e02789b508c6116414589428b1b16344a749b5a706013a1d4c3a91589267e24084830f1223124c6d035019e3ed22e7c1e9145516361ff84011f6d162e2c5804f0c620a2414282750776118c34f83c100960a341978a1111b609044cf8a4508d212bc25692a88b17013c3188289050a09d41dd845908c61a7c34b83c100960a34009858b0a9e0cb450888db0482267c522858d08d212bc1e5458b84ea0a1414480290926284446d858b04824ab449f898d270e173c4c249a9945a12ac666499fa17a0ba4890458b85120a2c0e7828523f6162c4c3d0bb05d2447a4c2c48509061abc1ed497b9e660ba47984969a56a072225ec4970979258e58a8495160125565ca84030c7123de86e84e5247520ee54d8aeb06e22cd2413c83b066911a623488268917128424584a316112376733819b1c41145e184834f0d55129628b84a5094e2cd22bac5751589236e46d8ac3095a321a46dc4af09562b0246bc38f057108c635e82d31cee08c20eec1dd004d232e17488d687c70f8c7c946738ce6073a462c1e90bd1221e29989a88a33146453e412982520aea440d489119521de02e80cc90e312141d2459797a22a242588bd28b17165c2c5482796262cc42bf8b248b1b237446d858d0b32366a3d1d103059e448a380c2150b624fa2358c215039a4cbc47b468b8bb62612339c11901ca073231fc03700823d222eac13b13990bfe44f929928e9049e17f8827024d127e27f84d0874b127c1d245c38c7e15220e3c1f103d2071a297c38f013d0ea6a7a8968818722041b0836f16ed027e1d4809f160a030a1d4cb050752027a28bcb3109523662280c0c90b85132602d848688bb315c5f1836719590bf618182fc870f1e241c343318a5e145c6c342fd87a21c02027c04f04cf09640fac1f513a1077617293c8812b077451589470ac21caa027c289050a09640278161012a099caa0889905ca09d42a1853f0bb6058c17e81f90e050bf65ac954114a624fc0ee876114562b1417e83310fde168c4e4809f001e021c0cc89b48663263c4b983d50d16526424242fda6fa1694659872b0cb20bf2133c28b009e058412c828906661514aa08b5909fe281c0fc81150a0217540c1859083231db4264847f12a9013e0278191066a1c5c12c809504ea0a14144828b16b2099c2ee853d0ce610b422e87ef0b464f449289541113254c408a86270466201440692830fbe1ac419b8a53263a23ac19890c500ee206a358c9c9013e2c140078b39136919ce4c7897307b6004c00f8119266a0af412081f91469099e2a384ff18ea10b422e9541113254c470486270466201440692870fbe099c0c9945d092611d486b83312079099e9e885bb11c60454aac8c2500da099a1a9c6c918a5064634f8259050a0a240c8800f18ea4df49e880872a8222644da82e3033228d41d78bcc832302543ac804f066a23343af86950e26096413a828505162d6435883cd08f211fc96d8a070bba14f49be85a503fa0f6c9e8801d003e494444c95310322189c19b8233100a4a0c98e833106a5059e09d81668bab0584462418983120ae22d9c15703f90ec608a852912c9013e027828904ea0964127832f065a1e0c5d989d083eb10041f983ff1f8904ee0dd81b103f9013e197804f065a152a027c705072202543d185db0ce614fc2ee813b04b20bb413a828505120a2c1278411127e14440fa83d307a20ec42d9804f24a2015caa08899022a189c1198c4f10e116ce2ee802527a219ec07385b10b4e06c44018a170d4225cc017861500aa0cdc44c9531046620149418811263a0cc47de921128f6458a1d8c70502760a2413a87a30a7e093c208893f0a220a2c142809505da0e4412c81f507a200942d9873107624f4444392512a8222646598627046620144088871095e0daa0fac5db0ce617742ea86b124a2550444c8627046620144088871022a16c40e3897303e921c6aac887128f6420a3d1c32f065a153a358c7590e620f343584783882224fc94c467b802a1e0a2ead3d10376039c0d8811929e207f228fc0cf10b50dde322873086d72b94549836315b10d4e90884031f790ce673b823686630fd41fb8fd685fb003c1fb8de683f35564201887081bb033c6dd409584ea0a14144828b04b202540fc81cf01ba0bf4197943112fe1b246ad89870a0228ec2c8950485fb07e404a8dd301ba0a2c14481f924c649bc0e78095050a0bf4109810f065a1d5c0e682b9030a0ce419885011476175417543398d3e1a54933890712f50bf604a82590a3d037614481f9012a096413a820506a6294c06e943112fe261c1bb852913a103761458289049e07e404a820504ea) (ReplayFast.packedGroup 6 0xadc1ac81610a9d0d663c681eb0bd6002415b879503e61e6c02283c1255a0ef404585fb08b6119499e42b7808a09fc1998117016a0ef213fc06904762d4c595426ba9663caa134c5e918e9082ea47826c83c32b14624832118c5072e1248a1282d300f4105407f8426072c03f833302d202c6109802906f62a9c9a480b1055d072e19981cb00fe49ac1bd83528397084c03f811104d204e6014833e80ff060c1c780290a86150403f81cb021e04442ec850103c2070c09c868d09a21f242db87b9276e00b402d81a914c9078601481cb021e060c1c785d902221404109837b265e0bdc0d4826b03c21e44a6f8b7106b109ae3c2827306b507861bd882904e6314a0e5c07f0a82150c0c1821306f62a9c0e5813909a2078434687c90b6e1ce49db827f11690786014821306f64d2455380b1055e1d5c2a08183039601fc2a1813909a2140415b826b08fa07842db447d83061ee42d687391d66173a135c7890f221abc23e839b290d01fe109802900fe09ac36780ad154d09ae03f837b27cd01fe0c1838f042600a40ac8161021e04442ec8501170207045c3802d0ee2016c135827500fe2e2e36f8b5304b52e1e014837b02c2356c39e889a9703084c9f44b7fa436139486745cf8b9e12024f7c0e513dd2de61698f8c8c4b18943724a3f947e403a5bbc66b25964aea5b9c6b522252dbe4478ac496db1c4c2a54b618f0e0c2441444f98d7613e222ec45d16c22f641b08bcc96c30d8c1b68c4c96bf0e7c44d408382be0564041457b85c215ea5aec627006a527a3e0c28924b503de1d0803f043a01e433c87d70fb21f7c3e087d1101a03da0efc1df113d1f4e3e9806e94174adc20849b98f7222ea4afc6fb016e49bc148495d941626e44ae895e93732b141958c5890e32ce49fd882f10e121d63b7813b24ca26e2438c38115722d749fd83c3052a071c3b7887510e12d769fd939896774fec59d4a19804a1ee432e865f143121c69be887096ab095414a4b3f94d631b24c3c98719a52cf634f8b3ba6fa31d259cc69f270527d63c389f492f307cc4bc496992d2073a4edc3bb077a17dc4ed4ae395c612bc66a4b2d8a0a251a57acab715e62bd453c820915c52cae141825a96371d9c58d8b24964f54d419a4b2591361d9a58dc7350e660e7a19cc62705be0ce2589d45d27621dfa386d02d05be4042333c70d0ccd2c260e8943527d919061d18640960b44443e691c695f30c7c1928c3e8a3b2d3452d45098c560bd4ad04331889e1ff2045c5090a3a0cc2016c111021e08a4016817f01151326a3a84c9049503467ee80d11e852b763dd85af0d320bca478c84911e213a20d1c201013a068a565c9cf15963dea526c7b91572293445a446788ce11943b74acd8c9654f2565c3ef22712b068a683f1226d207e37c87e681db140c07641ab8dae06ac35542458c7609122d9c30d103e1d9a1bfc1af0b6504e61bf813895731e243c88768956707c4a8095ac832b188c0ca4a978e722a563dd8768879b0f341ed4a9187f60fe47bd47638ec61efa547c5f70cc92a2e39c88b492af02cc16f895705a60f7c8c849239246215a0b7c62502dd089e1138063005919d6012867494cb299415e4a7fa6d206a42a24a7d817e363a4c6c98d0a2129d631286190c3e489a538c2e328a1290e1728a4294df07d45a6846c94db096c44f8b5894d70c641938caa94d329a47cb83f51f2129a620183f7234d299e62f8847908e31124abc9571f352996a6f882894c3473c16f93c894ab066c85743ed87da295252fc6030bf619846074a5b913e096a52cc6190c3e45421f6c3ed28160fbc52c4a5594b629548a44a5b939e0b4c7ca83f12351296689c82d323550fb61f68405139e0b4c7c94a5585a646c214ec61f0539273e4e7840507da3dc2529c19b0b4129467b082e91ef524261f684051f92034479d44d583a226bc48484d493731e543b449a183fa256c04742d5a3360b548594961934226e24a5c94b12c1293e2228f4692a325447e3496192c240e209ace470269235e51d8b71097920a646b88288b0735d42c18d6893df06bc089487b90f62cf24e8c2d3231d260e7ca82d31eed250e80f82d3201d1f8e3c2811b01ca0d72006c00d0495034e10687e301a524f608782f689d313a449e492d92860b6c4e84595811a25da2c7d0bf20de42247a98ff50c3a1cfa2bbc5770b1e35ba2bec5890afa16546c84905a806223a346c68d13dd023e047898290bb1e1448245d1889a1742115c22b10b9051e31181468f0301143c0439b804a0e6a482c79112091e4e3c9892d14a1291616f91b68dfb1bf49a04a39911e088c92d4a35911e2dc492d4a2d89ba3e82515cfff09ca4152513c17f0399270e15e89c30575200e3fa813d100527c615e82bb01de4cc20bdc7bb02f51fd63fa89f11005287e196929685ef08ec03482f6874b14041d249d185be44824e4cc6f18ae0d94626488f911e0b7c16d82e120dd223e44789b585ca0b9c836498d8f0e28e24c3d5172a39083e107942c928749848dd46758cea0d6a424c849262120ee2708fa08f07287ca71458b84a24da22bfc0490dcd15a64ad82b8897b261c17282e720ed12367fe84e520a50bf6027828b05120bf44da845908c6250c14642fd8b1609d41448029009e18c44da845908c61a7c17e87bd10be17a41e082590a7a07a40098017130a))) (q (q (ReplayFast.packedGroup 6 0x37478484031bb1042607b8009270600541c783bb0bf209b4023878d052a042477f87370705042600483bb0bf617e430a84e32706011c0178017002a134c2148f0f1c1a39844168ef081ef31d4004879f0f1a03dc0c980470f2a0e3c3cd82fd03e6522422b8109052907ce3cf81fb10d903de004804b008e1e7c0fd8c7501ee20dc22b886c81ef00241c8879f0f1a005c414804b01ba25542cb40dd873a002406e83c903e611dc07b8db31bda0fa422b8dd505de17c207bc1f30012037c07b839d001218b43cf81fb090a0fac48a8e0481ef037407b862303e60e7411683c924a20024316879f03f64e941f485f508ae0fac1e084850e823b8207bc477073a002470e891301ed11de0f98e81001103de03480dd00a207cc1e48009019e0fa423184571c9203dc78043e99ce600220f9c0091ce60e740f583c903e607243c685e901ba08b4004862d0f2a0e3c3cf81fb09261214687948908b24cfc1c1829487932d4c00440df88ae39ca06ec0090dbe037c1ce8009071e07ac0f98df51cde03741448e55167226dc4bc8b9d0399037e1ce80090c5a01a410f879f03f62d4c36f83c107d238849288df51b76004c2428e5f294601441e480df08ee397206fc3a100f2037a1f4c38f29120e74004862d00d207ac0f986df0cca39cc6fa80dd1b76393c7109251085a115c02894a303922374470882a873b564400442ef9b6e0b7412c8dc684c70fa49fe887a84af066c589408788ae095a03ec629007a08cc2298809113a1f541e3400980121714a5b8de6801f19ac0ca400984aa00242e28dba801300245138069071e0e440078dff00fa37ec16982591bfa0bbc5e38c3d18760d9459d8c48801f002412c85c5001e111c1168391071e2414613880d0fbe20144118dc700d21ff42708dd91ce2371417787db188a12bc0514009801e098c3148043010e09641198809113a202c452880d0fbe2014411839d144e09c42bd800908a617146e187d5292117161fb800e801352fc00780691b6637ec6fe83fb05a61af42e283e500121b947068e051c262d440e189cc8fab114cadf457b827e003c31480690af6114c3ea954d078e370a3eac4530c52010c1198809113a12bc1fb92bb1b8515ee00783f71b650e76007828907ee37b2131c00f04aa0fdc6dd408784c609540438259001e38846dd94a31ca605041448e6f08a615ea131c289001e18a412a8087018220343ea87e9144e52c412c8263073a09c4515439d8f9a18a4060880d0fbe20141ce83c71032262c257957c93172974034426380d2262c2298ded1c920504a6182dd075e098a52ecded1c92014407c87769457003c1fb8dc2944f025c13f8255010d206e17482d31fe62dc480d44418882206a50ac74f089234d24ead1eb08ca48024e4cfb508ae3eba32dc6b5019e196a40dc66900f24bf49d8881a92fb47fc3a8924a833b25f40ce819b206d25f652e91fe8ac713cc2b148cd840639d23b8d54508061dc2434c44d0bd91e0622b897c8dcb187c278874f0dc91d2620193d48baf2b142ced4f311b515961978953119915769a587e6884f113421684270786404a213c565085a1124830842720ae095e2ae9285002a005c12b4427884e400401f844920c2188c21682e90b3a13942a8888b101a202c3f488a5253a5314aaa4427885a20ba11bc08d0a02109a001c003046d15962168749273215922cec6890bae21a227cc80b114a203401f82e90d76167427c4565889a159233ec27f0f01162633e95688aef16242bb485d8c5a245239bc7bb0e6d03be3cb8b60811f03bc04742118f2a2172107c211041d209e2898826921b08a450a42318c4e08c2303c60712191d16323874492c325844e449a98b5e2b6a48dc9d51c8d1cde39b9518921f00941098a2690a3012c93b4595ab5e0fb2211c4290b2a108a1f4c1ff0402080c53b425f84be0fa448d47c9945613742798ffa8f4f13747ad4789aabe137427990748efb1434285864f07b11dc67b083f51ea91da635a8c208d5f19a421988d1252a4a1c25792b28d1b33ac2578ae48c43241446d45cf8b9e1ed43d58d348b9f33543d38cd88b7f11bc63a45ad967e33522c2cc6d095e2ada2b1c4ef11ed10f62a9843d0c0906269d892ba825316fc2dd845703a204a43e481888a5f14f4aca447da4523f6c1f8923c86ef18aca7d866106ee263a1adc1f124ce26121acc5632299020e13f92d1008a07040418620868351d448742b7856e475427091c6856f13c426e91c283c3508c0f0427f812e09fc15b8358829f1e340a742b786b60a1c15b87950a5e0a2c54a827f071e0d040b0809f10a10d061ad827f001e38d44028823050e08b404b807d00d20e3c1c88045120a49dc23e83411d2a1714754435b856e1e340f5835a8a5f0adc3c681eb022e0d6e0e085e8856f0a1c15b43419d823a74034835b1d5d0ade15b827f001e0d0427088b91d820adc0e08795071e1e341458769135111f63ca878d1d0e14ba1adc2ef178d0d0604b827f06820d661418e2c8683025c13f807d001e0d0474a82e50ffa10b463a434184fe003c16987fd085a09fc0078043056e0704a3f880b114a51842c242b7850609fc04b828b050e003c716807d06820adc1fb8a430ef90d0622284431e4d0ade716800f0ffa0fdc2788de284ff1e340f5827f06b2058415b85e9038211941a042b784fe) (ReplayFast.packedGroup 6 0x18cc30a842d0e8e0d1c592942f16ca43d48b39199232a424c80d803b04ad0d1e143827126fa16bc3dd942f085a0cd434984cd0f121f243ca80cf10b60f1c84243158d3216bc3b7828704e218b43dd87670f261ce41af934b061a18cc30a937d085a1e3418b832f049e0cb418a82a1256e0d1c3c487c90f2a100c06783c712610d1e13187390e4e0e54ab88393107e20c41a384af19790d1e96c834702e6300a1cac739072a2b942918ad8862b0c5432a95268f2b4c3c3d38f5e8f1b1a642d7876f050e09c431687930c661eec34c85af164a1d9c39c934b0c2a4df42168747143a4f040f38311256e1e543c6879b1e6a100c817479b94961e6c7d2819b1ea11e6e2018a4b14aa476a3c6c789115e1e343e48403032a19ac8bc4795a4a225749b387890f9212bc067823314c620247b1889d10d1158e2b188f709ba43523bbc7770f911e4e9be942f022d1e365168fa48eff1dfc2f6865912611dde45791730329159642d8abd157e21e4544400980121592160c00905811db6004897486ef00241bb475b80122cb2284c0090a111d060048a4c879b00241e6473180122692016c00900590dfe004837e8e5f00244e040ed801203b2396c009126515fe004857e835700240d541678012059a2b4c0090ad1145e00485168e5700244d0472980121fd2379c0091005025600480948bab00242ea468b80121a2a340c0090d01064600481908277002409d46f180122832266c00909991bbe004890c8ddb002450b46e98012267224dc00909351b9e00489bc8dcb00244ec44918012124236dc00912b51b5e004875a8d8b00244a346bf801223a2355c0091201176600485d88d4b002446c46918012225a17ac00905e91a3e00487ae8d1b002435245cb8012172a343c0090ed90a4e00482928ccf0024398466380121cba32dc0090d2118a6004872c8c33002439545f380121bca2e2c0090de1165e00486c48b1f0024377457b80121bb22abc0090dcd13a60048864898f002436d44c380121b5a25bc0090d7d11de00486aa83fb00240fe4437886e14c42928d60886f271c5d743e989d2100c42443ab8f263d3c1d584371add0f869e488f9067a003c05443c98012537c36242d185a2062c335819510350e8e0048999004627fa1cec9f126a50e4612881a8819b0024a4a80cd12e90e3e1678a68871b2d5c18c8b6887172be43ff42fb8012084c43542ef895e125457842d983260b645c489a716ad0b6607d80fd18c90ac63bb82b084ff005c159888484d72c5c6bb84b11ae5088e400822307de0f847d54223a3be0fec7d640a385b242fc13590b32b223fd47a9827f20de088c86093a5101a1f7c11190c125fe422413f906f0c4600ec2fa90b7089a033c0518fcf100a218413590b305b242fc316840121760fac85a8647268a1ae4a5782d9217e09ac8598b4d16a213dc85c84bf09861604739845721790b662018f5284ff09ac36f90b28447088c85f828504ea0a2c13f86312b76163a13fc3f52165088e11190b304d70fdc7a94223818a3fd47408259217a112c11141d39672074a111d0a11ea609548378b5d100a4a1c11183eb2169088e0048025071642dc42e847504ea435c84442018096088a0fdc2d705860b6483541f3892e12bc69f409b81362c5424a81fa813753cca178df9095e125c5258d3f1af235dc41c87a51ad6161c39481750402125c34681f306e2262445388451082026c41e88ad26ea4a6c35741fba85e37e45498b01163220e45048b1102ea1ca40fd8b0f0a7e04c433681f30f0e2114286883d0aad07ee58a8aa50d4e0e34a178b1929e62c5c3d28df9152600143748893107e3bb457241f39dda1a320a7c03b0c462c4a084c2fb099503de1be8a9681bb2c6458a868715e501a633389b1221d0026034823b01ba03dc12d86df001103de12981090c4e03dc06e814f1bce00d40f98f2b04d608cc3138009077a202444e880d0fbe0374004842d0d1e1d3c790846508ae385c7428efa83e70374004863104ea03140f992851d22385c21683c683e7037400480c5019e385a0a7c10901ee053c2018db303f636dc174888b101a1f7c13f81f31bd909fe01d80090c6209d49428dc3085a118ca2e819b1bc507ee00494bf1b8a0b4c0f981051bd907ce01d838f0d0a1ad422685f1140a52246ea41eb912224ba0a7c10901ee002439d814f0806378a0a7c14f04fe3c3400480c5080636dc6f68dd505d21d3ca38414f8012116c1de410981ba39a42018dba81ef00240258047005e0374034821f01ee042417e81f31ce207ac0a78df51b7638847378e5f1cd22964a518e51074201e433486bd279d053e0f58e7103f6053c004804b008e03740348e1d1e5637b475382651e021864028897083d700243c681eb08ae17a20a7c88b1012227440588a505d2189c7388009008e005c06e806905de49340a78e171bce3a8c790805101ae115c3d48efa85df39c421685f30d721af434784d30e9e168c750414f80d218ec1748009005e131c0a78457080637520fdc0090096037472184031b6d07ce00482fd009600bc00a80dd00d2087c1c781f31c8638e47108e490c4e18eca6883a30d76201444684b70cc609b471241f381ee002408482fd085a1e340f581fb08ae17ac17781a703e50bbe0048047005e03746fa8dbb1cde397c7348a590cb507ee0a780f683e7)) (q (ReplayFast.packedGroup 6 0x45a13ec6910222140211bd2ab009e5252118c5a7030a078610a81c881d303a474141b58c4e13e20d6c53d0f7a08fa0b3c5370c15040e36786e680bf017c123872a81db3ea42268f3481ab0f6c23d84e8809f059c2a18df926fa218c08180ed035a084c0b3854301aa287c6fc937d067600ac73994bb009e00a482886ad084627cc3178629126a2d144ab81b383c22882081c0d5035a084c08181ef2aed040e6fc80ed02ce150c06a833b25be4df402781ad046207142a1825904aa1f944478483091e218a076c1ad01d903560d680d501db169c2cf82871605035602781670a7e37e45ac8095016309f41de409596b2138c6e7404f82ce37e4109853f03661aac2fb83bb0dca4df40da80ed0b4e176c2e586e90c0602540d68193027e287c3b8804f04a60dec5538273135a314c15e80d50205013e9be8167035a03b429f821303661b943558df90bee0eec0da8771143e013c53a85a70bb608dc058847b0b961ba4301813f24aa41440e2827304a6314c15e80d5143629c4aa041b5816207dc0d6933a8163059c109853f036603b42ed937d0b4e172c37481ad01621d5a0d9c1ad03de084c0b380ed0bb614fc9be85a703061ba40b28df900260ef411b8ab3036606d4027831584a60a5211bc34707aa163c0c1930c81db059c29f8df9042603b411b829716920ef41dd81f10302061400985f90852261211bc1ad02ce14fc6fc821302b60c540e48b03046e07c430c853524a90c560b382130a7e06b42a1937d1bf20c542e5805d030a186429a88ef06b7128c92a431582ce14fc6fc83d707b618041ad8231842606b424440ed842617a43c281ad02ce14fc6fc81650fca4d0c09692db160e37043008603130a03b42b692de835b059c2a1937d1bf2084c0ac882f046206c40d68185046e218a118cdf902ce20bc088810f02c214fc2a1937d042600a42ec85010462169c0e181c1068e0e541dc82f9005a02346ad8315072641421dcc01d0d1e10941c4837707670a1412d439582ce08c40e0810f022200a42ec85011bf220bc9be85430b4e0f741c4839386ee2d621c4d05110c50c564b088c68463084c0b3853f046218043558df90a8620bc19d8b58846f1acc3948906846300a46fc8167021e04442ec850126fa150c4178161042608dc11885e90f0e218c48381bf050624f405b8a35091d08c60b382130a7e180c3558df902ce20bc2a194bb16b1059e0b382130bc9059e2d383150262059c1184315872a37e418a882f07260e241d943939bf20c544178213072605b218ac3950426169c18a8df908164c7c0968a6f27320ef41dd8e7309c617dc355890924560fbc7ef43959bf2084c1ca81b1105e0ee437281f4877337e41ca882f08d90e5610985a7062a37e498f83950726102a1cac3bb1ce6138c2fb86ab08f90e4e0968a6e8713084c0148157021e04440d8813b0a020d1e2e583d6862b3f549c386188463143c5ee86fd0819059e09880290426102c0b3810f022206c402e85010dda1df43019340845f30cc2578aa4843b2e941dc8c04823b04745b5831916b50476192831f1881026663c83cb1aed00be31193210465003e00787bb0782005c017869f061a0e4a017d37d046250bc08b85af01f200bc3dd86df0f12003c1e08017002a5644014842d0e8e1a7c78d87670fda21542f987350e66191c18a83470b66026429e833516ca09b43bb4099813203e63ce8562813319742a5402f805e0a044d4402f9e3600ba033c6d905be2a7459480bf15d900be01786930b5e4df4118942f022e003c1e08017072a0e4c3ca84b90f921eec34f87ed0be6033c4aa8564805f16bc9be8231285e045c00783c1002e0e541c98789043a1e5425c87c9005e10b43a3811d158a1a7c4d4822f07122034404889d04e20f1c07e885b01f2247403380990f950f1e313877f21b6137487243958d3e1cda1c9c7bb05261a7c946411d8462003c1e0801709724df4a1782630b5e1eec2f481e5023a1a7c18687ed0525047608b87890f921e5408e80cf0db20b4c54e8adf246e2ca2118d42f04610d1e4628976868723f416983428463003c01485af0f7608c41e080170d3e1d9c3f688550e7217cc9e081e70492509a18ac649121610444e581e70bce1c642a5425783e6258a118c00f005216bc3dd869f13520a043b3885512a608c4323825716a6539212bc9a9046209642d787bb001e00a434f88550c8e1d9c4a9934b05024df418a81171756095a18ac393286508c62d787bb0d3e1d9c39a89a9050e09c49a58281001e4df4216874704620c541a383350e360e4e2898256868f00a44608b65158a0e240c583471fe640648179031007e19644f44347868e47740cd90b087132a242578bd2868f062c999866b12710c56007866485a3206c80342318b5e1eec34f87671352254c140937d022e2552007d37d0b5e1eec21685fb0c5a1a64319876726961ce43c983150576003ca178231066a1c6c289895504af316455d8c7916b60e2462042318ece1ce415d876f050e09c43a38b2516ca1c0c49582d11495003e34c83150c5a1e4c319861504ae50bc2d7876f050e09c43dd87ed061a10b43a3800f066a1c1c34984cd04621e22007c747164a2d94457834711ca1934589800f03150d1e8bb84f3210d095e2d786990bf61eec3b38739062a0aec3b7828704e218b43c987ed061a) (q (ReplayFast.packedGroup 6 0x12c11c801304b600341248c7502f63264063417b82f606ac1a2417b98ea082c11c817a841706ac19c417b862e012c0098c990a3a2d62006cc75062e08e412d8013049619443009475245e06ac0258045002e0054006820b07c24ebc1c586670f7605ec14988f114410f86300804b008a005414485890e6e1d1c35f842908a20f822c4c68116c90036125860328ea00341c5827116e20dec3a18a21268216f4478400d8f761ce4006438b8c062dc418b925b036506ae18b8239002606ac1c5825b049631d43de9364871731d434185430e221c540d5804b008a005408b838b16763bfc24d849120a106ae3418317008a08e400a80130df61a64128865f0e2a20cc9b481a918aa079c0fb85470bd24dc408b8b3b1dfe126c2488295130a16240d546998d060c5c11c825b049231d429e804b0026031a34ac2710d611a46101820d15111a2e34a869b06911a26a798c748d0731d4437838da9e6045a1c5c7ff07160e32340c111070519f63de88ba8cf30b2480243118f1e23fc378831087bb234c3a584ef219d08960ab815d03f900de01b8e091ede00c480540578f72089423b401d802a007433d805685970b2c1ee467185063daa048d437012207f209ec825092227cc09e81fc824b049401043c98792134a177c2ef1a16125c57d465782e64f8a2eac88f11b50b76385872116dd0b1e051952105ba0b1c87b405d89fe3f542b08da30c064b6c5a8805d0bb21752326c64725b518fe09792068c6705841ad459b850a0bd409b87650722223c40a84af11e50e4659d8116826f0e4409b82f50d3e131e1a2833989464d9a09bc2f507222cec1458765004a1d7c3ac87470e0e26e437586fb0212095412881371d021ae49b48b4d022e494419c80b28723131c1c889b8898f1a7c34d837703961d9401286951426091c2638b9d18ea568c06344c7943a31d221ac8150956166a1f3c20f074e2f9a17ac75f0eb20bd421a862b0b890bd621a869f05ea2cec35186570d0a31d4a79811704c6001458f86b712050bd6740875f0eb2131c3158765004a199c32d82f50df2074c33b874507cd10d6740892885970c5c16f8bfa854b1e1c3c787971ab617ca0e9c1d31f4508a6a79849283a7074c96b91d72b220fdc8e241d3845210d41fb81d3238908a6319910f205600c496b91d70e4a476431193a510162294226873f0bea0fac8ba91d1239a08a43418647054a198435c870704e2443c31191b9137e0b2a21ad02b0c66443c06791d1086a19e43ef880d0c4e52d2319d2d704aa475a317c9f7169a0f9a30acb791ed517fe15b859785be28da297cd7719d6140e1938c788083010c31f403f808200fc906435b81ce500206ece7301420ef404a83bb2706005c2fd81e3266a134c2818c750a5e1cdc2cb80dd0da60d6c25184a116650d6e44184af1a6503761ad80dc8b2f130c44184af1a69130e25184a11669123e39886e681e303c4a32439985720e6415e447988ee0d3c2f9429d89ba13cc86c41ff9a6a12c46984199a40207fc05140a1a73239cc14e81990142138c740924508063f82050d383105e0a740cc847909c63f841e191450c4e416401d90db09e6066c174888b0f32203400587df019e112c0504479853a06642719242853b13fc4ed4297807e0b8ca544199877a004c1dd85f707b613fc1e1882f2732494473984e3091e0a741e184e31ce60ef400983bb0bee0f6c27f848f0a0a4b6c14b80150c2a20bc9cc925108f2109c82b90d91fbe033c39f81d5230e09c40cc447988ea100c35a8f3f1eb60ba422686af0bfe3f4c3a3875108f211ec34586811f61123e7ba840322850a76247905721b249047ef80cf05d20a72247c4030d6a3cfc7ee844d122107fe892848f23f101d639e865a80e711bc828814c800b19f485180050c5a01d2002c0051fe619f485180c5216218bc039906d215e42c435a80051fe63d441398287006a421c44789e880eb001425c8ff280e719c4002cf510cfa428c20190af0c5a033c71486892162113432690a70c6641b43118251274a1cfc0ea907f08020fac402880d210e553485590a510461f7c0ff8647259a4d14330807500e6217438a800508f2130c091859721260d0c3614633880618ca326c6892162100c857864d0062188c41646898cfa428c20190af04aa41b474090ad0896189c39f8275210d19f61fb8f508ce30a0c7f9464d84aa41b2319c255215d072e01485f70c02072a317c42d0c5e138c8548449215a021c21990a68c5f111485146138ce210cc3b44241a7a2090201bc03d006e010c799460b8c160b7c4f3460b9ed60b847a445b38bd2151a205c0290815163e59e93b48b0f1cf49934565890a032c30945318a623d7229dc7b10a7622da2a9c4d126d20742260c7bb272106668fb819920ad000e17286270d76350c2a988ab1162218440780030981158e16f82e120f114b64fe86c887f314b41fd83f91fd914b691384051f8d148654885208a471e3c37c83cc89f300d4a9d448f807e222c40687e9100a2184174870f0d12161c94e448991aa14b223ecad3095a288a02fc05b00bd109695c896c88471dc444c82e32a811046009801d02725252002c005278d1036115888488171ee458d43ef946227d217dc11105f50f7688882d323290f1e2398c74877314040278492872b055c0ae867c87270cbc41443478a82) (ReplayFast.packedGroup 6 0x12b458a417d8a0635da0a9c01102a302d421f41218a0a2db2070c1171206001201ccc0726fa35e410a8097146610b438085b1107232f466085e508e235ac1b28513080e05f42ad93892856054c0a880e1024200e415842218b361daa0bcc173064a080c1b6812305460a7c1cb87730eea136c1b3412f86860c5c519812f035208bc11d825101761f3c6b887b7137235e41918c071dda0dc42538c79107e21040bc881d115a1dec354822105350c8e008933a8443164c191929b0da208821a1cba7064a31e219fc4ad1ae1068e0ba81a285f7004493c42f9882e0044428418389fe060a179c62d2ae50b5e18b860b05be0b8483983e520e109f639a873316bd09b63dc8a1913f109a608b885b0009091e29e885e844b085c29f943881ab172c06a4213a97606044dd420ba6321aaa102c20507c63e5a102c3e507fa46aa083c7eb09ea041a0e6d0c912b9070e0ba81a0837f013c1f041ab835608e20dbd279002253820d9c609056a09b20d8c1af095a12bc5dd41af87162a0a0c2c5a30bc5009601282f283070f541eb86032b85060632395a082ff1914ad0416d81ce5004008811a82af1af416787510c4904e65278f3882230854439410f84b2162a078c34305be148a055c6670f05022e51791f5085e47aa032c0110bbd017e02f8a29016a31d202fc05f038206dc008854b0e2e16ca02fc01100ca017c29e866e80ff1e1c2f4405f8022153c05a805e80cb004426f405f836e070438b8268802300a408781110022055c032813b0a0206c4a2a805f065a0584199804f04260bf418a86ef00fe16d42d59455062a2dec12987bf0792142c2378665011617ec46b882080ff0194088810f0022055c027813b00520e92032c01105fa019402f801102ae0ccc0878111009e084c014807f074a0e5203fd32f24c6073418a8875030a0c140c0826d0bf20efc228886280cb017c008821300ca4fa405a847129120c52032c94f0021017e008810f02220dfc01483b8805b082c18940118156004439080ab00be00b45a083b300ca0a241428138805b00b41098029021e04441dc8662805b02ac008807f00be03c40b6802d0dbe550436e859082db004405580f100be043c088804f042605b40bf802d0dbe5504098c2db125100b6055925b04b600b4098417f8052198c280849882db0a1405583b300ca2d04530805e8273009c9e482d7239d04c6055825b127a0a52078c0290cfe1a2c1f7405f8b3a0042016c21300be00b2008c0ab009e0044032825b0dbe03c42a281f481e302ac008806504b61b7c494801100ca4da4027847c80cb227c098806480230044055804f01e204e433285fb02da1514045957b03a62dc41f681b282db04e433285f90bee20bc0888105015603c412d8213127a05b42bd81af0302060c9d7416d8262043c014824712460be49f585ab083904e60558b5881e302ac36f8b5880cb043c088802900c6569428082fa80230194935810f0222013c0148a7f0a8a091c0bf802d04fa4edc0084065821e0444027802902721514078806504fa124a032c545005205fc032849281e3013c2a2947502da06c40d7858f2a9603c43b7416da8ea056410980290bb21a3c2bd82f90bee1804301808d131a4dec9a041398156013c109841125d2022c09c851d1f9504e636f81f48157043c088804f005202ac2808492815706fc59d816d0222013c10985d9044a13a409c84110dca02ac48784930832120c21085b6837f0a240df81c302224dcc02783c682db07bc0c181af009e084c12c825104aa05b453f862081e3084c014811103020cfc0c28b41021e03c426786030a8213fcad08b5881f308145a080f88caf0b7c615438d912a0e321b3c3670cad076e1b981da8b7b1e3c2de466785b627b227cc2db136909fe02184f88047008c13f41cb865a072a110c22116ed194616f89d08b7b1e1c3ad45ad8f722c922c4c02515b914be2898aca8a431484467437f82ba0dfa291c2c905c241aa263c289111d12d625a854107ad130e0f381f70dcd01ae03582df0cf110a686d86b521b106867768371277a06821cdc14d022e0e6a1f0cb91095e29e21cdc2d900090c76291871a840f0b8416f907c80332b3c2558ad0801b00340888207003212bc44a831d07360e762558ae887370c941c5c4ab1501006600c8aeb112a0c862568cf680332cec00c8325063b225446d401995062f0c5b18ba700321eac1b79587108a222444a8bbb0a525012103c111040e08e69af899516c60c9c5e04207822206ae2579366818f12c43d0400d8356003408884c6803308341038b82801b00640068251062e045c063938504174d3c37f8054818f06ac56980c7041605ee0bd831c8417082c193831909523272063cad3158a299c063820b89522502063c321095230fa00cc00d04a206ac02580450472005400c828906fa082c19d94bb16e226bc2de842908a2031a105c31700264da45a680b310c60b7c105852f09522aea105d4230985006600681ab062e012c02282390032045c105838b04ea252a1c5c2950716263ca5d81cb0739082e00c800d04a206ac18b820b270a072c3c3878f0dfe0e6c25188e28717568414a420b95a6082c254831d992e317c18e8cfc841712a40bdca6b108d00660d5800d04a2045c18b80190676031c50993850c5627d443140c78b5a12bc569400d862e))))) (q (q (q (ReplayFast.packedGroup 6 0xc6c62c40538d6a5122019c033223e10047b640338066402402995910069025e2018034806700cc03cc03500a7100c7b640339ce62d4c04b8f6d0066118c083403396a6025c7b691250066115c52b9121039e25243b7874f153d00ce892861f16a6028c3168f6d0062025c88d8053074201e4334911d0066198419f82f30c6e43a4875821f257d00ce38387190066441a029d125223619a4804805311a211d40c1840e80a7014c804911b00f200c442c814101ae43dc26884ff22320fc401a825104b2154a029c05100a643a42e691188283446c1d087c7043e43a42e6911907e2094401a4107929210b417e80d9222e028c8838141111e041a0c2c4ff1faa151c2b085d8806b00d490180d92a8100d60c291231f6e00d434286232a820abc81b84270126033c9d281d50bea16340ce80dc855f5504157845b27310abe0c291230c463edc01a823310122274aa091f313221ceca0e419d8146067422b91f2830b55047db8283206e033c12991bd055e04fc0a09367014650040b6811701c60ab447a8871030a1b7447942afaa823edc1419037019e00c406c9203049a09bc8af917f00a21f4c97f4229a4aa0edc2374093a246480c3119037089a024c8bf873f1f6d024e15791232406188c81b803b274a17d48f980930452012c46181df01ce089a157d0372246480c9d2880d0fbe188c8af8fb7019e3f3caa68193027e045a114d1e907ee3eda0f9c425116505462da815082cf10dc0f9816682db012c0b640cd8cf60332108ca7f144102164a2808507fa2e6a0fdc60304922dc20c2cad515de0c7c54340d99672036200cc019095a12bc65340d985fa1b7c5a080d90512175206ccb410dbe3a0417e8289111e0362093cb391d02049c46d8289024e036606281cf0d0a4e8406c8ac3156a2a244718aa10d224d34353874881b3073c34284af2706323462f8bd3030a20e43d58371269a320c06780d883930bf412d412785fa2d040938289058d049e0fd800505c60b3487a40d1824e0344881862b05fa09d4144828b04a243dc92d90051ed2084471181c921fa10ec1dd90f8842300a406891030c560bf487a869707d6272c87d81810e0e033c2eb88f2824f00a4068910305fa049c34f828924b6084488083770b3a166a108c67701a2440c2b983870a12191c87d8211167243e2108c3e51ed1049e503821121fa034488182290eca4404218869f0eca44049c1812721f108a63dd862b05fa00942c4837729e6166a108c02901a2440c31582fd0c06191432486430c8e0c3c36b89bb146a4e820e4c96118a61022093c4f124a903462018f68815b01340ae815f16a61c82026c33301a2012c1e4804d015a2f2407888da81a34dcc056936107821b7c2fb84cb0452132412d40ad85f60ccc1e4802902ca4d0c06881c9015a2d22068c7e5252e059409683c9028a150426893430582049c10886df0a262f24014851d18ea08a420c8985055e116c06888db0e1a158c06784888423059409687e50db64a5c0a2854107921ee41089363270611641e684830451049e36d83c91792049c1d5869f04210b062b694350d960b02108c76f04224cfa1e4c33307921c841e4862d0cca05aa1e4c54107922d4c3f29373002639cc22b898504510f262a0822907aa1f9426583c9090e115c05043d58cca20bc2fb8457099655d21e4c4852aea2a3c3f243c7935a0b7c492825903f10ee64a680a2874b0e947aa84ef1f810ece4c084eb0dc10e9627589fa872f4da42688c54872b277c1fd86148717180c324945e86ff0e0c04f80a2843b0df454541db83b608721b3c5fd07c1041e083891686cb1beca194363939e14bc8a443439766074a19fc62d0c921982195c62d0cc10bee02582fa836706cc4ee82be864725ac1e042d587f6074a167cb45126e0bd431585550e990ac60e984ef00090a8e92d88da853f4604275881285370b5416782e7212d0a3617382e51e91098628c8a84847b146c2998b208407178c2f287872a1107ce294843683b72d1c07e80ff17a1069620081d283473d247988f590be23d8a0c6d2ab0a3906161068203153500fe01f907082fb1f347b54179803e4aac4cd414b822e057c25b412f9fb2254204ccb7d16ea0d8c5a1408b92964b7c045403999d600e40be8b1518f20c640978ca280730a7c0bc8d7703e621143fc814b0072301c58a8c7901320db42f785730b4a16bc11e4179851a052e0a58d630072301c58a8ba7034635dc151817918f204544818d79053650240c687ab1ae2211492a82610f7a1fe428981db030a35aa0d1cba70296358c01c8c07034a31e20a5c14b1aee07cc42187f103462e9c58a8039120654a20a5c1a30072052c6bc80e102f32e9c01c8c07065e31e408b890319460db40bc80a306fa32f20a5c039180e1fec42187f1174e2c5403682a3065e31e4651812302950a8e01c80e08347068c146c29b29e635c20d1c1a3042e0a7a0d1c29f051a03d46bb81f3108a1fe401c8c07162a14fc1518d7909821f0c3d985731ad6068c92a42a398f21b546bb428d853608946b8423d9ad650fc92a41f38072233460340d38a8e074a01ccb15067e33ac0278ba7054635e43d58193162a07cc251806d24aa22542d88d77065608bc05d823d0a76034c4218845107e03d43f8883d10620a34144803885474df414f41538b6a054a14fcd710537) (ReplayFast.packedGroup 6 0x71c00d82fd0206065c3de853d0a86045c10184af11c609a442d82df04fe0dfc05186fb0cfa0b24011828f0c56034423c82b50479080e08b82fd0072038448182db05be028c164828f01a2079626889ac832f040c17e819703ca08e407041e581be1b741e58d9c832f12bc0cb8aed0daa2bba0cbc4af05fa04dc257801b0a2614fc06f86dd166e2a7c5918659032d040e08185d729e6037c0f284af0da62b1a0f2d4231919040e08481b3038e0bf434282630206080c08b870303ca00141bf831f043212bc6368c8d17a620e42cc8371114e320a10cc01b0a7a1ef40e382fd15622adc4c986fb0cfa20e401182af0582133ca3442038206042417e899501c212bc09b4109956a12bc62f402b838e006c17e88950f7a14f42a18215131e25cc77f802b021219f43799574838f071c0fbd3a104ae1b740f7c1ef166a125c6ae41ef895e125458641e594c60736257885a8397237c99c82b6838f1a7c0bfc48b05dd04de9b38268824f057c0dc8218820b0bf449440f985fa166a015c7110935006e00d82fd020a00ac14482a2803703e4315813705fa50cc1308677035a1c7c3a2802b01f218ac082813705fa50cc37b86f5003611b41df8126826f03e4128802b05fa56840c0817f061e04dc4c7938306ee280c2608b64826f00ac17e80f904a205fc187818104ea0a2434f81370bd61e141ab80d91406088c5b28065013d04de07c869f085a00ac17e825102fe0c3c0828289051609d40f28217042a0d545b2809f220e40948b7803b0c4e1cfa082c25501f303e446d828505fa036408285c904b651d449d410585fa1c8407c8ac50356569c0e9410394e612bc5b140f9850a0bf401587c081a70b7c1ca865680570a1401581d101f20af415c86c701a6094408181ef01b2143444f893a820717ec301810281a700ac0828137086a0bf401580f9057a180c2fd813704ea0ae4144810503a21b1c33a81ef0a1a034a09bc02b01f20af4363860305fa50ccad0825a820b00ac07c82bd057217ec30182fd2632040e13a82890ce903e607382fd01d600ac07c816b003e092ca4983410c06192413a828913860b1c5b2872105620b3207cc017020a0bf4075801f0056074412d80f9140600ac0e880e705fa43240b580d681f306043718b4c81e70b8416f90768057092417e802b124e03cc07c8217042a09d414482fd270624fc94c81cc81f30bf412481030f7603e2081c1cb049204dc18580f3005625cc08182fd0512131c16e81b30811040e08182890516071a0e5c2fd0492172409b80f300560a240e589730e661eec11041cb851209d45c680e7057e309449d934105fd04de17e82490056096a07cc1370bcd03ce124956d05fa00ac49380f30b46118c36692990b920732079c1cb05fa00ac493946d01f2246c07984fd25324f6c15a84d281f30bf426880f90599072e17e802b124e178ca87866d0b46118c08b86cd21924a64166402b85fa0d9417e95a102fe0cec324831303ce072c015837706f1072ead082fd0c9205fc18981e7297607dc37381cb030204d4380820308c6154c0e6cbb3022e07340e942cd92ba0d0a124cc7505fa1a74124825110664da40f781e703ee1b94166871f06350b3663a869d0599092663a869d0d2e072412494c105fe036449d431b890e124a181c4b10ab10bee2568a9a85c70b7c1709070859b343c249427f91e6171c192831b159107e69b487ad072e152a09cc32115d504be82894990d6503de07b8139089a3f1a048c46f012210aa07bc4470271022e2d7828726fa4e64a5c84e70b4a1eec07b8ab9152a0a4c2f9873525be2a5439a80f726fa022c1dc845d075e0a6c0d9409983f2022e92a808b025e0264036836a8083083454c403f808209fc01f41b3894612845614029805206ca109c029042509f6014827c80af00a402b42c78052161a03ac02900e901960148064821300a408441878052061a160c0290e7904ce0148132854f00a4153401b8052006a157c029073d09860148348847b00a4181421f8d6a109a102c097007507ce58483aa81a7059c06941a182da496a0cec36724a905d6293823d02e9066e7fe844d21c1060e7a0844d1fcd05d61308a7a828315f42bb858282174da4148854c81bf026c20d4049809206da021c0430e9e13c40f940c187ea00d201dc0c1006a550c01d86df1ed9030601d82551ed900ee060803b1f56037c7dc84450216060a06fc03b1f56030417e8f9901be042c2168443085e3ed47d787f328e6169463a410b80763eac06082df0ffa13ac27884e109ea231c7d98fb51f62017405140df80763eac0608f37088e4dfc3e680a307e6231c27884e11f663ed402e8fb0807705d401d80c1028218b41df80a311160ba406f880c8077050479b844d0c4600ec0cd80a311160ba440685f5021627220cdcb530181060e12c8f98828303647dc8047018218b4942862308ca116c7da8faf0e9e2644451880f11162d4c05140c1828209cc01a954101b23ee435a861d1e6e00ec226858d01ba03042fa8faf08ae24447da4141aa8205040bac0d91f71050601a8f830cd61ad40ba8141213905d6216844d27323cda0a0c2e905a6028c0b68f8e8183187436080c11e6d037e0518f37089a17c47d7810b01be3ed2085cf37033613cc085411d840a469c8d283f11f21041e0ba81a10071035e08e8b7d1926)) (q (ReplayFast.packedGroup 6 0x62625784ab165d00be01792f482ff238c2578cff29d632320bec2cb02da158c4f5417984e241a20abc35f01321022076cac11ef103a6521803a811b0b9c7a440898ae21d4403ec03b08020fdc8f2407b94164a6202ec44d03124bfa021c32503a500f6046887680070ba40024001800209c4001400180023cd41438002800301747b580011f3603647d48f810cd6010c01e89c50329000e0218fa5007a00047cd80d91f5200ec3aa807d1f3e187c001808900f600147c084f30436181421e8f8d0aa21b347d0400380023e6c06c8fa900fa3e7c0218fa500763dac14b800500060be47d0407b80f6022603e804300023e6c06c8089050611c203dc00504f201ea03ec03b00023e6c03e80050112116c79a80e91f4e00047cd80d91f52010c7d2803d0d6a15bc451880f08260f147b540e980022d4c7cd408980863e940008f9b01b23ea43b78a150d6a2d4c7d3407d80863e940008f9b01b23ea401d8755007a1dbc173807b08b631ba03dc03b05ce00047cd80d91f52010c3b78fa501ea073c41a404380023e6c39d804300023e6c025805d00e23dac06c8fa91e6a17c4ada8f9e80e306dc0c0405d80021b7c7cd4043800a00047cd80d91f52010c79a805d00e23e7c0438fa11fc605e2038cf3500023e6c06c8fa9088205e202ec005007a00047cd80d91f523dac30585f11f3e115c0438fa109ca4952021c0010e763e6a01ec0011f3603647d48449086603b47d28f9f010e02242b58fa103260714002803b0ea201c4338400180023ea401e8219005500f601e800100563ea201ecfa509e200047d481310ba60eb43a3937d007a3cd449b81d7109e21f45298005022e50bc06f403d80020a2c7d4400180ba3e9427880431e6a00f402e8fa500f6213c43e88530fc203a41d6807d089e1a144e282770076067c00084ad0b4103a61d6804300fa01747d28f6b09e20cc4172815680870a0c7b5805d1f4a09cc0218f8080bb01740748f9f087205fc141817c82ff03a47cf8669087201741d68f3500fa2324426889d25fa00ec13b805d075a05fa074c05d03960eb42b58f3500fa00f44648853101e03a47b5925902af09c401d40e9875a072c02e856b1e6a232442788a500fa01247c6815704ee00ea02ec83b075a1a140fc89591e6a072c02e88c90452213c7c688a502ae00ec0748f6b03021ff20fcc8b90395017627581d303960eb41ef8f9d00ba24a20e5c3ad0396095449041cb800a3dac7cd844526fd05fe342895902fa3e6a03ecf351f023e6c03e891e82f30a0401d407d84aa01f47b541738f6a259a09ec2c50239037ea7980df020a04360d984a109461b6459941058b0a1b640864101913e0412070c20b0c8e193c39140c189622fa2052c62d0481015e02b833304120264052824904ad029610481b080af015c0bf8543026202942d683c90ae61ee438e86f5137204f446d8541167608f4060831902f2274c8e740c18a86236c060809906be144c09e823d02024d6c65387b512ce05cc1be8c8e814b05fc02b8543027a236c59d81310a8202643dc823d01c2072c3ae80a506321c442a081f9047e15042a1889f270a006211fc25505ad07e695583cd05be095405940a5813205fc02b85410a8604c446d835f0a2604f411e80c101c2072c2b987b9014a12bc344830d14f9072e04c87b90ece1ccc2b382810b2e072a070c54302620f2420540578412095c0bf8209167606c425785af001e038402b81170072205429a825103f1015e2d6889b0996015a0bfc01b0f7228043b3817f079208fc59d816b255629ba0bfca010e3e082412b817f0361095e25183e084132cec09f811700da095c13082090946495416c853084c30824256806d0c7a04fc59d81db0ab2045c298425784122cec12b863d0271095e59d84a302990826104851300da2cec9fe809906be030446d813d064a559c4cb4209813214f410482498b5e003c970420981320d7c25184af15c64954690820918d905fe3dc85af00ae1d9a09ec4ad095e33da060cb3b0271026612482fd13ea28643f38b3b27a20cbc3a0809903fe1b7c060409984920bf404c876f0b5e236a04ccc7504920bf43b789f514321f9c59d93d1116a1cd439c87b90abe0ccc197869302fe17742b3813d013109263dc826d04fa04c43b594f301f105fe120800f0c620ef405088b50ede2ae400a82ab090205fa120c00f077508f61818038844715e45744043889e010a110c2fd062905060a0830083931e140e44197894a065a10cc2fd05e9084e09892c6841f18bc49d420384e61a520ffc24124b507263c88310832f07fc57f418193c21852001c4dd0005035606a868c82a70604027815318e9063639d876e83030ccc02788db03020634a11826a831b36742558d9a830354541e540c1871e030414d4139879e12ac17d413198ea1a7c0154041874e0102085d10d21ae43ba020c20f00820f9a082c2850391040e265856481a304e4257839c8057071c06881030056013c0828289021504160d580d90209042e3158d0f04260cec35084610c1d040e06880d900360bf446d810306be04c412a825104ea019427c852d24b9040e06888db01b2006c17e828504ea0a2492d84c72a82231c03286c904a2193408540d181b2034446d8a110512040caa08181118d040e06c801b05fa0a1414484c7118e0d1c0c640d181b2) (ReplayFast.packedGroup 6 0x954129809f125203e404480d080fb032405180f901a201f412a825312520226193808a80fb028c63a80d10262031406580c900fa02d409c8115015e046c092808906e2176446383d32a6d046e3b78ab908be121208ac0c9022901f606280cb025a028c63a8131019211bc14a94890eae1054068807d022b096444c954102030b94045407d827202bc080956b0bb201f41b6808a8147007c009804f013e046c05140c5818a124a04fc0c5042e013c0648255013e037c141828516b211bc23d857e813f094c64c8255042e013c00780c9143e4d0c0b2812b2a82027c129826f09aa022c08a82db1249031606f800f013603140f74155814603240aa82591932231c10b804f09762d3400980cb0aad055601388a902c214fc52d40a3809e003c0ab8155014601e4174808a82ab022c1d481490cb253ac5f4837319fd03260aa80c902ae1b7c045808d85ca0524201808c82af096412a80ae82ab1b7c064815511860964057415580760bcc04b40c996a60814064800f0022022c1d486d902290326098804b0cca1b7c41785f902aa1dbc2338ab908ae124c24281f10192032c9d7822b266d05565a986df0022012c0aa8161036e022c51d83b10b19055636f804b029b06dc080414985ca290209ecf6305d23df207ec08b229e3df483e84f30072545407e4137896233fa097c9ab02da090a012c001004a074a031c2df00c5043636f9540821300d41fe86df236d041e4ef865113c504161fc88fa815702ac04541038c722e5420288128203496c04540fd975201b458b40f98312365c2568b3281e3081c0019114818b1b4c58540bf81e2022a02dc05b049500f623d803c815f223c045409d813a2a1c04586dd14f5027600781ae81170424045809d11b6003c64695851589027646d94f311b6003c64680c517a60dc40578b6300da1eac61480bb2702027463693a1107202fa062c8db0f7a236c0d987ef18d902fe46d800f191a2d8c5e98107190502be0458ac2814b0c5c032825b26ce09fc141829118aa096c024896e811712bc0458ac52742175c46d81b314e6003c3de8ab7158e1fbc084883915122aec0e18abe811712bc46d800f2b022b1a00ed051003a1242043c0df022d020609e93c8804b0fec8e4400f804a003c2d792e11352009202cc1cd12050096045808126fa246408b82350ae6107c01280a5029a2b8c92a819d07c2021c02c8099152e02ba043cab715ee0c9405f40598786031426c835f0ae601647ad86cd010e18e414381a280b3033c0a48155277a0162062cf5d050e033c7fe40a590fe0294040808b0f7617ac0f3937d123208d420f8025018a1e5c55c80fd0a1a0a1c07c8117091a060c28f819a81fb0f0c05886cd010e143c179810101fa0dd4a5c92a309a5040608b8265172a0a1c219844d0d6a240c7fc40fd958a14cc5b184a914e50316040808b0f76107c0628293002e0ef2062c0a501024df448c8117018a4a645b2833505610316040937d1232045c05283390562031407cc57502ea12a436c8887178103160408919014a0cd404583c326fa045c11a81b3097a204c18486be814b022c04080a5018a4df407e80811232045c20f80250f76096440f84d7099a03e4481819b09b212742018f5a81f3045c07c84a910b6066a07cc11709b210a4254885a818b020448c937d0116045c07e8e7300720094254821f10b63d8c20190e6814b39cc390408ba6fa0094040823512320294045811710fe186c1ee84eb09de11347fb40a581024df448c8117083e495486483a50d9a100c1d98255053e1612040c0a50102043406240a590fe0312040c0c510fe02049be94f3022e009439b853d018a03f407c4081804a1cdc29e80a5010103e635990510bba03e409786190c1227ca07cc8eb088e11345bf40c5818a03e407ec287013103e60829254818b03142ee821726fa03e4123815700ae2bd207cc0c5042e4df408b814d05b2495457185dd004a0d1407c87370b822bda07cc0bf0b022adc7ff80cf1ebd031606f937d022e031407c854b0e320e6c73982550b0a0b8c1fb860a81f3495429e8104818b4df408b87bb0bd2067406e87708103138c05080b11b9d009601282890131009634d81c70f76037c07c85e903d203141448025070e02040808486818b18ac68740afa4aa0f840a680fd15c611742598d3315fa330c0b9406385c241ea023c18706b900ce17490cc80470a1c02393730dbe4e640c680b500460814007817e80474e6405a802327a203149cc8465008e040c0c6845b015e09cc031957f1072267c21681370066100c3a987511fd5040e081897c806700cc01d8035033228943b4413789fe283c1914063a732063422d80af08ca267c41c80c5097217eca3580630f2902be9cc80af0319040e3a98034815f003c0fb406388060a744be40238046018c0d093a080c7223c9d04023a732119422d8047031a003c4cf80af016a096c0318653044e092c44f81030e0a008c2068225026e0dfc2578902831b0a0c143818d16a609642ea418da7320a1c05a80c5031a072c13982831422069a0e5c139024a164c2cc8558834f116c23280c5075a00cc01d803522fa47c430989d4833b16bc0ce41a5853a438c0d39240824b069425684af1b3103fe07f83250a3604920e2c231050e167a0d2cb3509562cc20cfc1a50001065642d84b11205))) (q (q (ReplayFast.packedGroup 6 0x30d42768b3b1789010e36e822e808308bc36e808a806f022c07d8329000b074c0068004805b14ac9dc4029811626fc013c00d015d005e0138b5304b205ac00b808b033e06c419280d0802f00a401382590e3e28045a986df017e1ef49b986eb002e20a2014c6df04b22d4c013808b005200ae07981d280531b7c5a980bf004e0bcc09a816b1765009e013832b04b22d4c12a80af04e2020404580f10c16008c92882511ce600a416f82e120ce05e47f7805125fe033c1f587d920e61f4400c806f027e09fa014c42d0116008c002861f05d2401c87780cf25fe01749d987d7092a1d3c943817d08ae042a013c2590102022c5a9825501e2008c92880af005218b43018643004e0cdc1a5837d069e196c2e287bf0bc2176c0be8071005606ac00282e90316401c1c290ee805718fcabb4029817e0a0405540278c8a130c1c5402184b209540878365011606c401084ab004e0c9428a822305be3dda013c1d3000214940368b1c804300846c28cf70a4a010a010c53703a60c942568aea80330954128810f0522018428e4015815a0322006c037004200a411b800d002a0a049b8853f0a390056014800f001a007401580210bb6006402080450fde045c013802d002901160078862808300dc014800f0056008400c808b085a020c4a582db168900de014800f001a0074015802100324f44308805f0b62169c1108305071100a60108029022e00342a38507027600640e0803708f6124a01bc1310b7d00a60b0802905060112014cc7500520044955813100320034080864b0ca6191c01b80c5096900de2a283d1092500b601e846e8053057c0088131004215cc00c808b0bb21cb40b880290b7209ec0c7804100e6414492a898708ba4c2c66287f71a5a2104984402982be004439685d9255605640988019001a00a41ec8601012100a6010800d030a1764008815f0aae04c400a806703b216ea00ac15f00221cb42ec85570afe052c0ac816101160a540ff8351011e00b402a86070bf60052010c029022e057c01081310032003463a849308e611ac23d872c805300840988019098a31d2010c00f00560064010802708e6021a013c28327a20112010c00f0056006401086b30506017c022402180220064007802b098a003400e83450a96495427f82b704b20fa200cc00d0046028406c86650bee0064010823707b614fc08b940108e20854ae584b68043006400686650bee1b7c05080d902da012c011808b092611c420a95cb01121db408b81b1024e4fec07482eb00da11a200cc00d02da012c050851301ea15cc0ef8027062e058409093d10cf604cc2d881b100324fec0918020804f00340b681df17150036045805b001a094c12a83c5004e039c05e400d80b6045c014800d0372016c9b8803702da0be4a0080e300d621cc600407188961124097406b849e170c03f8b26806f016c014800d04b2064c1449371050e01d4045400d8052064c02d9371050e022c006804b16a605b40be807100d6112c067825f0c4e0752006c02906f6064c02d828926e209c4143808b02de00dc006893700ee4adc02a82b70d722c1405480850146472c81386d5162502a68b887cd21dd028e04291cb0532409a042c7cd221501de49b82cb00d6041c27887cd02d201dc877400d8052016c9b8800d05e2022c0db81190bfe038c06b82ad12b900a6054808b24b605b4073805b01ea0e440668251010a036c33d81b7001a00a4a5d854b26d228d2014c08b24b600ac12880b70aa615cc13985130cbe19740148b4501be16c405181ad037e326c2e781ea81bf144c600811f004303440d881ed004207ac3d58d9881b702a4045925b01ce016c1c8802b019a094404280b704e605b449680db01be2c24239814081bf039c0158251016e036c02d810f12be152205bcb5507320a9405b40db842a09cc1018609148d0336054808b24b6096c0fd816d01ce016c0158635019a28e4a67801505290336054808b24b605b4015863504b607ec07382f7052a06dc00ac013002a00a412540a985fa021402f829500b602a402582f92802038c0668673042a3002066c05b280203940b6804b03761e04066888101b61202054c25903ba022a051cedb0b620c148288ae2810b016c08b40818262003c0154075810a4f2405481dd08aa23e4138874f029e0cf2033c37d0b522b9a02dc1610116019c1e2866516a605b405680890bee496c12d81f102b20584008805b10ae07241da800f0a89011614380450299019e045816100ce0944013804914c1019e0b0808b00ce009c12a8956804f473c08e808105020b0c013406782c2028c03a816102be0044045825529762dc4088800f01be01f40db87dd29e220e4059809b00ce1b7436c957880eb05840ac802d01ce00442a181a9026201242738b71043a096c30480752ad2084c63a411182c229fa016c02d27c10406a7680c588f611ba040c081239d028e024825a811300440af872e803b150c29e801d0f7a08dc5a689d30e39007605180c50e260bf418b85130f7a003c07a80890bba045c1c68edb105e00741f08ae30b9e07ac1978c9a818b017c08b40a38c220226088811680fb032403e8089014605540628c990a3a040405940c581120452051c0c901a2028c12c81532a82022c05ac36d0271028e06880f90192019409c808b064e0db445e40898192) (ReplayFast.packedGroup 6 0x26cc879840100621d1c0174005801a003c1c182710009002e199800304a6226419682530116009401f800b06fa01444aa400b80460cb412980430252002c58483ab0079010e1298954807f00fc081837d00a100fe081812903e6010a012c32d04a6022c143802529de2552012c003044a085c007803f07060c5c31480b912aa0d3c0e880470f120092023c0030bb61b1412f402580720a8458480250cb233b458b8d6d1aca3024652820d02ed00fe001931f06c600fc0814045842e013406440438006451c7bc8405229901060018f7d22a210148a5403d800603b201ac36f06c22b82019c19503b500a619b8b66800b012c0024025800645441ac80111815006e001874f1ef1004600189a2800f000c7bd87091eed001610b87e30bd5000e0458007000600340088005045a034a008c08b002e001c008800505be1de2008c0070116001411684030301001e0458259000e004400681f4802300141168760800f022c1728259000a08b40038023050e03a400d8034800f022c17282fd04b2001411680070022003404980e90037101451d401184b2093c003804b000a00449b8801b004a00a40039371001a374c63a4029800e10b40c9804b05f20034313808b2ada00a4413811913ca059a014c005045a260c3068942804b27bc006825902260ed4071878f12fe2c9a00dc00d05fa0e042ae934b04ba04cc19a401184e20964003800d009600140ae8011004a26bc1be801b0b7608dc02387850bd5006e12c8271004a0df4003815d06660034045801b0bca34bc36a81968037096400d4025800e00441c18747000e003417e808b000a00941699021236a051c8b6402581160014116840307fe260a00dc00702ba0044397808b05fa00141168471007a1652003c08b000a08b44aa4005800a0a1c00380058116001400b82e50409001e002816d006600a417682fd000a005c116925111422014408800704e2093c04582e900364adc19b8057004a010c154908d080a3d3200dc2ed045a4944450808b05d220343ef82fd002e08b400d8a512002424497f90e68037022c1748809113a201440882fd003600942e88042805300cc0038005002e07441169251114209c402883370051007e26b8393003e0c72014c2fd011608b4174802900ad00fe52485cb0c060f6a014c01b004a0aa44bd84051ff90096174822d027a1014870401ba11a1014014400784e200cc17e8005045a18cc92888a1101222740038333065a056c0b181d129de254c0fe801b001e013c1128383066e00fc0658025079a028401e85db08e10096045801705d2009402b403fa83253c4ac182bc804b02540f1842d01361ad4a1185ec803700cc003832d06660014019800b02b653bc0b181fd03a218cc13882fd0116552c3c3879701de1a1ca0c833706fa0dec09481d907560102005c15b29de058c0fe895305fa02842de85cb007a002c3b1847080171a9423f8476800f00cc138824f007e014c19a8007000a152ca0786cd01ba003c41c81f6800f0bb417e8005002e08b43199251114220343ef880510c2204404580a10a9610b427b84ff05d200940c982150b6225a435c801b007210a425f800b000e029c02a9000804b003c17e8383008a11c415a82b3069e0d3418488e70bb6123c2e5802508f1014e17e8005002e08b431992511142201c3e28809113a189c0458009065e1c5c34981d129de016c17480950e0e003c17e842d0fde0e0c19b805700a6078a02dc79101422b3436288e708e1015e80090910552439a021c22d008625ea02ac24508063d2a022c03d159a1cc42f08516807f00cc138803f0a9e0bf4002863300120cbc3f68b09008a0dec028c2b90f160aea022c2fd01160e0c1d5833700830ba40204043a8f63fc201fc03311ce153c002863300120cbc38b81d1008604a4553803e808707441be803f85720e8c2b480eb08fe3002019c08b000a05b400140299e9a06d47c4402588fe1a9200dc79508060692009c03909561562002c01b001a004c12c808b000a08b4211401b84ce004e002808b002608b401482e507f600ea009c2e514890016019801b16e2180c0e893e1001a001412c80e701de0dec08b92ab264a004a00dc005065a093c12c8033001a045ca4a837b00aa01ec301801387b624ea002c00504a200cc2a9800d0116004c16f8538802700140098033297601541a58337001a022c00d8287004a1f3416f82ce804b0b7c01f40058066003407a808b05be00040028405004900fe8b891cb0552409a009c033001a00fc02193e116e21b1c0e88013264a0dec08b4013806600fc00681b70026022c5a682df041d010e12881a9004100fe019800d0e4100ce14380430066022c12c82fd007e041445f845326fe01141fe83fb21bd01161d287cc807f232c1fb80f70f9a127caac403380860964021808b05d2022c1278033045a00fc17e816f0466201402288ed21022044028863b048a0bb40e890c704e21904845404585d23d52021c08b00070b7c00140419ffe4394154908e805b00b461784af154500b6020802d001e010c0458aaf0daa2ab2016c02d095612bc5544043805a12ac0458043008a003c02b8aa8808b2abc020c4af005b022c11780411872003c61a8aab008a2f140168057186d01160228b4f008230e40078c35155600440a884a7186101160208c39001e)) (q (ReplayFast.packedGroup 5 0x140188017003200fa018c00504e20a1c045800d0262015a00ac019005d004e00a800500261ef410b8543035a038402680308027005400280410a8200340098053002e001a029c54104b6010e44f80428083005402981448053212c0bd84b115a5005600a800d009e005400680050082000c17c82ff04b500560458081000a05ac02a8059002e055ca5d825104e20a1c05f80f10c16154c1e38a7f04220aec1688029002900fe16b803e80b301f4002808b04e20a1c04080578c16002c201806280ab00143f28217143a02fc0b28935025a297a029c0ad0065014600082d50049013e00b8032800b0bf412c80048097504c1b7836d1695000e0018362808f000c03440438006097a020c0030a4100fe001910a807b000c0a1403380064c4a018c003226900be00180b2804b000c884401f8006444a00dc0031ed5005600190ee802308e406393668017000c0009113222a43bc8038b730c2e0172004c09d01762ef45e089d71709001e00181e5017d0016045800b000a094c0068003011a01e2002c2530006002c003808b0a420d8c00280150011001600185210016001c002808b00224ab4004835b147500460018521042a002402f882f0096183c3b6400b8006094c44c80030016004438b808b001a001412980070036151c009837b003e1e240de825f12aa0cbc0c8401f801a4adc27f84fa8037000c011800d04a6255400d85b10142097a00dc1e1065e53ba008c0050016001c045800304a614841b18011002b19eca4a866500960be44e985f7054e0f6a008c37b04a6000c197852100a2040a005c253000e001419a824f00160dec2a7800300f6503497a400b80060014003800b001a093c19a8253050e08c432a854b0d9a0c2418385111132000c00682310d9a003c05085b10f1203f401c8011095e2c62008c0110806006a005c00304a61484001824f066a094c1bd807b176655b441781c509c602c489f400782a600161298003000e00140458079011a000c03c800d0a4208043d18a3d080a290a004c00300f20a340a484050979001e00281170006094c002800700663d24201907a800f000c045800504a6001c00782870706002c44c80030a7a1ef44aa834d0012016c12f400b8f7a002a003c00304a60014003800f0a9e4ab402c9076800f000c002833505da093c129828707060cdc02c8f4920fa41ec8338fef000e05e2005c00306c6007c0814007a8f619ac40b932c800b0014003800d002a07d2003c0050116001c1298422800f0ccc06440058006094c005800d050e05742908363008202b4025872f105e19940db81f1085a17dc00280d501f2562c1388007147e) (q (ReplayFast.packedGroup 4 0x954045826f05060a040028099000e06b400680130002002c00a806d002e2bbc59a8b2301fe2c6200ac04b002a030a00bc36906de238c56b8015842a0d4c9b5401384fe12bc40a400d84aa19f2003c003050202640038009824a0014001828104aa002c004808a8017042400040078362002c00182810116093412a800700da0292005c0030502022c04c800b001a02742568bbe801b0c9467d813715dd002e001808b050200ec004c36f01a1001e04c81250132001c00488e300da012a004c099012e001e01d836f11c625941b980c0800700240098005000e005c045800b002a000c12d82ff05f200ac30584050356007a005c005004e001c00b800500260034011808104e206ac0054015802e0d94010400d800e005c002825b001206b402140078066001c009800503560032003c005000e0036012801a800f0024003801d005d001e0028009035a29b400980070072005425788f48013003400980050012006400b802704b6000c17f82f9015d0066013801100a10026006802d002600141af8019002e096c11d854f00060bfc17c8047007a002200cc54f0065003600680050032013c010c25b28ea000a00cc00d002600140108720801b00140138013000a0a1c138800d086a006c00c8017004b0fdc01240198262002a006c08b001a) (ReplayFast.packedGroup 3 0x3050200140008255000e002c0048099019224a2005c217013e326402285430f7a03848e7400980060a040028255000e002c00080651421001e0018281000209340458285000e003c04c802913ea219a003c00305020014000806504aa001c5088217013e326402285430f7a038449d400784aa0432000c00304aa022c137828305020014004800f000e0004005801100da012c00680c28023003c471800d006a2bbc1b48ad6801b0854629804926d5001e00381aa8013001c001825501160a04002800d0002002c0048b3b036201b405a93f715da00dc54640098012003600880078006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31829 : (runProg 6 (evenMask 217) (s31829,get4 s31829 0) p31829).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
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
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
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
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 43] [30] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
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
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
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
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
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
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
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
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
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
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h36 h40 h58 h68 h84 h86 h88 h90 h104 h106
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u100 := (R u36 Z1818 36)
  have u49 := Z2507
  have u113 := Z2508
  have u122 := (R u58 Z2965 58)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31829 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3465,Z6898,(R u1 Z4 1)⟩,⟨(R u15 Z760 15),(R Z4552 u96 96),Z7728,(R u15 Z760 15)⟩,⟨(R u40 (R u36 Z1836 36) 40),(R Z5172 u106 106),(R u40 (R u36 Z1836 36) 40),(R u40 (R u36 Z1836 36) 40)⟩,⟨(R u113 Z2530 113),Z6062,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3756,Z7058,(R u1 Z213 1)⟩,⟨(R u88 (R u86 Z1113 86) 88),(R Z4747 u72 72),(R u88 (R u86 Z1113 86) 88),(R u88 (R u86 Z1113 86) 88)⟩,⟨(R Z2024 u104 104),(R Z5577 u90 90),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2744 113),Z6282,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z478,(R (R Z4024 u72 72) u106 106),Z7223,Z478⟩,⟨Z1364,(R (R Z4876 u72 72) u106 106),Z1364,Z1364⟩,⟨Z2218,(R Z5752 u96 96),Z2218,Z2218⟩,⟨(R u127 Z3061 127),Z6622,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4360 u87 87) u120 120),Z7444,(R u79 Z646 79)⟩,⟨(R u86 Z1546 86),(R Z5008 u96 96),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2355,Z5855,Z2355,Z2355⟩,⟨(R u63 Z3244 63),(R Z6781 u68 68),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3542,Z6968,(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4640 u120 120),Z7761,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1912,(R (R Z5418 u87 87) u90 90),Z1912,Z1912⟩,⟨(R u49 Z2547 49),Z6102,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨Z269,Z3816,Z7107,Z269⟩,⟨Z1235,(R (R (R Z4799 u72 72) u87 87) u90 90),Z1235,Z1235⟩,⟨(R u40 (R u36 Z2042 36) 40),(R Z5634 u106 106),(R u40 (R u36 Z2042 36) 40),(R u40 (R u36 Z2042 36) 40)⟩,⟨(R Z2800 u120 120),Z6434,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4078 u96 96),Z7244,(R u15 Z517 15)⟩,⟨Z1401,(R Z4892 u72 72),Z1401,Z1401⟩,⟨Z2249,(R Z5804 u120 120),Z2249,Z2249⟩,⟨(R Z3121 u122 122),Z6690,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z692,(R Z4402 u90 90),Z7585,Z692⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5036 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2374,Z5879,Z2374,Z2374⟩,⟨(R u127 Z3263 127),(R Z6823 u68 68),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3615,Z6996,(R u1 Z44 1)⟩,⟨Z936,Z4680,Z7837,Z936⟩,⟨Z1934,(R (R Z5514 u90 90) u106 106),Z1934,Z1934⟩,⟨(R u49 Z2610 49),Z6155,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3874,Z7126,(R u15 Z315 15)⟩,⟨Z1287,(R (R Z4822 u72 72) u90 90),Z1287,Z1287⟩,⟨Z2108,(R Z5699 u120 120),Z2108,Z2108⟩,⟨(R u49 Z2930 49),Z6510,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z579,(R Z4134 u90 90),Z7279,Z579⟩,⟨Z1465,Z4913,Z1465,Z1465⟩,⟨Z2278,(R Z5821 u106 106),Z2278,Z2278⟩,⟨(R u127 Z3165 127),(R Z6726 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z715,Z4456,Z7644,Z715⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5054 u120 120),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2401,(R Z5968 u68 68),Z2401,Z2401⟩,⟨Z3317,(R Z6843 u68 68),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3697,Z7031,(R u65 Z129 65)⟩,⟨Z1038,Z4716,Z1038,Z1038⟩,⟨Z1960,(R (R Z5540 u90 90) u96 96),Z1960,Z1960⟩,⟨(R (R Z2694 u100 100) u120 120),Z6210,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩⟩,⟨⟨(R u1 Z426 1),(R Z3979 u72 72),Z7165,(R u1 Z426 1)⟩,⟨(R u58 Z1304 58),(R Z4848 u72 72),(R u58 Z1304 58),(R u58 Z1304 58)⟩,⟨(R u58 Z2144 58),(R (R Z5729 u96 96) u120 120),(R u58 Z2144 58),(R u58 Z2144 58)⟩,⟨(R u58 Z2987 58),Z6570,(R u58 Z2987 58),(R u58 Z2987 58)⟩⟩,⟨⟨Z607,(R Z4180 u120 120),Z7351,Z607⟩,⟨Z1501,(R Z4975 u90 90),Z1501,Z1501⟩,⟨Z2328,(R Z5839 u106 106),Z2328,Z2328⟩,⟨Z3218,(R Z6745 u68 68),Z3218,Z3218⟩⟩,⟨⟨(R u15 Z737 15),Z4506,Z7689,(R u15 Z737 15)⟩,⟨(R u36 Z1820 36),Z5137,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2499,(R Z6011 u68 68),Z2499,Z2499⟩,⟨Z3380,(R Z6872 u68 68),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3491,Z6906,(R u1 Z11 1)⟩,⟨(R u15 Z764 15),Z4602,Z7737,(R u15 Z764 15)⟩,⟨Z1873,(R Z5176 u106 106),Z1873,Z1873⟩,⟨(R u113 Z2534 113),Z6070,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3762,Z7071,(R u65 Z227 65)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R (R Z4754 u72 72) u90 90),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2029,(R Z5583 u90 90),Z2029,Z2029⟩,⟨Z2774,Z6310,Z2774,Z2774⟩⟩,⟨⟨Z483,(R Z4032 u72 72),Z7228,Z483⟩,⟨Z1371,(R (R Z4880 u72 72) u120 120),Z1371,Z1371⟩,⟨Z2236,Z5792,Z2236,Z2236⟩,⟨(R u58 Z3085 58),Z6662,(R u58 Z3085 58),(R u58 Z3085 58)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4371 u90 90),Z7479,(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5022 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2359,Z5859,Z2359,Z2359⟩,⟨(R u127 Z3250 127),(R Z6787 u68 68),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3566,Z6974,(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4654 u106 106),Z7782,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1922,(R (R (R Z5428 u87 87) u90 90) u120 120),Z1922,Z1922⟩,⟨(R u49 Z2551 49),Z6121,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R Z273 u22 22),Z3832,Z7112,(R Z273 u22 22)⟩,⟨Z1254,(R (R Z4809 u72 72) u87 87),Z1254,Z1254⟩,⟨(R u40 Z2046 40),Z5648,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u63 Z2824 63),Z6450,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4092,Z7249,(R u15 Z531 15)⟩,⟨Z1410,(R Z4896 u72 72),Z1410,Z1410⟩,⟨(R u36 Z2253 36),(R Z5808 u120 120),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u63 Z3127 63),Z6695,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z696,(R (R Z4410 u90 90) u120 120),Z7600,Z696⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5040 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2382,Z5935,Z2382,Z2382⟩,⟨(R u63 Z3267 63),(R Z6827 u68 68),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3620,Z7006,(R u65 Z69 65)⟩,⟨(R u84 Z952 84),Z4688,Z7846,(R u84 Z952 84)⟩,⟨(R u40 Z1938 40),(R Z5520 u90 90),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R u113 Z2624 113),Z6162,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3881,Z7132,(R u79 Z341 79)⟩,⟨(R u58 Z1292 58),(R (R Z4827 u72 72) u96 96),(R u58 Z1292 58),(R u58 Z1292 58)⟩,⟨Z2125,Z5704,Z2125,Z2125⟩,⟨(R u113 Z2955 113),Z6535,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z585,(R Z4146 u96 96),Z7284,Z585⟩,⟨Z1471,(R Z4918 u120 120),Z1471,Z1471⟩,⟨(R Z2291 u106 106),Z5826,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u58 Z3182 58),(R Z6731 u68 68),(R u58 Z3182 58),(R u58 Z3182 58)⟩⟩,⟨⟨Z719,Z4466,Z7649,Z719⟩,⟨(R u36 Z1774 36),(R Z5103 u90 90),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5986 u68 68),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3324,(R Z6850 u68 68),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3706,Z7038,(R u36 Z150 36)⟩,⟨(R u86 Z1057 86),(R Z4724 u120 120),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z1970,(R Z5554 u90 90),Z1970,Z1970⟩,⟨(R u49 Z2706 49),Z6222,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z3996 u72 72) u90 90),Z7177,(R u65 Z441 65)⟩,⟨(R u58 Z1308 58),(R (R Z4855 u72 72) u96 96),(R u58 Z1308 58),(R u58 Z1308 58)⟩,⟨(R u58 Z2148 58),(R (R Z5734 u96 96) u106 106),(R u58 Z2148 58),(R u58 Z2148 58)⟩,⟨(R u63 Z3024 63),Z6590,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z614,(R (R Z4314 u87 87) u90 90),Z7412,Z614⟩,⟨Z1507,Z4982,Z1507,Z1507⟩,⟨Z2342,(R Z5843 u106 106),Z2342,Z2342⟩,⟨(R Z3225 u122 122),(R Z6751 u68 68),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4518 u96 96),Z7694,(R u79 Z744 79)⟩,⟨(R u40 (R u36 Z1824 36) 40),(R (R Z5145 u96 96) u120 120),(R u40 (R u36 Z1824 36) 40),(R u40 (R u36 Z1824 36) 40)⟩,⟨(R Z2504 u104 104),(R Z6019 u68 68),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3418,(R Z6878 u68 68),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3498,Z6913,(R u1 Z18 1)⟩,⟨(R u15 Z768 15),(R Z4610 u120 120),Z7745,(R u15 Z768 15)⟩,⟨Z1896,Z5183,Z1896,Z1896⟩,⟨(R u113 Z2538 113),Z6082,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3769,Z7079,(R u65 Z238 65)⟩,⟨(R u86 Z1121 86),(R Z4760 u72 72),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u40 Z2034 40),(R Z5599 u96 96),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R Z2779 u22 22),Z6338,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨Z496,(R (R Z4040 u72 72) u120 120),Z7234,Z496⟩,⟨Z1390,(R (R Z4884 u72 72) u106 106),Z1390,Z1390⟩,⟨Z2241,(R Z5796 u106 106),Z2241,Z2241⟩,⟨Z3105,Z6667,Z3105,Z3105⟩⟩,⟨⟨Z669,(R (R Z4379 u90 90) u96 96),Z7569,Z669⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5026 u120 120),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2363,Z5865,Z2363,Z2363⟩,⟨(R u127 Z3254 127),(R Z6808 u68 68),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3589,Z6980,(R u1 Z36 1)⟩,⟨(R (R Z886 u20 20) u22 22),(R (R Z4662 u106 106) u120 120),Z7794,(R (R Z886 u20 20) u22 22)⟩,⟨(R u40 Z1926 40),(R (R Z5478 u87 87) u120 120),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u113 Z2573 113),Z6131,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u86 Z290 86),Z3849,Z7116,(R u86 Z290 86)⟩,⟨Z1261,(R (R Z4813 u72 72) u90 90),Z1261,Z1261⟩,⟨(R u40 Z2050 40),(R Z5659 u96 96),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R (R Z2855 u87 87) u120 120),Z6474,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩⟩,⟨⟨(R u79 Z545 79),Z4106,Z7254,(R u79 Z545 79)⟩,⟨Z1430,(R Z4900 u72 72),Z1430,Z1430⟩,⟨(R u36 Z2257 36),Z5813,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨(R u63 Z3140 63),(R Z6713 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z704,(R Z4419 u90 90),Z7624,Z704⟩,⟨(R u36 Z1726 36),(R Z5044 u120 120),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2389,Z5947,Z2389,Z2389⟩,⟨(R u63 Z3271 63),(R Z6833 u68 68),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3639,Z7014,(R u1 Z91 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z4698 u120 120),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z1942,(R Z5528 u90 90),Z1942,Z1942⟩,⟨(R u113 Z2635 113),Z6182,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u40 Z368 40),Z3886,Z7142,(R u40 Z368 40)⟩,⟨Z1296,(R (R Z4835 u72 72) u120 120),Z1296,Z1296⟩,⟨(R Z2133 u106 106),(R Z5719 u96 96),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u58 Z2972 58),Z6547,(R u58 Z2972 58),(R u58 Z2972 58)⟩⟩,⟨⟨Z589,Z4160,Z7290,Z589⟩,⟨Z1490,(R Z4966 u90 90),Z1490,Z1490⟩,⟨Z2295,Z5830,Z2295,Z2295⟩,⟨(R u58 Z3195 58),(R Z6736 u68 68),(R u58 Z3195 58),(R u58 Z3195 58)⟩⟩,⟨⟨Z723,Z4484,Z7662,Z723⟩,⟨Z1808,(R Z5111 u90 90),Z1808,Z1808⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5995 u68 68),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3352,(R Z6854 u68 68),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z194,Z3733,Z7043,Z194⟩,⟨(R u88 (R u86 Z1104 86) 88),(R Z4733 u72 72),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R Z1974 u104 104),(R Z5562 u90 90),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u49 Z2719 49),Z6234,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4004 u72 72),Z7191,(R u65 Z450 65)⟩,⟨Z1345,(R Z4868 u72 72),Z1345,Z1345⟩,⟨(R u58 Z2153 58),(R Z5738 u96 96),(R u58 Z2153 58),(R u58 Z2153 58)⟩,⟨(R u63 Z3036 63),Z6606,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z618,(R (R Z4326 u87 87) u96 96),Z7424,Z618⟩,⟨Z1516,Z4989,Z1516,Z1516⟩,⟨Z2347,(R (R Z5847 u106 106) u120 120),Z2347,Z2347⟩,⟨(R Z3229 u122 122),(R Z6755 u68 68),(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4530 u96 96),Z7708,(R u79 Z748 79)⟩,⟨(R u36 Z1828 36),Z5159,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u49 Z2515 49),Z6030,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3434,Z6885,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3524,Z6934,(R u65 Z22 65)⟩,⟨(R (R Z810 u72 72) u96 96),(R Z4624 u106 106),Z7756,(R (R Z810 u72 72) u96 96)⟩,⟨Z1901,Z5188,Z1901,Z1901⟩,⟨(R u58 (R u49 Z2543 49) 58),Z6091,(R u58 (R u49 Z2543 49) 58),(R u58 (R u49 Z2543 49) 58)⟩⟩,⟨⟨Z249,Z3794,Z7098,Z249⟩,⟨Z1142,(R Z4764 u72 72),Z1142,Z1142⟩,⟨(R u40 Z2038 40),(R Z5606 u96 96),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z2796,Z6410,Z2796,Z2796⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z4052,Z7239,(R (R Z509 u90 90) u106 106)⟩,⟨Z1395,(R (R Z4888 u72 72) u106 106),Z1395,Z1395⟩,⟨Z2245,(R Z5800 u106 106),Z2245,Z2245⟩,⟨Z3117,Z6679,Z3117,Z3117⟩⟩,⟨⟨Z688,(R Z4392 u90 90),Z7576,Z688⟩,⟨(R Z1630 u24 24),Z5030,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2367,(R Z5870 u120 120),Z2367,Z2367⟩,⟨(R u127 Z3258 127),(R Z6818 u68 68),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3596,Z6990,(R u1 Z40 1)⟩,⟨(R u86 (R u84 Z902 84) 86),(R Z4668 u106 106),Z7815,(R u86 (R u84 Z902 84) 86)⟩,⟨Z1930,(R (R Z5507 u87 87) u120 120),Z1930,Z1930⟩,⟨(R u49 Z2597 49),Z6146,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z300,Z3863,Z7122,Z300⟩,⟨(R Z1282 u90 90),(R (R Z4818 u72 72) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2096,Z5679,Z2096,Z2096⟩,⟨Z2912,Z6484,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z556 79),Z4114,Z7262,(R u79 Z556 79)⟩,⟨Z1452,(R Z4907 u90 90),Z1452,Z1452⟩,⟨Z2261,(R Z5817 u106 106),Z2261,Z2261⟩,⟨(R u127 Z3154 127),(R Z6721 u68 68),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z709,(R Z4428 u96 96),Z7638,Z709⟩,⟨Z1757,Z5050,Z1757,Z1757⟩,⟨(R Z2396 u106 106),(R Z5959 u68 68),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u127 Z3291 127),(R Z6837 u68 68),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3665,Z7025,(R u1 Z104 1)⟩,⟨(R u88 (R u84 Z1014 84) 88),Z4708,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z1956,(R (R (R Z5535 u90 90) u96 96) u106 106),Z1956,Z1956⟩,⟨(R u36 Z2664 36),Z6194,(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R u1 Z415 1),(R Z3963 u120 120),Z7160,(R u1 Z415 1)⟩,⟨Z1300,(R (R Z4842 u72 72) u106 106),Z1300,Z1300⟩,⟨(R u58 Z2139 58),(R Z5724 u96 96),(R u58 Z2139 58),(R u58 Z2139 58)⟩,⟨(R u58 Z2981 58),Z6559,(R u58 Z2981 58),(R u58 Z2981 58)⟩⟩,⟨⟨Z595,Z4172,Z7332,Z595⟩,⟨Z1496,(R Z4971 u90 90),Z1496,Z1496⟩,⟨Z2319,Z5834,Z2319,Z2319⟩,⟨Z3211,(R Z6740 u68 68),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z730 15),Z4496,Z7680,(R u15 Z730 15)⟩,⟨(R Z1814 u100 100),Z5129,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2477,(R Z6006 u68 68),Z2477,Z2477⟩,⟨Z3373,(R Z6861 u68 68),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3741,Z7049,(R u1 Z201 1)⟩,⟨(R u86 Z1108 86),(R Z4742 u72 72),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2015,(R (R (R Z5569 u90 90) u106 106) u120 120),Z2015,Z2015⟩,⟨(R u113 Z2733 113),Z6251,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z466,(R Z4016 u72 72),Z7217,Z466⟩,⟨Z1356,(R Z4872 u72 72),Z1356,Z1356⟩,⟨Z2191,(R Z5748 u96 96),Z2191,Z2191⟩,⟨(R u127 Z3050 127),Z6615,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4350 u87 87),Z7431,(R u15 Z631 15)⟩,⟨(R Z1525 u22 22),(R Z5003 u96 96),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2351,(R (R Z5851 u106 106) u120 120),Z2351,Z2351⟩,⟨(R u63 Z3237 63),(R Z6760 u68 68),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4544 u96 96) u120 120),Z7721,(R u79 Z752 79)⟩,⟨(R u36 Z1832 36),Z5164,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u113 Z2526 113),Z6042,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3456,Z6893,Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3467,Z6899,(R u1 Z5 1)⟩,⟨(R u15 Z761 15),Z4592,Z7730,(R u15 Z761 15)⟩,⟨(R u40 (R u36 Z1837 36) 40),(R Z5173 u106 106),(R u40 (R u36 Z1837 36) 40),(R u40 (R u36 Z1837 36) 40)⟩,⟨(R u113 Z2531 113),Z6063,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3758,Z7062,(R u65 Z221 65)⟩,⟨(R u88 (R u86 Z1114 86) 88),(R (R Z4748 u72 72) u120 120),(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨(R Z2025 u104 104),(R (R Z5578 u90 90) u120 120),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2745 113),Z6284,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z480,(R Z4026 u72 72),Z7224,Z480⟩,⟨Z1366,(R Z4877 u72 72),Z1366,Z1366⟩,⟨Z2219,(R Z5789 u106 106),Z2219,Z2219⟩,⟨(R u127 Z3062 127),Z6654,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4362 u87 87),Z7450,(R u79 Z647 79)⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z5009 u96 96) u120 120),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2356,Z5856,Z2356,Z2356⟩,⟨(R u63 Z3247 63),(R Z6782 u68 68),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3553,Z6969,(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4644,Z7763,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1918,(R (R Z5419 u87 87) u90 90),Z1918,Z1918⟩,⟨(R u49 Z2548 49),Z6106,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R Z270 u22 22),Z3817,Z7108,(R Z270 u22 22)⟩,⟨Z1236,(R (R (R Z4802 u72 72) u87 87) u96 96),Z1236,Z1236⟩,⟨(R u40 (R u36 Z2043 36) 40),(R (R Z5635 u106 106) u120 120),(R u40 (R u36 Z2043 36) 40),(R u40 (R u36 Z2043 36) 40)⟩,⟨Z2806,Z6438,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z518 15),(R Z4080 u96 96),Z7245,(R u15 Z518 15)⟩,⟨Z1404,(R Z4893 u72 72),Z1404,Z1404⟩,⟨(R u36 Z2250 36),Z5805,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3122,Z6691,Z3122,Z3122⟩⟩,⟨⟨Z693,(R Z4404 u90 90),Z7586,Z693⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5037 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2376,Z5891,Z2376,Z2376⟩,⟨Z3264,(R Z6824 u68 68),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3616,Z6997,(R u1 Z45 1)⟩,⟨Z937,(R Z4682 u120 120),Z7838,Z937⟩,⟨(R u40 Z1935 40),(R Z5517 u90 90),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u113 Z2621 113),Z6158,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3875,Z7128,(R u15 Z317 15)⟩,⟨Z1289,(R (R (R Z4823 u72 72) u90 90) u120 120),Z1289,Z1289⟩,⟨Z2109,Z5700,Z2109,Z2109⟩,⟨(R u49 Z2932 49),Z6514,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z580,(R Z4136 u90 90),Z7280,Z580⟩,⟨Z1467,(R Z4914 u106 106),Z1467,Z1467⟩,⟨Z2287,(R Z5822 u106 106),Z2287,Z2287⟩,⟨(R u127 Z3166 127),(R Z6727 u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z716,(R Z4458 u120 120),Z7646,Z716⟩,⟨(R Z1763 u106 106),(R Z5055 u120 120),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5970 u68 68),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3318,(R Z6844 u68 68),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3701,Z7032,(R u65 Z130 65)⟩,⟨(R Z1044 u22 22),Z4718,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1967,(R (R Z5541 u90 90) u96 96),Z1967,Z1967⟩,⟨Z2700,Z6214,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z434 65),(R Z3980 u72 72),Z7167,(R u65 Z434 65)⟩,⟨Z1305,(R (R Z4850 u72 72) u96 96),Z1305,Z1305⟩,⟨Z2145,(R Z5731 u96 96),Z2145,Z2145⟩,⟨(R u58 Z2989 58),Z6579,(R u58 Z2989 58),(R u58 Z2989 58)⟩⟩,⟨⟨Z610,Z4182,Z7354,Z610⟩,⟨Z1503,(R (R Z4976 u90 90) u120 120),Z1503,Z1503⟩,⟨Z2329,(R (R Z5840 u106 106) u120 120),Z2329,Z2329⟩,⟨Z3219,(R Z6746 u68 68),Z3219,Z3219⟩⟩,⟨⟨(R u15 Z741 15),Z4510,Z7691,(R u15 Z741 15)⟩,⟨(R u36 Z1821 36),(R Z5139 u96 96),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R Z2501 u104 104),(R Z6014 u68 68),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3397,(R Z6874 u68 68),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3493,Z6907,(R u1 Z12 1)⟩,⟨(R u15 Z765 15),Z4604,Z7738,(R u15 Z765 15)⟩,⟨Z1892,(R Z5177 u106 106),Z1892,Z1892⟩,⟨(R u113 Z2535 113),Z6071,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3763,Z7072,(R u65 Z232 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z4756 u72 72),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u40 (R u36 Z2031 36) 40),(R (R Z5584 u90 90) u120 120),(R u40 (R u36 Z2031 36) 40),(R u40 (R u36 Z2031 36) 40)⟩,⟨(R Z2776 u22 22),Z6311,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨Z484,(R Z4034 u72 72),Z7229,Z484⟩,⟨Z1381,(R Z4881 u72 72),Z1381,Z1381⟩,⟨Z2237,(R Z5793 u120 120),Z2237,Z2237⟩,⟨(R u58 Z3086 58),Z6663,(R u58 Z3086 58),(R u58 Z3086 58)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4374 u90 90),Z7483,(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5023,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2360,(R Z5860 u120 120),Z2360,Z2360⟩,⟨(R u127 Z3251 127),(R Z6790 u68 68),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3575,Z6977,(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4656 u106 106),Z7784,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1923,(R (R Z5430 u87 87) u90 90),Z1923,Z1923⟩,⟨(R u113 Z2568 113),Z6122,(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R u86 Z281 86),Z3842,Z7113,(R u86 Z281 86)⟩,⟨Z1257,(R (R (R Z4810 u72 72) u87 87) u120 120),Z1257,Z1257⟩,⟨(R u40 (R u36 Z2047 36) 40),(R Z5650 u120 120),(R u40 (R u36 Z2047 36) 40),(R u40 (R u36 Z2047 36) 40)⟩,⟨(R u63 Z2826 63),Z6451,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4096 u106 106),Z7251,(R u79 Z539 79)⟩,⟨Z1413,(R Z4897 u72 72),Z1413,Z1413⟩,⟨Z2254,Z5810,Z2254,Z2254⟩,⟨(R u63 Z3128 63),Z6702,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z697,(R (R Z4411 u90 90) u120 120),Z7602,Z697⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5041 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2383,Z5939,Z2383,Z2383⟩,⟨(R u63 Z3268 63),(R Z6829 u68 68),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3632,Z7011,(R u65 Z70 65)⟩,⟨(R Z969 u87 87),Z4690,Z7849,(R Z969 u87 87)⟩,⟨(R u40 Z1939 40),(R (R Z5521 u90 90) u96 96),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u113 Z2632 113),Z6163,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3882,Z7133,(R u79 Z344 79)⟩,⟨Z1293,(R (R Z4831 u72 72) u106 106),Z1293,Z1293⟩,⟨Z2128,(R Z5706 u120 120),Z2128,Z2128⟩,⟨(R u113 Z2956 113),Z6538,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z586,Z4154,Z7285,Z586⟩,⟨Z1478,Z4920,Z1478,Z1478⟩,⟨(R (R Z2292 u100 100) u106 106),Z5827,(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,⟨(R u58 Z3188 58),(R Z6732 u68 68),(R u58 Z3188 58),(R u58 Z3188 58)⟩⟩,⟨⟨Z720,(R Z4470 u96 96),Z7650,Z720⟩,⟨Z1783,(R (R Z5104 u90 90) u96 96),Z1783,Z1783⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5990 u68 68),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3325,(R Z6851 u68 68),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3718,Z7040,(R u36 Z156 36)⟩,⟨(R u86 Z1058 86),(R Z4726 u120 120),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z1971 u104 104),(R Z5555 u90 90),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u49 Z2707 49),Z6223,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z446 65),(R Z3998 u72 72),Z7179,(R u65 Z446 65)⟩,⟨Z1309,(R (R (R Z4856 u72 72) u96 96) u120 120),Z1309,Z1309⟩,⟨(R u58 Z2150 58),(R (R (R Z5735 u96 96) u106 106) u120 120),(R u58 Z2150 58),(R u58 Z2150 58)⟩,⟨(R u63 Z3025 63),Z6591,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z615 u68 68),(R (R Z4316 u87 87) u90 90),Z7418,(R Z615 u68 68)⟩,⟨Z1510,(R Z4984 u106 106),Z1510,Z1510⟩,⟨Z2343,(R (R Z5844 u106 106) u120 120),Z2343,Z2343⟩,⟨(R Z3226 u122 122),(R Z6752 u68 68),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4520 u96 96),Z7695,(R u79 Z745 79)⟩,⟨(R u40 (R u36 Z1825 36) 40),(R Z5146 u96 96),(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,⟨(R Z2505 u104 104),(R Z6020 u68 68),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3420,(R Z6879 u68 68),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3500,Z6914,(R u65 Z19 65)⟩,⟨(R u79 Z785 79),(R Z4612 u120 120),Z7746,(R u79 Z785 79)⟩,⟨Z1897,(R Z5184 u120 120),Z1897,Z1897⟩,⟨(R u113 Z2540 113),Z6086,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3771,Z7095,(R u65 Z239 65)⟩,⟨(R u86 Z1122 86),(R (R Z4761 u72 72) u106 106),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u40 (R u36 Z2035 36) 40),(R (R Z5601 u96 96) u106 106),(R u40 (R u36 Z2035 36) 40),(R u40 (R u36 Z2035 36) 40)⟩,⟨Z2787,Z6340,Z2787,Z2787⟩⟩,⟨⟨(R Z506 u90 90),(R Z4042 u72 72),Z7235,(R Z506 u90 90)⟩,⟨Z1392,(R (R Z4885 u72 72) u106 106),Z1392,Z1392⟩,⟨Z2242,(R Z5797 u106 106),Z2242,Z2242⟩,⟨Z3107,Z6674,Z3107,Z3107⟩⟩,⟨⟨Z671,(R (R Z4380 u90 90) u96 96),Z7573,Z671⟩,⟨(R Z1627 u24 24),Z5027,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2364,(R Z5866 u120 120),Z2364,Z2364⟩,⟨(R u127 Z3255 127),(R Z6809 u68 68),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3591,Z6982,(R u1 Z37 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z4663 u106 106) u120 120),Z7804,(R (R Z887 u20 20) u22 22)⟩,⟨(R u40 Z1927 40),(R (R (R Z5491 u87 87) u106 106) u120 120),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u113 Z2577 113),Z6135,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨Z291,Z3854,Z7118,Z291⟩,⟨Z1273,(R (R Z4814 u72 72) u90 90),Z1273,Z1273⟩,⟨Z2083,(R (R Z5660 u96 96) u120 120),Z2083,Z2083⟩,⟨Z2870,Z6476,Z2870,Z2870⟩⟩,⟨⟨(R u79 Z550 79),Z4108,Z7255,(R u79 Z550 79)⟩,⟨(R u84 Z1440 84),(R (R Z4901 u72 72) u120 120),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2258,(R Z5814 u120 120),Z2258,Z2258⟩,⟨(R u127 Z3151 127),(R Z6714 u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z706,(R Z4420 u90 90),Z7625,Z706⟩,⟨(R u36 Z1727 36),Z5045,(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨Z2390,(R Z5954 u68 68),Z2390,Z2390⟩,⟨(R u63 Z3272 63),(R Z6834 u68 68),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3641,Z7022,(R u1 Z92 1)⟩,⟨(R u88 (R u84 Z1007 84) 88),(R Z4700 u120 120),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨Z1943,(R (R Z5529 u90 90) u120 120),Z1943,Z1943⟩,⟨(R u113 Z2636 113),Z6186,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z374 u24 24),(R Z3895 u72 72),Z7149,(R Z374 u24 24)⟩,⟨(R u58 Z1297 58),(R Z4836 u72 72),(R u58 Z1297 58),(R u58 Z1297 58)⟩,⟨(R Z2134 u106 106),(R Z5721 u96 96),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u58 Z2977 58),Z6551,(R u58 Z2977 58),(R u58 Z2977 58)⟩⟩,⟨⟨Z590,(R Z4164 u106 106),Z7296,Z590⟩,⟨Z1491,(R Z4967 u90 90),Z1491,Z1491⟩,⟨Z2300,Z5831,Z2300,Z2300⟩,⟨(R u58 Z3196 58),(R Z6737 u68 68),(R u58 Z3196 58),(R u58 Z3196 58)⟩⟩,⟨⟨(R u15 Z726 15),Z4490,Z7673,(R u15 Z726 15)⟩,⟨Z1809,(R (R Z5112 u90 90) u120 120),Z1809,Z1809⟩,⟨Z2454,(R Z5996 u68 68),Z2454,Z2454⟩,⟨Z3353,(R Z6857 u68 68),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3735,Z7044,(R u1 Z195 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z4737 u72 72) u90 90),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R Z1976 u104 104),(R (R Z5563 u90 90) u120 120),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u113 Z2727 113),Z6242,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4006 u72 72) u96 96),Z7194,(R u65 Z452 65)⟩,⟨Z1349,(R (R Z4869 u72 72) u106 106),Z1349,Z1349⟩,⟨(R u58 Z2155 58),(R Z5739 u96 96),(R u58 Z2155 58),(R u58 Z2155 58)⟩,⟨(R u63 Z3037 63),Z6607,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4334 u87 87),Z7426,(R u15 Z621 15)⟩,⟨Z1519,(R Z4991 u96 96),Z1519,Z1519⟩,⟨Z2348,(R Z5848 u106 106),Z2348,Z2348⟩,⟨(R u63 Z3232 63),(R Z6756 u68 68),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4538 u96 96),Z7709,(R u79 Z749 79)⟩,⟨(R u40 (R u36 Z1829 36) 40),Z5160,(R u40 (R u36 Z1829 36) 40),(R u40 (R u36 Z1829 36) 40)⟩,⟨(R u49 Z2518 49),Z6031,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3437,Z6889,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3525,Z6959,(R u65 Z23 65)⟩,⟨Z811,Z4634,Z7757,Z811⟩,⟨Z1905,Z5189,Z1905,Z1905⟩,⟨(R u49 Z2544 49),Z6092,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨Z258,Z3810,Z7102,Z258⟩,⟨(R Z1150 u24 24),(R (R Z4765 u72 72) u120 120),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u40 Z2039 40),Z5619,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u86 Z2797 86),Z6411,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4062 u87 87),Z7240,(R (R Z510 u90 90) u106 106)⟩,⟨Z1397,(R Z4889 u72 72),Z1397,Z1397⟩,⟨Z2246,(R Z5801 u106 106),Z2246,Z2246⟩,⟨(R Z3118 u122 122),Z6680,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z689,(R (R Z4396 u90 90) u106 106),Z7578,Z689⟩,⟨(R Z1631 u24 24),Z5031,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2368,Z5871,Z2368,Z2368⟩,⟨(R u127 Z3259 127),(R Z6819 u68 68),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3602,Z6992,(R u1 Z41 1)⟩,⟨Z917,(R Z4672 u106 106),Z7833,Z917⟩,⟨Z1931,(R Z5509 u90 90),Z1931,Z1931⟩,⟨(R u49 Z2598 49),Z6147,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3864,Z7123,(R u15 Z308 15)⟩,⟨(R Z1283 u90 90),(R (R (R Z4819 u72 72) u90 90) u106 106),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2104,(R Z5689 u106 106),Z2104,Z2104⟩,⟨(R u58 (R u49 Z2920 49) 58),Z6486,(R u58 (R u49 Z2920 49) 58),(R u58 (R u49 Z2920 49) 58)⟩⟩,⟨⟨(R u79 Z557 79),Z4116,Z7268,(R u79 Z557 79)⟩,⟨Z1454,Z4909,Z1454,Z1454⟩,⟨(R u36 Z2262 36),(R Z5818 u106 106),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨(R u127 Z3162 127),(R Z6722 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z710,(R Z4444 u106 106),Z7639,Z710⟩,⟨(R (R Z1759 u100 100) u106 106),(R Z5051 u120 120),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R Z2397 u106 106),(R Z5962 u68 68),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3293 127),(R Z6839 u68 68),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3666,Z7027,(R u65 Z126 65)⟩,⟨(R u84 (R Z1020 u68 68) 84),(R Z4710 u120 120),(R u84 (R Z1020 u68 68) 84),(R u84 (R Z1020 u68 68) 84)⟩,⟨Z1957,(R (R Z5537 u90 90) u96 96),Z1957,Z1957⟩,⟨(R Z2669 u20 20),Z6195,(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R u1 Z420 1),(R Z3974 u72 72),Z7161,(R u1 Z420 1)⟩,⟨(R u58 Z1301 58),(R Z4844 u72 72),(R u58 Z1301 58),(R u58 Z1301 58)⟩,⟨Z2140,(R (R Z5725 u96 96) u106 106),Z2140,Z2140⟩,⟨(R u58 Z2983 58),Z6560,(R u58 Z2983 58),(R u58 Z2983 58)⟩⟩,⟨⟨Z601,Z4174,Z7343,Z601⟩,⟨Z1497,(R (R Z4972 u90 90) u106 106),Z1497,Z1497⟩,⟨Z2321,(R Z5835 u120 120),Z2321,Z2321⟩,⟨Z3212,(R Z6742 u68 68),Z3212,Z3212⟩⟩,⟨⟨(R u15 Z731 15),Z4498,Z7682,(R u15 Z731 15)⟩,⟨(R Z1815 u100 100),Z5134,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2492,(R Z6007 u68 68),Z2492,Z2492⟩,⟨Z3375,(R Z6869 u68 68),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3745,Z7050,(R u1 Z206 1)⟩,⟨(R u86 Z1110 86),(R (R Z4744 u72 72) u106 106),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2016,(R (R Z5571 u90 90) u106 106),Z2016,Z2016⟩,⟨(R u113 Z2738 113),Z6254,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z471,(R Z4018 u72 72),Z7218,Z471⟩,⟨Z1357,(R (R Z4873 u72 72) u120 120),Z1357,Z1357⟩,⟨Z2212,(R Z5749 u96 96),Z2212,Z2212⟩,⟨(R u127 Z3051 127),Z6618,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4354 u87 87),Z7436,(R u15 Z632 15)⟩,⟨(R u86 Z1534 86),(R Z5004 u96 96),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2352,(R Z5852 u106 106),Z2352,Z2352⟩,⟨(R u63 Z3238 63),(R Z6761 u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4546 u96 96),Z7723,(R u79 Z754 79)⟩,⟨(R u36 Z1833 36),Z5166,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u113 Z2527 113),Z6050,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3458,Z6895,Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3488,Z6904,(R u1 Z8 1)⟩,⟨(R u15 Z762 15),(R Z4596 u106 106),Z7735,(R u15 Z762 15)⟩,⟨(R u36 Z1838 36),(R Z5174 u106 106),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u113 Z2532 113),Z6066,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3759,Z7069,(R u65 Z225 65)⟩,⟨(R u88 (R u86 Z1115 86) 88),(R Z4749 u72 72),(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,⟨(R Z2027 u104 104),(R Z5580 u90 90),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2753,Z6286,Z2753,Z2753⟩⟩,⟨⟨Z481,(R Z4028 u72 72),Z7225,Z481⟩,⟨Z1369,(R Z4878 u72 72),Z1369,Z1369⟩,⟨Z2223,Z5790,Z2223,Z2223⟩,⟨(R u127 Z3063 127),Z6655,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4366 u87 87),Z7458,(R u79 Z648 79)⟩,⟨Z1553,(R Z5010 u96 96),Z1553,Z1553⟩,⟨Z2357,(R Z5857 u120 120),Z2357,Z2357⟩,⟨(R u127 Z3248 127),(R Z6783 u68 68),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3555,Z6971,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4648,Z7764,(R u113 (R u65 Z847 65) 113)⟩,⟨Z1919,(R (R (R Z5420 u87 87) u90 90) u96 96),Z1919,Z1919⟩,⟨(R u58 (R u49 Z2549 49) 58),Z6110,(R u58 (R u49 Z2549 49) 58),(R u58 (R u49 Z2549 49) 58)⟩⟩,⟨⟨(R Z271 u22 22),Z3823,Z7109,(R Z271 u22 22)⟩,⟨Z1247,(R (R (R Z4806 u72 72) u87 87) u106 106),Z1247,Z1247⟩,⟨(R u40 Z2044 40),(R Z5636 u106 106),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u63 Z2814 63),Z6440,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4086,Z7246,(R u15 Z519 15)⟩,⟨Z1406,(R Z4894 u72 72),Z1406,Z1406⟩,⟨(R u36 Z2251 36),Z5806,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨(R Z3123 u122 122),Z6692,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z694,(R Z4406 u90 90),Z7588,Z694⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5038 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2377,Z5915,Z2377,Z2377⟩,⟨(R u63 Z3265 63),(R Z6825 u68 68),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3618,Z6998,(R u65 Z66 65)⟩,⟨(R Z941 u20 20),(R Z4684 u120 120),Z7840,(R Z941 u20 20)⟩,⟨(R u40 Z1936 40),(R (R Z5518 u90 90) u120 120),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u113 Z2622 113),Z6159,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3879,Z7129,(R u15 Z318 15)⟩,⟨Z1290,(R (R Z4824 u72 72) u90 90),Z1290,Z1290⟩,⟨Z2121,Z5701,Z2121,Z2121⟩,⟨(R u113 Z2952 113),Z6523,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z581,Z4140,Z7281,Z581⟩,⟨Z1468,Z4916,Z1468,Z1468⟩,⟨(R (R Z2289 u100 100) u106 106),Z5824,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨Z3175,(R Z6728 u68 68),Z3175,Z3175⟩⟩,⟨⟨Z717,(R Z4460 u120 120),Z7647,Z717⟩,⟨(R u36 Z1770 36),(R (R Z5099 u87 87) u120 120),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5978 u68 68),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3320,(R Z6845 u68 68),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3703,Z7034,(R Z139 u68 68)⟩,⟨(R Z1046 u22 22),Z4720,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1968,(R (R Z5552 u90 90) u106 106),Z1968,Z1968⟩,⟨(R u49 Z2701 49),Z6215,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z3990 u72 72) u87 87),Z7168,(R u65 Z437 65)⟩,⟨(R u58 Z1306 58),(R (R (R Z4852 u72 72) u96 96) u106 106),(R u58 Z1306 58),(R u58 Z1306 58)⟩,⟨(R u58 Z2146 58),(R (R Z5732 u96 96) u106 106),(R u58 Z2146 58),(R u58 Z2146 58)⟩,⟨(R u58 Z2990 58),Z6583,(R u58 Z2990 58),(R u58 Z2990 58)⟩⟩,⟨⟨(R Z612 u68 68),Z4184,Z7356,(R Z612 u68 68)⟩,⟨Z1504,(R Z4977 u90 90),Z1504,Z1504⟩,⟨Z2330,(R Z5841 u106 106),Z2330,Z2330⟩,⟨Z3223,(R Z6748 u68 68),Z3223,Z3223⟩⟩,⟨⟨(R u79 Z742 79),Z4511,Z7692,(R u79 Z742 79)⟩,⟨(R u36 Z1822 36),(R (R Z5141 u96 96) u106 106),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R Z2502 u104 104),(R Z6015 u68 68),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3412,(R Z6875 u68 68),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3495,Z6909,(R u1 Z15 1)⟩,⟨(R u15 Z766 15),Z4606,Z7739,(R u15 Z766 15)⟩,⟨Z1893,Z5178,Z1893,Z1893⟩,⟨(R u113 Z2536 113),Z6078,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3765,Z7077,(R u65 Z233 65)⟩,⟨(R u86 Z1119 86),(R (R Z4757 u72 72) u96 96),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u40 Z2032 40),(R (R Z5585 u90 90) u120 120),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R Z2777 u22 22),Z6326,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨Z485,(R Z4036 u72 72),Z7230,Z485⟩,⟨Z1388,(R Z4882 u72 72),Z1388,Z1388⟩,⟨Z2238,Z5794,Z2238,Z2238⟩,⟨(R u58 Z3087 58),Z6664,(R u58 Z3087 58),(R u58 Z3087 58)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4375 u90 90),Z7567,(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5024,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2361,(R Z5861 u120 120),Z2361,Z2361⟩,⟨(R u127 Z3252 127),(R Z6806 u68 68),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3578,Z6978,(R u65 Z34 65)⟩,⟨Z864,(R Z4658 u106 106),Z7788,Z864⟩,⟨Z1924,(R Z5453 u87 87),Z1924,Z1924⟩,⟨(R u113 Z2570 113),Z6126,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨Z282,Z3847,Z7114,Z282⟩,⟨Z1259,(R (R Z4811 u72 72) u87 87),Z1259,Z1259⟩,⟨(R u40 (R u36 Z2048 36) 40),(R Z5654 u96 96),(R u40 (R u36 Z2048 36) 40),(R u40 (R u36 Z2048 36) 40)⟩,⟨(R u127 Z2846 127),Z6454,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4098,Z7252,(R u79 Z543 79)⟩,⟨(R u84 Z1428 84),(R (R Z4898 u72 72) u120 120),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2255,(R Z5811 u120 120),Z2255,Z2255⟩,⟨(R u63 Z3137 63),Z6703,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z702,(R (R Z4412 u90 90) u120 120),Z7608,Z702⟩,⟨Z1712,Z5042,Z1712,Z1712⟩,⟨Z2384,Z5942,Z2384,Z2384⟩,⟨(R u63 Z3269 63),(R Z6830 u68 68),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3635,Z7012,(R u65 Z71 65)⟩,⟨(R u88 (R u84 Z997 84) 88),Z4692,(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R u40 Z1940 40),(R Z5523 u90 90),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u113 Z2633 113),Z6170,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3884,Z7134,(R (R Z349 u72 72) u87 87)⟩,⟨Z1294,(R Z4833 u72 72),Z1294,Z1294⟩,⟨(R Z2130 u106 106),Z5707,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2958 113),Z6539,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z587,Z4156,Z7287,Z587⟩,⟨Z1479,(R (R Z4952 u87 87) u90 90),Z1479,Z1479⟩,⟨(R Z2293 u100 100),Z5828,(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨(R u58 Z3190 58),(R Z6733 u68 68),(R u58 Z3190 58),(R u58 Z3190 58)⟩⟩,⟨⟨Z721,Z4478,Z7655,Z721⟩,⟨Z1785,(R Z5106 u90 90),Z1785,Z1785⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5991 u68 68),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3326,(R Z6852 u68 68),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3719,Z7041,(R u36 Z159 36)⟩,⟨(R Z1075 u87 87),Z4730,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R Z1972 u104 104),(R (R Z5556 u90 90) u120 120),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u49 Z2713 49),Z6224,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4000 u72 72),Z7189,(R u65 Z447 65)⟩,⟨Z1341,(R (R Z4857 u72 72) u96 96),Z1341,Z1341⟩,⟨Z2151,(R (R Z5736 u96 96) u106 106),Z2151,Z2151⟩,⟨(R u63 Z3030 63),Z6592,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R Z616 u68 68),(R Z4318 u87 87),Z7420,(R Z616 u68 68)⟩,⟨Z1512,Z4987,Z1512,Z1512⟩,⟨Z2344,(R Z5845 u106 106),Z2344,Z2344⟩,⟨Z3227,(R Z6753 u68 68),Z3227,Z3227⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4526 u96 96) u106 106),Z7700,(R u79 Z746 79)⟩,⟨(R u36 Z1826 36),(R Z5147 u96 96),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u49 Z2510 49),(R Z6022 u68 68),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3432,(R Z6881 u68 68),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3517,Z6915,(R u65 Z20 65)⟩,⟨(R u79 Z788 79),Z4616,Z7754,(R u79 Z788 79)⟩,⟨Z1899,Z5186,Z1899,Z1899⟩,⟨Z2541,Z6087,Z2541,Z2541⟩⟩,⟨⟨Z244,Z3773,Z7096,Z244⟩,⟨(R u86 Z1127 86),(R Z4762 u72 72),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u40 (R u36 Z2036 36) 40),(R Z5604 u96 96),(R u40 (R u36 Z2036 36) 40),(R u40 (R u36 Z2036 36) 40)⟩,⟨(R u86 Z2788 86),Z6406,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R Z507 u106 106),(R Z4044 u72 72),Z7236,(R Z507 u106 106)⟩,⟨Z1393,(R (R (R Z4886 u72 72) u106 106) u120 120),Z1393,Z1393⟩,⟨Z2243,(R Z5798 u106 106),Z2243,Z2243⟩,⟨Z3114,Z6675,Z3114,Z3114⟩⟩,⟨⟨Z678,(R Z4386 u90 90),Z7574,Z678⟩,⟨(R Z1628 u24 24),Z5028,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2365,(R Z5867 u120 120),Z2365,Z2365⟩,⟨(R u127 Z3256 127),(R Z6813 u68 68),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3593,Z6988,(R u1 Z38 1)⟩,⟨(R Z888 u20 20),(R (R Z4664 u106 106) u120 120),Z7810,(R Z888 u20 20)⟩,⟨(R u40 Z1928 40),(R (R Z5503 u87 87) u120 120),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R Z2593 u122 122),Z6138,(R Z2593 u122 122),(R Z2593 u122 122)⟩⟩,⟨⟨(R u86 Z293 86),Z3860,Z7119,(R u86 Z293 86)⟩,⟨Z1274,(R (R (R Z4815 u72 72) u90 90) u96 96),Z1274,Z1274⟩,⟨Z2084,(R Z5661 u96 96),Z2084,Z2084⟩,⟨(R u40 Z2871 40),Z6479,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4110 u120 120),Z7260,(R u79 Z551 79)⟩,⟨(R (R Z1443 u90 90) u96 96),(R (R Z4902 u72 72) u120 120),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u36 Z2259 36),(R Z5815 u120 120),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u127 Z3152 127),(R Z6719 u68 68),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z707,Z4422,Z7630,Z707⟩,⟨Z1729,Z5047,Z1729,Z1729⟩,⟨Z2394,(R Z5955 u68 68),Z2394,Z2394⟩,⟨(R u63 Z3273 63),(R Z6835 u68 68),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3642,Z7023,(R u1 Z100 1)⟩,⟨(R u88 (R u84 Z1009 84) 88),Z4702,(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨Z1944,(R Z5531 u90 90),Z1944,Z1944⟩,⟨Z2645,Z6190,Z2645,Z2645⟩⟩,⟨⟨Z406,Z3903,Z7158,Z406⟩,⟨(R u58 Z1298 58),(R Z4837 u72 72),(R u58 Z1298 58),(R u58 Z1298 58)⟩,⟨Z2135,(R (R Z5722 u96 96) u120 120),Z2135,Z2135⟩,⟨(R u58 Z2978 58),Z6555,(R u58 Z2978 58),(R u58 Z2978 58)⟩⟩,⟨⟨Z591,Z4168,Z7320,Z591⟩,⟨Z1494,(R (R Z4968 u90 90) u96 96),Z1494,Z1494⟩,⟨Z2312,(R Z5832 u120 120),Z2312,Z2312⟩,⟨Z3197,(R Z6738 u68 68),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z727 15),Z4492,Z7674,(R u15 Z727 15)⟩,⟨(R Z1812 u100 100),(R Z5114 u90 90),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u40 Z2465 40),(R Z5998 u68 68),(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨Z3357,(R Z6858 u68 68),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3737,Z7047,(R u1 Z199 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z4738 u72 72),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z1977,(R (R Z5567 u90 90) u106 106),Z1977,Z1977⟩,⟨(R u113 Z2731 113),Z6246,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z459,(R (R Z4008 u72 72) u96 96),Z7215,Z459⟩,⟨Z1350,(R Z4870 u72 72),Z1350,Z1350⟩,⟨(R u58 Z2156 58),(R Z5746 u96 96),(R u58 Z2156 58),(R u58 Z2156 58)⟩,⟨(R u127 Z3045 127),Z6610,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4342 u87 87) u106 106),Z7429,(R u15 Z622 15)⟩,⟨(R Z1521 u22 22),(R Z4995 u106 106),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2349,(R Z5849 u106 106),Z2349,Z2349⟩,⟨(R u63 Z3233 63),(R Z6758 u68 68),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4540 u96 96),Z7710,(R u79 Z750 79)⟩,⟨(R u40 (R u36 Z1830 36) 40),Z5161,(R u40 (R u36 Z1830 36) 40),(R u40 (R u36 Z1830 36) 40)⟩,⟨(R u49 Z2524 49),Z6034,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3451,Z6890,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3536,Z6960,(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4636,Z7759,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1906,(R Z5191 u120 120),Z1906,Z1906⟩,⟨(R u49 Z2545 49),Z6094,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨Z262,Z3813,Z7104,Z262⟩,⟨(R Z1153 u24 24),(R Z4766 u72 72),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u40 Z2040 40),Z5623,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u86 Z2798 86),Z6426,(R u86 Z2798 86),(R u86 Z2798 86)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R Z4067 u90 90),Z7242,(R (R Z511 u90 90) u106 106)⟩,⟨Z1398,(R Z4890 u72 72),Z1398,Z1398⟩,⟨(R u36 Z2247 36),Z5802,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R Z3119 u122 122),Z6682,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z690,(R Z4398 u90 90),Z7583,Z690⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5032,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2369,(R Z5872 u120 120),Z2369,Z2369⟩,⟨(R u127 Z3260 127),(R Z6820 u68 68),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3613,Z6993,(R u1 Z42 1)⟩,⟨Z934,Z4676,Z7834,Z934⟩,⟨Z1932,(R (R Z5510 u90 90) u96 96),Z1932,Z1932⟩,⟨(R u49 Z2607 49),Z6150,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3866,Z7124,(R u15 Z309 15)⟩,⟨(R Z1285 u90 90),(R (R Z4820 u72 72) u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2105,(R (R Z5690 u106 106) u120 120),Z2105,Z2105⟩,⟨(R u58 (R u49 Z2921 49) 58),Z6494,(R u58 (R u49 Z2921 49) 58),(R u58 (R u49 Z2921 49) 58)⟩⟩,⟨⟨Z562,Z4118,Z7270,Z562⟩,⟨Z1455,(R Z4910 u96 96),Z1455,Z1455⟩,⟨Z2274,(R Z5819 u106 106),Z2274,Z2274⟩,⟨(R u127 Z3163 127),(R Z6723 u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z713,Z4448,Z7640,Z713⟩,⟨(R (R Z1760 u100 100) u106 106),Z5052,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R Z2399 u106 106),(R Z5963 u68 68),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u127 Z3296 127),(R Z6840 u68 68),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3668,Z7028,(R u65 Z127 65)⟩,⟨Z1023,(R Z4712 u120 120),Z1023,Z1023⟩,⟨Z1958,(R (R Z5538 u90 90) u96 96),Z1958,Z1958⟩,⟨(R u84 Z2682 84),Z6198,(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨(R u1 Z423 1),(R Z3976 u72 72),Z7163,(R u1 Z423 1)⟩,⟨Z1302,(R Z4845 u72 72),Z1302,Z1302⟩,⟨(R u58 Z2142 58),(R Z5726 u96 96),(R u58 Z2142 58),(R u58 Z2142 58)⟩,⟨(R u58 Z2984 58),Z6562,(R u58 Z2984 58),(R u58 Z2984 58)⟩⟩,⟨⟨Z603,Z4176,Z7345,Z603⟩,⟨Z1499,(R Z4973 u90 90),Z1499,Z1499⟩,⟨Z2326,(R Z5836 u120 120),Z2326,Z2326⟩,⟨Z3213,(R Z6743 u68 68),Z3213,Z3213⟩⟩,⟨⟨(R u15 Z732 15),Z4500,Z7683,(R u15 Z732 15)⟩,⟨Z1817,(R Z5135 u120 120),Z1817,Z1817⟩,⟨Z2493,(R Z6009 u68 68),Z2493,Z2493⟩,⟨Z3376,(R Z6870 u68 68),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3746,Z7051,(R u1 Z207 1)⟩,⟨(R u86 Z1111 86),(R Z4745 u72 72),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2019,(R Z5573 u90 90),Z2019,Z2019⟩,⟨(R u113 Z2739 113),Z6270,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z472,(R Z4020 u72 72),Z7219,Z472⟩,⟨Z1361,(R Z4874 u72 72),Z1361,Z1361⟩,⟨Z2214,(R (R Z5750 u96 96) u120 120),Z2214,Z2214⟩,⟨(R u127 Z3056 127),Z6619,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4356 u87 87),Z7440,(R u15 Z634 15)⟩,⟨(R u86 Z1535 86),(R (R Z5005 u96 96) u106 106),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2353,Z5853,Z2353,Z2353⟩,⟨(R u63 Z3241 63),(R Z6762 u68 68),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4548 u96 96),Z7724,(R u79 Z757 79)⟩,⟨(R u36 Z1834 36),Z5167,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2528 113),Z6054,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3460,Z6896,Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3489,Z6905,(R u1 Z9 1)⟩,⟨(R u15 Z763 15),Z4600,Z7736,(R u15 Z763 15)⟩,⟨Z1871,(R (R Z5175 u106 106) u120 120),Z1871,Z1871⟩,⟨(R u113 Z2533 113),Z6067,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3760,Z7070,(R u65 Z226 65)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R Z4750 u72 72),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R Z2028 u104 104),(R (R Z5581 u90 90) u120 120),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2767,Z6306,Z2767,Z2767⟩⟩,⟨⟨Z482,(R Z4030 u72 72),Z7227,Z482⟩,⟨Z1370,(R Z4879 u72 72),Z1370,Z1370⟩,⟨Z2224,Z5791,Z2224,Z2224⟩,⟨Z3071,Z6659,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z656 79),(R Z4370 u90 90),Z7476,(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5011 u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2358,Z5858,Z2358,Z2358⟩,⟨(R u127 Z3249 127),(R Z6784 u68 68),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3561,Z6972,(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4652 u106 106),Z7766,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1920,(R (R (R Z5424 u87 87) u90 90) u106 106),Z1920,Z1920⟩,⟨(R u58 (R u49 Z2550 49) 58),Z6118,(R u58 (R u49 Z2550 49) 58),(R u58 (R u49 Z2550 49) 58)⟩⟩,⟨⟨(R Z272 u22 22),Z3830,Z7110,(R Z272 u22 22)⟩,⟨Z1248,(R (R Z4808 u72 72) u87 87),Z1248,Z1248⟩,⟨(R u40 Z2045 40),(R Z5647 u120 120),(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R u63 Z2815 63),Z6442,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4088,Z7248,(R u15 Z524 15)⟩,⟨Z1407,(R (R Z4895 u72 72) u120 120),Z1407,Z1407⟩,⟨Z2252,Z5807,Z2252,Z2252⟩,⟨Z3124,Z6694,Z3124,Z3124⟩⟩,⟨⟨Z695,(R Z4408 u90 90),Z7594,Z695⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5039 u106 106) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2378,Z5931,Z2378,Z2378⟩,⟨(R u63 Z3266 63),(R Z6826 u68 68),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3619,Z6999,(R u65 Z68 65)⟩,⟨(R u84 Z951 84),Z4686,Z7843,(R u84 Z951 84)⟩,⟨(R u40 Z1937 40),(R Z5519 u90 90),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u113 Z2623 113),Z6160,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3880,Z7131,(R u15 Z320 15)⟩,⟨Z1291,(R (R Z4825 u72 72) u90 90),Z1291,Z1291⟩,⟨Z2122,(R Z5702 u120 120),Z2122,Z2122⟩,⟨(R u113 Z2953 113),Z6524,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z583,Z4142,Z7283,Z583⟩,⟨Z1470,Z4917,Z1470,Z1470⟩,⟨(R (R Z2290 u100 100) u106 106),(R Z5825 u120 120),(R (R Z2290 u100 100) u106 106),(R (R Z2290 u100 100) u106 106)⟩,⟨Z3177,(R Z6729 u68 68),Z3177,Z3177⟩⟩,⟨⟨Z718,Z4464,Z7648,Z718⟩,⟨(R u36 Z1773 36),(R Z5102 u90 90),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5982 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3321,(R Z6846 u68 68),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3704,Z7037,(R u36 Z148 36)⟩,⟨(R Z1048 u22 22),(R Z4722 u120 120),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z1969,(R Z5553 u90 90),Z1969,Z1969⟩,⟨(R u49 Z2705 49),Z6218,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z3994 u72 72) u90 90),Z7170,(R u65 Z440 65)⟩,⟨(R u58 Z1307 58),(R (R Z4854 u72 72) u96 96),(R u58 Z1307 58),(R u58 Z1307 58)⟩,⟨Z2147,(R (R Z5733 u96 96) u106 106),Z2147,Z2147⟩,⟨Z3018,Z6587,Z3018,Z3018⟩⟩,⟨⟨(R Z613 u68 68),Z4188,Z7411,(R Z613 u68 68)⟩,⟨Z1506,(R Z4980 u96 96),Z1506,Z1506⟩,⟨Z2338,(R Z5842 u106 106),Z2338,Z2338⟩,⟨(R Z3224 u122 122),(R Z6749 u68 68),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u79 Z743 79),Z4512,Z7693,(R u79 Z743 79)⟩,⟨(R u40 (R u36 Z1823 36) 40),(R Z5144 u96 96),(R u40 (R u36 Z1823 36) 40),(R u40 (R u36 Z1823 36) 40)⟩,⟨Z2503,(R Z6018 u68 68),Z2503,Z2503⟩,⟨Z3417,(R Z6876 u68 68),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3496,Z6912,(R u1 Z16 1)⟩,⟨(R u15 Z767 15),Z4608,Z7744,(R u15 Z767 15)⟩,⟨Z1894,(R Z5180 u120 120),Z1894,Z1894⟩,⟨(R u113 Z2537 113),Z6079,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3767,Z7078,(R u65 Z237 65)⟩,⟨(R u86 Z1120 86),(R Z4759 u72 72),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R u40 Z2033 40),Z5594,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R Z2778 u22 22),Z6330,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨Z486,(R (R Z4038 u72 72) u120 120),Z7233,Z486⟩,⟨Z1389,(R (R Z4883 u72 72) u106 106),Z1389,Z1389⟩,⟨Z2240,Z5795,Z2240,Z2240⟩,⟨Z3096,Z6666,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4378 u90 90) u96 96),Z7568,(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5025,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2362,(R Z5863 u120 120),Z2362,Z2362⟩,⟨(R u127 Z3253 127),(R Z6807 u68 68),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨Z35,Z3579,Z6979,Z35⟩,⟨(R (R Z885 u20 20) u22 22),(R Z4660 u106 106),Z7791,(R (R Z885 u20 20) u22 22)⟩,⟨(R u40 Z1925 40),(R (R (R Z5461 u87 87) u96 96) u120 120),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u113 Z2571 113),Z6130,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R u86 Z283 86),Z3848,Z7115,(R u86 Z283 86)⟩,⟨Z1260,(R (R Z4812 u72 72) u87 87),Z1260,Z1260⟩,⟨(R u40 (R u36 Z2049 36) 40),(R (R Z5656 u96 96) u106 106),(R u40 (R u36 Z2049 36) 40),(R u40 (R u36 Z2049 36) 40)⟩,⟨(R u127 Z2849 127),Z6470,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4100,Z7253,(R u79 Z544 79)⟩,⟨(R u84 Z1429 84),(R Z4899 u72 72),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u36 Z2256 36),Z5812,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u63 Z3139 63),Z6704,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z703,(R Z4418 u90 90),Z7623,Z703⟩,⟨(R u36 Z1723 36),Z5043,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2388,Z5943,Z2388,Z2388⟩,⟨(R u63 Z3270 63),(R Z6831 u68 68),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3637,Z7013,(R Z87 u68 68)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z4696,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z1941,(R (R Z5525 u90 90) u106 106),Z1941,Z1941⟩,⟨(R u113 Z2634 113),Z6174,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u40 Z366 40),Z3885,Z7135,(R u40 Z366 40)⟩,⟨(R u58 Z1295 58),(R Z4834 u72 72),(R u58 Z1295 58),(R u58 Z1295 58)⟩,⟨(R Z2131 u106 106),(R (R Z5718 u96 96) u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z2961 u122 122),Z6546,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨Z588,Z4158,Z7288,Z588⟩,⟨Z1480,(R (R Z4963 u87 87) u120 120),Z1480,Z1480⟩,⟨(R (R Z2294 u100 100) u106 106),(R Z5829 u120 120),(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,⟨(R u58 Z3194 58),(R Z6735 u68 68),(R u58 Z3194 58),(R u58 Z3194 58)⟩⟩,⟨⟨Z722,Z4482,Z7657,Z722⟩,⟨Z1791,(R (R Z5108 u90 90) u106 106),Z1791,Z1791⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5994 u68 68),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3327,(R Z6853 u68 68),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3722,Z7042,(R Z162 u20 20)⟩,⟨(R u88 (R u86 Z1103 86) 88),Z4732,(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨(R Z1973 u104 104),(R Z5558 u90 90),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u49 Z2718 49),Z6226,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4002 u72 72),Z7190,(R u65 Z449 65)⟩,⟨Z1343,(R (R Z4858 u72 72) u96 96),Z1343,Z1343⟩,⟨(R u58 Z2152 58),(R (R Z5737 u96 96) u106 106),(R u58 Z2152 58),(R u58 Z2152 58)⟩,⟨(R u63 Z3031 63),Z6595,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R Z617 u68 68),(R Z4322 u87 87),Z7423,(R Z617 u68 68)⟩,⟨Z1513,(R Z4988 u120 120),Z1513,Z1513⟩,⟨Z2345,(R Z5846 u106 106),Z2345,Z2345⟩,⟨(R Z3228 u122 122),(R Z6754 u68 68),(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4528 u96 96) u106 106),Z7702,(R u79 Z747 79)⟩,⟨(R u36 Z1827 36),(R Z5158 u106 106),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u49 Z2514 49),(R Z6023 u68 68),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3433,Z6884,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3519,Z6921,(R u65 Z21 65)⟩,⟨(R u79 Z791 79),Z4620,Z7755,(R u79 Z791 79)⟩,⟨Z1900,(R Z5187 u120 120),Z1900,Z1900⟩,⟨(R u49 Z2542 49),Z6090,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨Z247,Z3774,Z7097,Z247⟩,⟨Z1141,(R Z4763 u72 72),Z1141,Z1141⟩,⟨(R u40 (R u36 Z2037 36) 40),(R (R Z5605 u96 96) u120 120),(R u40 (R u36 Z2037 36) 40),(R u40 (R u36 Z2037 36) 40)⟩,⟨(R u86 Z2789 86),Z6407,(R u86 Z2789 86),(R u86 Z2789 86)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R Z4046 u72 72),Z7238,(R (R Z508 u90 90) u106 106)⟩,⟨Z1394,(R (R Z4887 u72 72) u106 106),Z1394,Z1394⟩,⟨(R u36 Z2244 36),(R (R Z5799 u106 106) u120 120),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3116,Z6678,Z3116,Z3116⟩⟩,⟨⟨Z685,(R Z4388 u90 90),Z7575,Z685⟩,⟨Z1629,(R Z5029 u106 106),Z1629,Z1629⟩,⟨Z2366,(R Z5869 u120 120),Z2366,Z2366⟩,⟨(R u127 Z3257 127),(R Z6815 u68 68),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3595,Z6989,(R u1 Z39 1)⟩,⟨(R Z889 u22 22),(R Z4666 u106 106),Z7813,(R Z889 u22 22)⟩,⟨Z1929,(R (R Z5506 u87 87) u120 120),Z1929,Z1929⟩,⟨Z2594,Z6139,Z2594,Z2594⟩⟩,⟨⟨(R Z295 u72 72),Z3861,Z7120,(R Z295 u72 72)⟩,⟨Z1280,(R (R Z4817 u72 72) u90 90),Z1280,Z1280⟩,⟨Z2087,(R Z5662 u96 96),Z2087,Z2087⟩,⟨(R Z2881 u24 24),Z6483,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4112 u120 120),Z7261,(R u79 Z555 79)⟩,⟨Z1447,(R Z4903 u72 72),Z1447,Z1447⟩,⟨(R u36 Z2260 36),Z5816,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨(R u127 Z3153 127),(R Z6720 u68 68),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z708,(R Z4426 u96 96),Z7633,Z708⟩,⟨Z1737,(R Z5048 u120 120),Z1737,Z1737⟩,⟨(R Z2395 u106 106),(R Z5958 u68 68),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u63 Z3274 63),(R Z6836 u68 68),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3661,Z7024,(R u1 Z102 1)⟩,⟨(R u84 Z1011 84),Z4704,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1955,(R (R Z5533 u90 90) u96 96),Z1955,Z1955⟩,⟨Z2647,Z6191,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z414 1),Z3939,Z7159,(R u1 Z414 1)⟩,⟨Z1299,(R (R Z4838 u72 72) u96 96),Z1299,Z1299⟩,⟨Z2138,(R Z5723 u96 96),Z2138,Z2138⟩,⟨(R u58 Z2980 58),Z6558,(R u58 Z2980 58),(R u58 Z2980 58)⟩⟩,⟨⟨Z594,Z4170,Z7321,Z594⟩,⟨Z1495,(R Z4970 u90 90),Z1495,Z1495⟩,⟨Z2318,Z5833,Z2318,Z2318⟩,⟨Z3201,(R Z6739 u68 68),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z728 15),Z4494,Z7679,(R u15 Z728 15)⟩,⟨(R Z1813 u100 100),(R Z5127 u96 96),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u40 Z2468 40),(R Z5999 u68 68),(R u40 Z2468 40),(R u40 Z2468 40)⟩,⟨Z3372,(R Z6860 u68 68),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3739,Z7048,(R u1 Z200 1)⟩,⟨(R u86 Z1107 86),(R (R Z4740 u72 72) u96 96),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u40 Z1978 40),(R (R Z5568 u90 90) u106 106),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u113 Z2732 113),Z6250,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z462,(R Z4014 u72 72),Z7216,Z462⟩,⟨Z1355,(R Z4871 u72 72),Z1355,Z1355⟩,⟨Z2189,(R (R Z5747 u96 96) u120 120),Z2189,Z2189⟩,⟨(R u127 Z3049 127),Z6611,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4346 u87 87),Z7430,(R u15 Z630 15)⟩,⟨(R Z1522 u22 22),Z5001,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2350,(R (R Z5850 u106 106) u120 120),Z2350,Z2350⟩,⟨(R u63 Z3235 63),(R Z6759 u68 68),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4542 u96 96) u120 120),Z7720,(R u79 Z751 79)⟩,⟨(R u40 (R u36 Z1831 36) 40),(R Z5162 u120 120),(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,⟨(R u113 Z2525 113),Z6038,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3452,Z6891,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3540,Z6966,(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4638 u120 120),Z7760,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1911,Z5192,Z1911,Z1911⟩,⟨(R u58 (R u49 Z2546 49) 58),Z6095,(R u58 (R u49 Z2546 49) 58),(R u58 (R u49 Z2546 49) 58)⟩⟩,⟨⟨(R Z268 u22 22),Z3814,Z7105,(R Z268 u22 22)⟩,⟨(R Z1154 u24 24),(R Z4767 u72 72),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u40 (R u36 Z2041 36) 40),Z5626,(R u40 (R u36 Z2041 36) 40),(R u40 (R u36 Z2041 36) 40)⟩,⟨(R u86 Z2799 86),Z6430,(R u86 Z2799 86),(R u86 Z2799 86)⟩⟩,⟨⟨Z512,Z4072,Z7243,Z512⟩,⟨Z1400,(R (R Z4891 u72 72) u120 120),Z1400,Z1400⟩,⟨Z2248,Z5803,Z2248,Z2248⟩,⟨(R Z3120 u122 122),Z6683,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z691,(R Z4400 u90 90),Z7584,Z691⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5035,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2370,(R Z5875 u68 68),Z2370,Z2370⟩,⟨(R u127 Z3261 127),(R Z6821 u68 68),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3614,Z6995,(R u1 Z43 1)⟩,⟨Z935,Z4678,Z7835,Z935⟩,⟨Z1933,(R Z5512 u90 90),Z1933,Z1933⟩,⟨(R u49 Z2609 49),Z6151,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u15 Z314 15),Z3868,Z7125,(R u15 Z314 15)⟩,⟨(R Z1286 u90 90),(R (R Z4821 u72 72) u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2107,(R Z5692 u106 106),Z2107,Z2107⟩,⟨(R u49 Z2927 49),Z6495,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z565,(R Z4130 u87 87),Z7278,Z565⟩,⟨Z1464,Z4912,Z1464,Z1464⟩,⟨Z2275,(R (R Z5820 u106 106) u120 120),Z2275,Z2275⟩,⟨(R u127 Z3164 127),(R Z6725 u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z714,Z4452,Z7643,Z714⟩,⟨(R Z1761 u100 100),Z5053,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2400 u106 106),(R Z5966 u68 68),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R (R Z3316 u96 96) u120 120),(R Z6842 u68 68),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3670,Z7029,(R u65 Z128 65)⟩,⟨Z1037,Z4714,Z1037,Z1037⟩,⟨Z1959,(R (R (R Z5539 u90 90) u96 96) u120 120),Z1959,Z1959⟩,⟨(R u84 Z2688 84),Z6202,(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨(R u1 Z424 1),(R Z3978 u72 72),Z7164,(R u1 Z424 1)⟩,⟨(R u58 Z1303 58),(R Z4847 u72 72),(R u58 Z1303 58),(R u58 Z1303 58)⟩,⟨Z2143,(R Z5727 u96 96),Z2143,Z2143⟩,⟨(R u58 Z2986 58),Z6563,(R u58 Z2986 58),(R u58 Z2986 58)⟩⟩,⟨⟨Z604,(R Z4178 u120 120),Z7350,Z604⟩,⟨Z1500,(R Z4974 u90 90),Z1500,Z1500⟩,⟨Z2327,(R Z5838 u106 106),Z2327,Z2327⟩,⟨Z3217,(R Z6744 u68 68),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z734 15),(R Z4502 u120 120),Z7688,(R u15 Z734 15)⟩,⟨(R u40 (R u36 Z1819 36) 40),Z5136,(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,⟨Z2496,(R Z6010 u68 68),Z2496,Z2496⟩,⟨Z3378,(R Z6871 u68 68),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3747,Z7056,(R u1 Z211 1)⟩,⟨(R u86 Z1112 86),(R Z4746 u72 72),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2022,(R Z5576 u90 90),Z2022,Z2022⟩,⟨(R u113 Z2743 113),Z6278,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z475,(R (R Z4022 u72 72) u106 106),Z7222,Z475⟩,⟨Z1362,(R Z4875 u72 72),Z1362,Z1362⟩,⟨Z2217,(R (R Z5751 u96 96) u120 120),Z2217,Z2217⟩,⟨(R u127 Z3057 127),Z6620,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4358 u87 87) u120 120),Z7441,(R u79 Z645 79)⟩,⟨Z1536,(R Z5006 u96 96),Z1536,Z1536⟩,⟨Z2354,(R Z5854 u120 120),Z2354,Z2354⟩,⟨(R u63 Z3242 63),(R Z6773 u68 68),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4550 u96 96),Z7727,(R u15 Z759 15)⟩,⟨(R u40 (R u36 Z1835 36) 40),(R Z5169 u120 120),(R u40 (R u36 Z1835 36) 40),(R u40 (R u36 Z1835 36) 40)⟩,⟨(R u113 Z2529 113),Z6058,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3463,Z6897,Z3463,Z3463⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31829 ok31829)
