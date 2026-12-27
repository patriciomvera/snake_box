import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s21470 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7379517370382741323804) (lf 57349) (lf 57349)) (node (lf 104466155454618) (lf 134155384815672) (lf 104466155454618) (lf 104466155454618)) (node (lf 794719) (lf 9002984000946279481426) (lf 794719) (lf 794719)) (lf 3326229)) (node (node (lf 1224996691971784712) (lf 13825065024) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 57729259970569) (lf 108856349229064) (lf 57729259970569) (lf 57729259970569)) (lf 62129722662989) (lf 3195211)) (node (node (lf 118757994471574) (lf 8043699260418551283784) (lf 118757994471574) (lf 118757994471574)) (node (lf 8929206034056095482002) (lf 9002893894868871446548) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 16577781975) (lf 3178869)) (node (node (lf 2214797329) (lf 14965587980) (lf 2214797329) (lf 2214797329)) (node (lf 136903762043033) (lf 14093533240) (lf 136903762043033) (lf 136903762043033)) (lf 1056887) (lf 15033171984))) (node (node (node (lf 4630683653) (lf 981870486714220572) (lf 4630683653) (lf 4630683653)) (node (lf 11806492703664705601592) (lf 1098986074036666436) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 1153045214564942040) (lf 3309863)) (node (node (lf 14161436819) (lf 113263388508236) (lf 14161436819) (lf 14161436819)) (node (lf 120410282221707) (lf 851976) (lf 120410282221707) (lf 120410282221707)) (lf 1657395039200723052) (lf 3391829)) (node (node (lf 12550627467) (lf 8265123241897275113548) (lf 12550627467) (lf 12550627467)) (node (lf 64327672045637) (lf 134148203675686) (lf 64327672045637) (lf 64327672045637)) (lf 141303956283609) (lf 3539325)) (node (node (lf 58827831894059) (lf 14965735462) (lf 58827831894059) (lf 58827831894059)) (node (lf 121510733439179) (lf 14496235580) (lf 121510733439179) (lf 121510733439179)) (lf 9445859000902036996286) (lf 102264782405656))) (node (node (node (lf 2885787659) (lf 14630469678) (lf 2885787659) (lf 2885787659)) (node (lf 97926681115943859833552900) (lf 14497079384) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7315726437) (lf 3277107)) (node (node (lf 1677910035) (lf 15033172052) (lf 1677910035) (lf 1677910035)) (node (lf 59928551661581) (lf 458764) (lf 59928551661581) (lf 59928551661581)) (lf 16846315699) (lf 3318163)) (node (node (lf 121506572230805) (lf 9298167937122211463254) (lf 121506572230805) (lf 121506572230805)) (node (lf 9076798002144061571270) (lf 14093533226) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16980599019) (lf 548910)) (node (node (lf 133053390676114) (lf 107764957872170) (lf 133053390676114) (lf 133053390676114)) (node (lf 51133398294557) (lf 134153572876356) (lf 51133398294557) (lf 51133398294557)) (lf 3162371) (lf 7896107267041817853976))) (node (node (node (lf 9887797112474236461060) (lf 12214730806) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 127007083520135) (lf 1004423677276291154) (lf 127007083520135) (lf 127007083520135)) (lf 62129454243913) (lf 3506497)) (node (node (lf 13745439023113) (lf 16912449648) (lf 13745439023113) (lf 13745439023113)) (node (lf 131405532684431) (lf 14093533196) (lf 131405532684431) (lf 131405532684431)) (lf 16913465589) (lf 3228009)) (node (node (lf 1319055) (lf 107764957872136) (lf 1319055) (lf 1319055)) (node (lf 53332287332425) (lf 11946262578) (lf 53332287332425) (lf 53332287332425)) (lf 68727329366077) (lf 10200743952)) (node (node (lf 66524816023607) (lf 12819251250) (lf 66524816023607) (lf 66524816023607)) (node (lf 105181121531399715726917660) (lf 13556875338) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (lf 3326217) (lf 9298275989428408090648)))) (node (node (node (node (lf 155655) (lf 8043681221830785957916) (lf 155655) (lf 155655)) (node (lf 35738222026781) (lf 1826876) (lf 35738222026781) (lf 35738222026781)) (lf 1843423) (lf 3375389)) (node (node (lf 5570207763) (lf 15033172032) (lf 5570207763) (lf 5570207763)) (node (lf 13490503876) (lf 491528) (lf 13490503876) (lf 13490503876)) (lf 13429788191944845590604) (lf 3342667)) (node (node (lf 1946378251) (lf 981894675970031688) (lf 1946378251) (lf 1946378251)) (node (lf 48933972369429) (lf 120956211920916) (lf 48933972369429) (lf 48933972369429)) (lf 66528440295513) (lf 3375481)) (node (node (lf 6509830161) (lf 12818284556) (lf 6509830161) (lf 6509830161)) (node (lf 136903761928345) (lf 884792) (lf 136903761928345) (lf 136903761928345)) (lf 115457138689183988937637950) (lf 900819985864507408))) (node (node (node (lf 4764803079) (lf 8265105201110486532124) (lf 4764803079) (lf 4764803079)) (node (lf 565315) (lf 14966898758) (lf 565315) (lf 565315)) (lf 1153045214564909216) (lf 3244331)) (node (node (lf 46731190509587) (lf 123158993305676) (lf 46731190509587) (lf 46731190509587)) (node (lf 8634004080183119200394) (lf 120953259130888) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 7852679219) (lf 3424599)) (node (node (lf 1286173) (lf 981902372551442516) (lf 1286173) (lf 1286173)) (node (lf 102762089264516544363790356) (lf 14496235558) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 136905708437720) (lf 3441023)) (node (node (lf 11142328850567594852366) (lf 1564710) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9224371956933029675210) (lf 16375513148) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 8658067553) (lf 113259898847256))) (node (node (node (lf 5033517067) (lf 16912449582) (lf 5033517067) (lf 5033517067)) (node (lf 1630279) (lf 14967079004) (lf 1630279) (lf 1630279)) (lf 7315693637) (lf 3506487)) (node (node (lf 3691175955) (lf 119861129461846) (lf 3691175955) (lf 3691175955)) (node (lf 120960038027460) (lf 134148203675660) (lf 120960038027460) (lf 120960038027460)) (lf 68727329415253) (lf 3473761)) (node (node (lf 120957017759898) (lf 1826879) (lf 120957017759898) (lf 120957017759898)) (node (lf 9076798001593970114710) (lf 16375513130) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16846315707) (lf 13422362691)) (node (node (lf 31339772698647) (lf 778282) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332555767885) (lf 9002983993249698086980) (lf 53332555767885) (lf 53332555767885)) (lf 3260675) (lf 963853888913047576))) (node (node (node (lf 3154255887) (lf 109963645616186) (lf 3154255887) (lf 3154255887)) (node (lf 7896134315035445444742) (lf 12818677864) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 13282160193960349040712) (lf 3195205)) (node (node (lf 48929945329673) (lf 7896107283534492270646) (lf 48929945329673) (lf 48929945329673)) (node (lf 1071978770998018190) (lf 884748) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 8121147447) (lf 3244397)) (node (node (lf 1269903) (lf 122609103093768) (lf 1269903) (lf 1269903)) (node (lf 48933972287513) (lf 7248248888) (lf 48933972287513) (lf 48933972287513)) (lf 114852675792889672658288700) (lf 10469212176)) (node (node (lf 1405189058262908952) (lf 122607492759602) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 139103053766861) (lf 120960372670546) (lf 139103053766861) (lf 139103053766861)) (lf 3293453) (lf 102265050841116)))) (node (node (node (node (lf 1204359) (lf 7896125283639350624284) (lf 1204359) (lf 1204359)) (node (lf 1423172670715281436) (lf 1004413780731969604) (lf 1423172670715281436) (lf 1423172670715281436)) (lf 1843297) (lf 3522845)) (node (node (lf 10134659219) (lf 112163608428616) (lf 10134659219) (lf 10134659219)) (node (lf 50033081294923) (lf 990899676335603720) (lf 50033081294923) (lf 50033081294923)) (lf 7584211023) (lf 3457359)) (node (node (lf 6107127827) (lf 9150548940839411433544) (lf 6107127827) (lf 6107127827)) (node (lf 64327135158341) (lf 7969939277134040809492) (lf 64327135158341) (lf 64327135158341)) (lf 66528305946681) (lf 3539321)) (node (node (lf 15100813465) (lf 12818645004) (lf 15100813465) (lf 15100813465)) (node (lf 1117015867454455960) (lf 7248609336) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 2105567) (lf 138546787287056))) (node (node (node (lf 108861718642823) (lf 12214255662) (lf 108861718642823) (lf 108861718642823)) (node (lf 1614019) (lf 1004421477716131914) (lf 1614019) (lf 1614019)) (lf 876611) (lf 3408175)) (node (node (lf 10182981044251920580612) (lf 13825114190) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 51132458688581) (lf 1098959680723648524) (lf 51132458688581) (lf 51132458688581)) (lf 7718199347) (lf 3178841)) (node (node (lf 51129237020685) (lf 1008926169741606996) (lf 51129237020685) (lf 51129237020685)) (node (lf 48934106587207) (lf 4026990634) (lf 48934106587207) (lf 48934106587207)) (lf 8389615731) (lf 10200834072)) (node (node (lf 11289668611578869858322) (lf 122610311200806) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 9224371956382669815962) (lf 111063828348996) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 8658034753) (lf 123155503644696))) (node (node (node (lf 15944059559947) (lf 1135030259721961518) (lf 15944059559947) (lf 15944059559947)) (node (lf 98530627489893313900199942) (lf 1564780) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 7047274567) (lf 3391803)) (node (node (lf 12282175639) (lf 123159932829786) (lf 12282175639) (lf 12282175639)) (node (lf 14765629636) (lf 945863679390810124) (lf 14765629636) (lf 14765629636)) (lf 13724936103172250681444) (lf 3162467)) (node (node (lf 270351) (lf 12818137096) (lf 270351) (lf 270351)) (node (lf 66526426882133) (lf 107764085456946) (lf 66526426882133) (lf 66526426882133)) (lf 9298289549712696230074) (lf 688163)) (node (node (lf 65424633258023) (lf 122610042732586) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332555702301) (lf 115462009143366) (lf 53332555702301) (lf 53332555702301)) (lf 3350935) (lf 1134990677303263256))) (node (node (node (lf 5301985295) (lf 117660227125306) (lf 5301985295) (lf 5301985295)) (node (lf 1646665) (lf 4026630152) (lf 1646665) (lf 1646665)) (lf 7315742795) (lf 3342661)) (node (node (lf 84628054252200188107210772) (lf 7527172404258653405242) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 102158438020456222141603906) (lf 7969795161945964691476) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 7986798647) (lf 3285391)) (node (node (lf 1564823) (lf 115461539381256) (lf 1564823) (lf 1564823)) (node (lf 66526963769369) (lf 945863679390810168) (lf 66526963769369) (lf 66526963769369)) (lf 139105067245789) (lf 12482723856)) (node (node (lf 33539064422427) (lf 516152) (lf 33539064422427) (lf 33539064422427)) (node (lf 123709890863261) (lf 14496399448) (lf 123709890863261) (lf 123709890863261)) (lf 3440913) (lf 113260167282716)))) (node (node (node (node (lf 1409359877) (lf 7896134290838605381660) (lf 1409359877) (lf 1409359877)) (node (lf 516151) (lf 1004418178778546244) (lf 516151) (lf 516151)) (lf 12987084341976450695200) (lf 3522847)) (node (node (lf 12013723795) (lf 119860189937736) (lf 12013723795) (lf 12013723795)) (node (lf 99740291233316286277107722) (lf 13556596744) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 16040911055) (lf 3195219)) (node (node (lf 12550643867) (lf 981896874993287244) (lf 12550643867) (lf 12550643867)) (node (lf 64327672078421) (lf 972858890620960788) (lf 64327672078421) (lf 64327672078421)) (lf 113643749955258445950943288) (lf 3391869)) (node (node (lf 417827) (lf 9932890132) (lf 417827) (lf 417827)) (node (lf 104576584825608357357961290) (lf 972885277557686332) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 2056415) (lf 10200924184))) (node (node (node (lf 9740205138888510980100) (lf 13690830894) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1613893) (lf 14094426194) (lf 1613893) (lf 1613893)) (lf 1990887) (lf 3522863)) (node (node (lf 10201768082) (lf 13825343566) (lf 10201768082) (lf 10201768082)) (node (lf 51132458688525) (lf 97860293378060) (lf 51132458688525) (lf 51132458688525)) (lf 16443662515) (lf 3490139)) (node (node (lf 85837127663781805736280084) (lf 1135030259721961556) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 103367511432038939215052822) (lf 491562) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 8255332443) (lf 10469269532)) (node (node (lf 133602945163411) (lf 6375800874) (lf 133602945163411) (lf 133602945163411)) (node (lf 68725987057755) (lf 118760409858116) (lf 68725987057755) (lf 68725987057755)) (lf 17249050873) (lf 7379517368183718068248))) (node (node (node (lf 42333143965709) (lf 112162400469046) (lf 42333143965709) (lf 42333143965709)) (node (lf 127007486189767) (lf 16376127604) (lf 127007486189767) (lf 127007486189767)) (lf 16040911047) (lf 3375425)) (node (node (lf 12282159239) (lf 15033303136) (lf 12282159239) (lf 12282159239)) (node (lf 12322920488879339945998) (lf 13288128524) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 138555110105330) (lf 3309923)) (node (node (lf 188431) (lf 12818251784) (lf 188431) (lf 188431)) (node (lf 53332287348761) (lf 115460666966066) (lf 53332287348761) (lf 53332287348761)) (lf 68727732019261) (lf 16643981347)) (node (node (lf 135252682399922) (lf 134155384815658) (lf 135252682399922) (lf 135252682399922)) (node (lf 68725718556701) (lf 972886378143219782) (lf 68725718556701) (lf 68725718556701)) (lf 3211529) (lf 9298122867041077215256))) (node (node (node (lf 9346855575561) (lf 136351925076026) (lf 9346855575561) (lf 9346855575561)) (node (lf 57730333745223) (lf 3758440456) (lf 57730333745223) (lf 57730333745223)) (lf 16846250187) (lf 3260743)) (node (node (lf 87971199107220) (lf 1135030259721961536) (lf 87971199107220) (lf 87971199107220)) (node (lf 1089990970954113218) (lf 9932603412) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 16712130775) (lf 3457393)) (node (node (lf 2214830105) (lf 12818645000) (lf 2214830105) (lf 2214830105)) (node (lf 136904298930391) (lf 1098986069003108408) (lf 136904298930391) (lf 136904298930391)) (lf 140754468946140) (lf 13825064976)) (node (node (lf 67623924883483) (lf 122609640030264) (lf 67623924883483) (lf 67623924883483)) (node (lf 1008927827197264028) (lf 134155183489116) (lf 1008927827197264028) (lf 1008927827197264028)) (lf 3178773) (lf 123155772080156))))) (node (node (node (node (node (lf 90117) (lf 900805692213428252) (lf 90117) (lf 90117)) (node (lf 137451705688242) (lf 122608700391484) (lf 137451705688242) (lf 137451705688242)) (node (lf 778331) (lf 9003002018643323879512) (lf 778331) (lf 778331)) (lf 3424537)) (node (node (lf 1224996691971768328) (lf 688192) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 57730333745161) (lf 458760) (lf 57730333745161) (lf 57730333745161)) (lf 68727060930637) (lf 3244363)) (node (node (lf 118757994471572) (lf 8265060189303468556360) (lf 118757994471572) (lf 118757994471572)) (node (lf 51133264076883) (lf 108861583835156) (lf 51133264076883) (lf 51133264076883)) (lf 16577781943) (lf 3277173)) (node (node (lf 4362346521) (lf 12818137100) (lf 4362346521) (lf 4362346521)) (node (lf 136904298930377) (lf 14496235576) (lf 136904298930377) (lf 136904298930377)) (lf 1007735) (lf 917520))) (node (node (node (lf 1105927) (lf 1008892084881096732) (lf 1105927) (lf 1105927)) (node (lf 96718788228421268288241696) (lf 1099000917779185732) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 1013431976714764448) (lf 3326247)) (node (node (lf 7748434236364146507923) (lf 13690896460) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 120410416439435) (lf 884744) (lf 120410416439435) (lf 120410416439435)) (lf 1657395039200723048) (lf 3424597)) (node (node (lf 14698111115) (lf 981897974504915022) (lf 14698111115) (lf 14698111115)) (node (lf 51132995510293) (lf 491558) (lf 51132995510293) (lf 51132995510293)) (lf 1153058410315284696) (lf 3359103)) (node (node (lf 10994736874783047434250) (lf 122608700391462) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 138003542139091) (lf 14764703804) (lf 138003542139091) (lf 138003542139091)) (lf 2105473) (lf 10201071640))) (node (node (node (lf 5033271307) (lf 15033172014) (lf 5033271307) (lf 5033271307)) (node (lf 112163609419970) (lf 14496292952) (lf 112163609419970) (lf 112163609419970)) (lf 7852597349) (lf 3326259)) (node (node (lf 1677910023) (lf 917588) (lf 1677910023) (lf 1677910023)) (node (lf 59929625468941) (lf 115454224302092) (lf 59929625468941) (lf 59929625468941)) (lf 16309182643) (lf 3375457)) (node (node (lf 121506840682645) (lf 9298167939321234718810) (lf 121506840682645) (lf 121506840682645)) (node (lf 8191327264458147414166) (lf 14496235562) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 16980599003) (lf 524323)) (node (node (lf 1089973376620322962) (lf 122608700391466) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 68725718605901) (lf 7969939303522319876164) (lf 68725718605901) (lf 68725718605901)) (lf 3187075) (lf 8265042148516679974936))) (node (node (node (lf 1171471) (lf 136351656640566) (lf 1171471) (lf 1171471)) (node (lf 127008023109831) (lf 1099000918718709842) (lf 127008023109831) (lf 127008023109831)) (lf 66528037642341) (lf 3522881)) (node (node (lf 31337759301641) (lf 138555109113976) (lf 31337759301641) (lf 31337759301641)) (node (lf 1071978770998051014) (lf 14496235532) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 2023543) (lf 3309929)) (node (node (lf 1564833) (lf 122608700391432) (lf 1564833) (lf 1564833)) (node (lf 66526963769429) (lf 134152364916786) (lf 66526963769429) (lf 66526963769429)) (lf 68727329235005) (lf 83567178874896)) (node (node (lf 66524279136281) (lf 11946156082) (lf 66524279136281) (lf 66524279136281)) (node (lf 123709890977997) (lf 134153975529546) (lf 123709890977997) (lf 123709890977997)) (lf 3178765) (lf 10469359644)))) (node (node (node (node (lf 155659) (lf 8265042150715703230492) (lf 155659) (lf 155659)) (node (lf 68723839311931) (lf 12818645052) (lf 68723839311931) (lf 68723839311931)) (lf 1827035) (lf 3391773)) (node (node (lf 3422773267) (lf 917568) (lf 3422773267) (lf 3422773267)) (node (lf 14497161414) (lf 891820483057057800) (lf 14497161414) (lf 14497161414)) (lf 13429788193594314358860) (lf 3359055)) (node (node (lf 3959660571) (lf 1008916274136907848) (lf 3959660571) (lf 3959660571)) (node (lf 51132995625029) (lf 9932963860) (lf 51132995625029) (lf 51132995625029)) (lf 66528440295481) (lf 3424633)) (node (node (lf 6510092321) (lf 1564684) (lf 6510092321) (lf 6510092321)) (node (lf 1117015867454570696) (lf 16375513144) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 2105595) (lf 109955995140112))) (node (node (node (lf 4765048839) (lf 8265123215508996046876) (lf 4765048839) (lf 4765048839)) (node (lf 581699) (lf 13556768842) (lf 581699) (lf 581699)) (lf 843877) (lf 3260715)) (node (node (lf 46731190542357) (lf 13691125836) (lf 46731190542357) (lf 46731190542357)) (node (lf 8634058123378647646346) (lf 882786895388639244) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 7986896947) (lf 3473751)) (node (node (lf 33537051025429) (lf 1008923970718318676) (lf 33537051025429) (lf 33537051025429)) (node (lf 102762974726248130400632852) (lf 852006) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 140754200477912) (lf 3473791)) (node (node (lf 11142328850567594819598) (lf 1826854) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8191345281055680184474) (lf 108864805060676) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 8658067521) (lf 10201235480))) (node (node (node (lf 13624270987) (lf 113254932676654) (lf 13624270987) (lf 13624270987)) (node (lf 47834058006599) (lf 1564776) (lf 47834058006599) (lf 47834058006599)) (lf 7852564549) (lf 3178809)) (node (node (lf 5838921751) (lf 123159664394326) (lf 5838921751) (lf 5838921751)) (node (lf 13758972100) (lf 491532) (lf 13758972100) (lf 13758972100)) (lf 68727597867093) (lf 3490145)) (node (node (lf 120956816408724) (lf 12817891336) (lf 120956816408724) (lf 120956816408724)) (node (lf 1777753) (lf 11945836594) (lf 1777753) (lf 1777753)) (lf 16846250203) (lf 13690830883)) (node (node (lf 65424767508519) (lf 1826858) (lf 65424767508519) (lf 65424767508519)) (node (lf 68725987057749) (lf 990899677141106756) (lf 68725987057749) (lf 68725987057749)) (lf 3285391) (lf 981868287690965016))) (node (node (node (lf 5301739535) (lf 112162668904506) (lf 5301739535) (lf 5301739535)) (node (lf 8486430125394151096454) (lf 134153237332072) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 13282196222757368004680) (lf 3227973)) (node (node (lf 48932092846101) (lf 1135007169977679926) (lf 48932092846101) (lf 48932092846101)) (node (lf 1728595) (lf 16375513100) (lf 1728595) (lf 1728595)) (lf 7986896983) (lf 3260781)) (node (node (lf 1564827) (lf 1564680) (lf 1564827) (lf 1564827)) (node (lf 66526426865689) (lf 134148203708472) (lf 66526426865689) (lf 66526426865689)) (lf 114852675792889672121417788) (lf 900805692213133328)) (node (node (lf 1531963) (lf 1099000916571226162) (lf 1531963) (lf 1531963)) (node (lf 121510733389981) (lf 14093713490) (lf 121510733389981) (lf 121510733389981)) (lf 3326221) (lf 10469507100)))) (node (node (node (node (lf 1204363) (lf 8043699236229295472668) (lf 1204363) (lf 1204363)) (node (lf 1423205656064114716) (lf 13154902084) (lf 1423205656064114716) (lf 1423205656064114716)) (lf 12987084341976450695256) (lf 3359007)) (node (node (lf 10403094675) (lf 113263120072776) (lf 10403094675) (lf 10403094675)) (node (lf 99740291233317385855918146) (lf 13288128520) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 7584210991) (lf 3490127)) (node (node (lf 6107389979) (lf 8265123239698251857992) (lf 6107389979) (lf 6107389979)) (node (lf 46734814781461) (lf 9002956945263654748180) (lf 46734814781461) (lf 46734814781461)) (lf 70926621024313) (lf 3187075)) (node (node (lf 123156108116120) (lf 12818677772) (lf 123156108116120) (lf 123156108116120)) (node (lf 1794139) (lf 134148204068920) (lf 1794139) (lf 1794139)) (lf 2105535) (lf 1135030259721961488))) (node (node (node (lf 13745036271623) (lf 12482723886) (lf 13745036271623) (lf 13745036271623)) (node (lf 1630403) (lf 1004423676739420234) (lf 1630403) (lf 1630403)) (lf 942115) (lf 3440943)) (node (node (lf 10182981046450943836164) (lf 117661569302606) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 59928551710789) (lf 311308) (lf 59928551710789) (lf 59928551710789)) (lf 16577896691) (lf 3211609)) (node (node (lf 51131384569877) (lf 1117012562409111636) (lf 51131384569877) (lf 51131384569877)) (node (lf 65426781003847) (lf 458794) (lf 65426781003847) (lf 65426781003847)) (lf 8389615723) (lf 10201096216)) (node (node (lf 11289920813158002606098) (lf 134155384815654) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1810525) (lf 8117477227315245695044) (lf 1810525) (lf 1810525)) (lf 8657969249) (lf 10201464856))) (node (node (node (lf 42332338626571) (lf 102266795671606) (lf 42332338626571) (lf 42332338626571)) (node (lf 98531217785703672605851654) (lf 884831) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7047274535) (lf 3244349)) (node (node (lf 14429659287) (lf 14630649946) (lf 14429659287) (lf 14429659287)) (node (lf 1695823) (lf 990899676335603724) (lf 1695823) (lf 1695823)) (lf 13724918087124272316500) (lf 3195235)) (node (node (lf 221207) (lf 14965620744) (lf 221207) (lf 221207)) (node (lf 48934106603545) (lf 7969876243231931924530) (lf 48934106603545) (lf 48934106603545)) (lf 2072701) (lf 688195)) (node (node (lf 93696104730989123407855638) (lf 122610311200810) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725987057693) (lf 13288407110) (lf 68725987057693) (lf 68725987057693)) (lf 3482023) (lf 8043744270026546003992))) (node (node (node (lf 13892706443) (lf 119859250413626) (lf 13892706443) (lf 13892706443)) (node (lf 48933166964805) (lf 98312) (lf 48933166964805) (lf 48933166964805)) (lf 7315742763) (lf 3162439)) (node (node (lf 84628054252200188107210760) (lf 9150566947541339553850) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 102157552558725185994768402) (lf 9932570644) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 7986667575) (lf 3375473)) (node (node (lf 1826967) (lf 122609640030216) (lf 1826967) (lf 1826967)) (node (lf 66526426767385) (lf 990899676335603768) (lf 66526426767385) (lf 66526426767385)) (lf 141304224719069) (lf 524304)) (node (node (lf 67624059232299) (lf 1564728) (lf 67624059232299) (lf 67624059232299)) (node (lf 139103322218653) (lf 134154915053656) (lf 139103322218653) (lf 139103322218653)) (lf 3457297) (lf 10469670940)))) (node (node (node (node (lf 4630585349) (lf 8043708243428550230044) (lf 4630585349) (lf 4630585349)) (node (lf 516143) (lf 1004421477313478724) (lf 516143) (lf 516143)) (lf 12987084341976450662432) (lf 3162407)) (node (node (lf 14161207443) (lf 123158724870216) (lf 14161207443) (lf 14161207443)) (node (lf 120410416455883) (lf 14093533192) (lf 120410416455883) (lf 120410416455883)) (lf 131407344877774) (lf 3227987)) (node (node (lf 14698127515) (lf 1008918473160163404) (lf 14698127515) (lf 14698127515)) (node (lf 64327403610181) (lf 9002983966861419020308) (lf 64327403610181) (lf 64327403610181)) (lf 113643749955258445950812216) (lf 3416479)) (node (node (lf 56628540203047) (lf 14966489108) (lf 56628540203047) (lf 56628540203047)) (node (lf 104575551798932480008470554) (lf 13288128572) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 2056383) (lf 918817891967942680))) (node (node (node (lf 9740205143286557491204) (lf 13825065006) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 46734412161093) (lf 14093639762) (lf 46734412161093) (lf 46734412161093)) (lf 1990891) (lf 3162419)) (node (node (lf 10470203538) (lf 138552290541646) (lf 10470203538) (lf 10470203538)) (node (lf 59928551710733) (lf 11945787404) (lf 59928551710733) (lf 59928551710733)) (lf 16577880275) (lf 3178845)) (node (node (lf 85837127663781805736280076) (lf 138546787516500) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 119311441748167) (lf 13153894442) (lf 119311441748167) (lf 119311441748167)) (lf 8255332411) (lf 10469531676)) (node (node (lf 102266796662930) (lf 14965735466) (lf 102266796662930) (lf 102266796662930)) (node (lf 53332555816989) (lf 120959433146436) (lf 53332555816989) (lf 53332555816989)) (lf 17249050849) (lf 1008889885857677336))) (node (node (node (lf 9887797105876965343236) (lf 12214501430) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 113812943986823) (lf 16375513183) (lf 113812943986823) (lf 113812943986823)) (lf 16577781959) (lf 3408193)) (node (node (lf 14429642887) (lf 136354475212896) (lf 14429642887) (lf 14429642887)) (node (lf 12322920488879339913230) (lf 13556596748) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 138555110105330) (lf 3342691)) (node (node (lf 86441664369572614215221262) (lf 14965735432) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 66526426882121) (lf 118759201898546) (lf 66526426882121) (lf 66526426882121)) (lf 70926889492573) (lf 16643981379)) (node (node (lf 1107989974220161174) (lf 882810542271004722) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 68725718491165) (lf 990900776652734534) (lf 68725718491165) (lf 68725718491165)) (lf 3227913) (lf 9150593950447406153752))) (node (node (node (lf 18143082815497) (lf 138550948364346) (lf 18143082815497) (lf 18143082815497)) (node (lf 57729259986953) (lf 97860293378056) (lf 57729259986953) (lf 57729259986953)) (lf 68727060930667) (lf 3293511)) (node (node (lf 972865490711134356) (lf 1135043453861691456) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 981902380672499858) (lf 107762072190996) (lf 981902380672499858) (lf 981902380672499858)) (lf 16712130743) (lf 3482023)) (node (node (lf 2214830097) (lf 12818677768) (lf 2214830097) (lf 2214830097)) (node (lf 123709622509721) (lf 108858631045176) (lf 123709622509721) (lf 123709622509721)) (lf 139105000128732) (lf 688144)) (node (node (lf 94905178124558541550665754) (lf 118760074313784) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1135030266232520860) (lf 884840) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3195157) (lf 10469900316))))) (node (node (node (node (node (lf 286725) (lf 7527172387765978988572) (lf 286725) (lf 286725)) (node (lf 1126004372998078618) (lf 1564732) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 778327) (lf 3490073)) (node (node (lf 1204243) (lf 14362001472) (lf 1204243) (lf 1204243)) (node (lf 12101460469257547055112) (lf 6979780616) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 13429734148749317144652) (lf 3260747)) (node (node (lf 1269787) (lf 918844282663174216) (lf 1269787) (lf 1269787)) (node (lf 48933972369477) (lf 111060607123476) (lf 48933972369477) (lf 48933972369477)) (lf 16577650871) (lf 3309941)) (node (node (lf 6509830169) (lf 105015306240012) (lf 6509830169) (lf 6509830169)) (node (lf 123709622395033) (lf 14764703800) (lf 123709622395033) (lf 123709622395033)) (lf 1007727) (lf 16643981328))) (node (node (node (lf 1543577607) (lf 1134992876326518812) (lf 1543577607) (lf 1543577607)) (node (lf 11806492703664705601568) (lf 13289119814) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 9445746397716005191840) (lf 3162411)) (node (node (lf 1220629) (lf 117661435084876) (lf 1220629) (lf 1220629)) (node (lf 8634058124478226456770) (lf 16375513096) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 1990771) (lf 3359063)) (node (node (lf 14698373275) (lf 1135020364117213262) (lf 14698373275) (lf 14698373275)) (node (lf 64327672045589) (lf 13153894438) (lf 64327672045589) (lf 64327672045589)) (lf 140754200477940) (lf 3383707)) (node (node (lf 10994736881380117200906) (lf 122608834625574) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 138003542139083) (lf 852028) (lf 138003542139083) (lf 138003542139083)) (lf 8658067577) (lf 109961363914776))) (node (node (node (lf 2885902347) (lf 917550) (lf 2885902347) (lf 2885902347)) (node (lf 13423386818) (lf 14967046232) (lf 13423386818) (lf 13423386818)) (lf 7047258181) (lf 3359031)) (node (node (lf 3691192343) (lf 16643981396) (lf 3691192343) (lf 3691192343)) (node (lf 121509793849541) (lf 6979780620) (lf 121509793849541) (lf 121509793849541)) (lf 2007157) (lf 3408225)) (node (node (lf 87971467575444) (lf 1135030259722092640) (lf 87971467575444) (lf 87971467575444)) (node (lf 9076798002144061571222) (lf 14764703786) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16980598971) (lf 548928)) (node (node (lf 1499191) (lf 122608834625578) (lf 1499191) (lf 1499191)) (node (lf 51133398229021) (lf 9002956971651933814852) (lf 51133398229021) (lf 51133398229021)) (lf 3195139) (lf 9150485864056349065240))) (node (node (node (lf 1140973579) (lf 138550679928886) (lf 1140973579) (lf 1140973579)) (node (lf 127007486173319) (lf 1099000919121363032) (lf 127007486173319) (lf 127007486173319)) (lf 62129454227529) (lf 3547567)) (node (node (lf 48929945346057) (lf 837769590544482358) (lf 48929945346057) (lf 48929945346057)) (node (lf 999912930287337614) (lf 14764703756) (lf 999912930287337614) (lf 999912930287337614)) (lf 8121147507) (lf 3342697)) (node (node (lf 1826977) (lf 108864469516296) (lf 1826977) (lf 1826977)) (node (lf 53332287332377) (lf 107756703416376) (lf 53332287332377) (lf 53332287332377)) (lf 68726792364093) (lf 1008889885857349648)) (node (node (lf 66524816023577) (lf 14966734898) (lf 66524816023577) (lf 66524816023577)) (node (lf 139103322218715) (lf 990902975944425546) (lf 139103322218715) (lf 139103322218715)) (lf 3195149) (lf 900805692213280796)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9150485866255372320796) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 68723570860061) (lf 12818677820) (lf 68723570860061) (lf 68723570860061)) (lf 1827031) (lf 3473693)) (node (node (lf 5570256915) (lf 16643981376) (lf 5570256915) (lf 5570256915)) (node (lf 14497161412) (lf 13153894408) (lf 14497161412) (lf 14497161412)) (lf 1957999) (lf 3408207)) (node (node (lf 6107144219) (lf 1117002666804412488) (lf 6107144219) (lf 6107144219)) (node (lf 64327672045651) (lf 9932996628) (lf 64327672045651) (lf 64327672045651)) (lf 66528306077785) (lf 3449251)) (node (node (lf 10805813401) (lf 778252) (lf 10805813401) (lf 10805813401)) (node (lf 1008925627905540248) (lf 990907372917112888) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 2105591) (lf 123151745286160))) (node (node (node (lf 13355835527) (lf 9298140883638609985564) (lf 13355835527) (lf 13355835527)) (node (lf 614467) (lf 14966931530) (lf 614467) (lf 614467)) (lf 876645) (lf 3309867)) (node (node (lf 46730922074117) (lf 136353133035596) (lf 46730922074117) (lf 46730922074117)) (node (lf 8634058124478159274122) (lf 9932275724) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 8255332435) (lf 3490135)) (node (node (lf 33537051025421) (lf 1117010363385823316) (lf 33537051025421) (lf 33537051025421)) (node (lf 102762974726248130400518164) (lf 884774) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 140754200461528) (lf 3506559)) (node (node (lf 1466419) (lf 122609640030246) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029675162) (lf 7969885260326791331908) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 8658034801) (lf 117657945423896))) (node (node (node (lf 13624369291) (lf 1008919572671741998) (lf 13624369291) (lf 13624369291)) (node (lf 56630687948871) (lf 852063) (lf 56630687948871) (lf 56630687948871)) (lf 1892455) (lf 3277113)) (node (node (lf 10268893331) (lf 14362214486) (lf 10268893331) (lf 10268893331)) (node (lf 14765629642) (lf 909834881834975244) (lf 14765629642) (lf 14765629642)) (lf 68727329300565) (lf 3514795)) (node (node (lf 120957017759892) (lf 105013292728328) (lf 120957017759892) (lf 120957017759892)) (node (lf 53332287348821) (lf 97863783088178) (lf 53332287348821) (lf 53332287348821)) (lf 16846250171) (lf 13690830915)) (node (node (lf 65424767508503) (lf 115461539381290) (lf 65424767508503) (lf 65424767508503)) (node (lf 53332555767837) (lf 990899677409542212) (lf 53332555767837) (lf 53332555767837)) (lf 3293443) (lf 1008889885857841176))) (node (node (node (lf 3154239499) (lf 113262180548666) (lf 3154239499) (lf 3154239499)) (node (lf 8486466154191170060422) (lf 134153237332076) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7449976939) (lf 3260741)) (node (node (lf 48932092846089) (lf 8265105215404137693238) (lf 48932092846089) (lf 48932092846089)) (node (lf 50033618231379) (lf 1098993765584617484) (lf 50033618231379) (lf 50033618231379)) (lf 7986896951) (lf 3309933)) (node (node (lf 1826971) (lf 778248) (lf 1826971) (lf 1826971)) (node (lf 66526963769417) (lf 891820483057057848) (lf 66526963769417) (lf 66526963769417)) (lf 114852565098911132447113276) (lf 376848)) (node (node (lf 33539064487979) (lf 12818284600) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103053766813) (lf 14093746258) (lf 139103053766813) (lf 139103053766813)) (lf 3375377) (lf 109961632350236)))) (node (node (node (node (lf 106662426919046) (lf 8265060165114212745244) (lf 106662426919046) (lf 106662426919046)) (node (lf 532543) (lf 13154115652) (lf 532543) (lf 532543)) (lf 12986944728738600517664) (lf 3473695)) (node (node (lf 12013707411) (lf 13422461000) (lf 12013707411) (lf 12013707411)) (node (lf 99739700883462732043010058) (lf 972886377069330440) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 7449731119) (lf 3539279)) (node (node (lf 10537361555) (lf 9150593976835685220424) (lf 10537361555) (lf 10537361555)) (node (lf 64327135158293) (lf 8117540251321749930004) (lf 64327135158293) (lf 64327135158293)) (lf 66527500640313) (lf 3219847)) (node (node (lf 319523) (lf 134153237331980) (lf 319523) (lf 319523)) (node (lf 51133398278219) (lf 134148204101688) (lf 51133398278219) (lf 51133398278219)) (lf 2056439) (lf 85772107743256))) (node (node (node (lf 13745036271621) (lf 524334) (lf 13745036271621) (lf 13745036271621)) (node (lf 1663171) (lf 1099000918181838922) (lf 1663171) (lf 1663171)) (lf 106994141370981130044981282) (lf 3457327)) (node (node (lf 86321931657363) (lf 119860592590926) (lf 86321931657363) (lf 86321931657363)) (node (lf 42336231399437) (lf 3758440460) (lf 42336231399437) (lf 42336231399437)) (lf 16846332147) (lf 3359067)) (node (node (lf 51131384569869) (lf 1135026961187029076) (lf 51131384569869) (lf 51131384569869)) (node (lf 103366625961301253300994070) (lf 7248216106) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 8389615707) (lf 1134990677302861848)) (node (node (lf 11289920815357025861650) (lf 122607492284458) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 53332555817045) (lf 909834884116725828) (lf 53332555817045) (lf 53332555817045)) (lf 8657969217) (lf 136349643374616))) (node (node (node (lf 15944059559941) (lf 12214337590) (lf 15944059559941) (lf 15944059559941)) (node (lf 98531217821732469624815622) (lf 1826924) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7986798631) (lf 3277117)) (node (node (lf 12282159251) (lf 136354072559706) (lf 12282159251) (lf 12282159251)) (node (lf 61028197556295) (lf 107759387836428) (lf 61028197556295) (lf 61028197556295)) (lf 13724936101522781798484) (lf 3228003)) (node (node (lf 221199) (lf 105015306240008) (lf 221199) (lf 221199)) (node (lf 53332287348809) (lf 108863597101106) (lf 53332287348809) (lf 53332287348809)) (lf 68727732084845) (lf 15033172003)) (node (node (lf 93696104730989123407757334) (lf 12818645034) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718556749) (lf 13288439878) (lf 68725718556749) (lf 68725718556749)) (lf 3383707) (lf 8265105198911463276568))) (node (node (node (lf 13892706439) (lf 123157785346106) (lf 13892706439) (lf 13892706439)) (node (lf 57729259987013) (lf 9932275720) (lf 57729259987013) (lf 57729259987013)) (lf 7181262891) (lf 3211591)) (node (node (lf 119307280507029) (lf 918844280247222336) (lf 119307280507029) (lf 119307280507029)) (node (lf 102158438020456222074355730) (lf 990873288056438804) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 16712130803) (lf 3408241)) (node (node (lf 1826959) (lf 122610042732552) (lf 1826959) (lf 1826959)) (node (lf 103971162662587912732344344) (lf 107759119401016) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 1153060609606975708) (lf 13422362640)) (node (node (lf 32439015923739) (lf 778296) (lf 32439015923739) (lf 32439015923739)) (node (lf 139103053652125) (lf 14764802140) (lf 139103053652125) (lf 139103053652125)) (lf 3490065) (lf 117658213859356)))) (node (node (node (node (lf 1409392645) (lf 8265069172313467502620) (lf 1409392645) (lf 1409392645)) (node (lf 1564859) (lf 1004423676336767044) (lf 1564859) (lf 1564859)) (lf 141302345474265) (lf 3211559)) (node (node (lf 12013756563) (lf 13422690376) (lf 12013756563) (lf 12013756563)) (node (lf 129206509478091) (lf 14496235528) (lf 129206509478091) (lf 129206509478091)) (lf 62129856946281) (lf 3277139)) (node (node (lf 12550627475) (lf 1135019264605585484) (lf 12550627475) (lf 12550627475)) (node (lf 48933972254741) (lf 3758440486) (lf 48933972254741) (lf 48933972254741)) (lf 113643749955258445145505848) (lf 3441021)) (node (node (lf 10847144907794593103878) (lf 14965620774) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 104576584825608357357961242) (lf 13556596796) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2023663) (lf 1134990677302951960))) (node (node (node (lf 1006739467) (lf 688174) (lf 1006739467) (lf 1006739467)) (node (lf 97926681079912863791333380) (lf 14966997074) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1990851) (lf 3195187)) (node (node (lf 10470228117) (lf 14362001492) (lf 10470228117) (lf 10470228117)) (node (lf 59929625468997) (lf 4026990604) (lf 59929625468997) (lf 59929625468997)) (lf 16577880243) (lf 3244381)) (node (node (lf 85837127663780156267462668) (lf 8265123247394833252438) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 119311441748119) (lf 972885277557686314) (lf 119311441748119) (lf 119311441748119)) (lf 8255135803) (lf 900805692213190684)) (node (node (lf 133053390700723) (lf 12818284586) (lf 133053390700723) (lf 133053390700723)) (node (lf 51133398294605) (lf 13154189380) (lf 51133398294605) (lf 51133398294605)) (lf 17249018081) (lf 7527172385566955733016))) (node (node (node (lf 9887797112474236461066) (lf 119858981978166) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 127008023060679) (lf 16376389748) (lf 127008023060679) (lf 127008023060679)) (lf 135255904018630) (lf 3440961)) (node (node (lf 14429905047) (lf 138553498501216) (lf 14429905047) (lf 14429905047)) (node (lf 131405532717255) (lf 990902974870536204) (lf 131405532717255) (lf 131405532717255)) (lf 16645005554) (lf 3178857)) (node (node (lf 1319067) (lf 12818284552) (lf 1319067) (lf 1319067)) (node (lf 48934106505241) (lf 120958225186866) (lf 48934106505241) (lf 48934106505241)) (lf 70926889492541) (lf 16912449571)) (node (node (lf 135252682399894) (lf 1004410480989077554) (lf 135252682399894) (lf 135252682399894)) (node (lf 105181121531399715726983244) (lf 120959835799626) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 3260681) (lf 9298167903037351002136))) (node (node (node (lf 1224988445433233416) (lf 13422362688) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 57730333745221) (lf 11945787400) (lf 57730333745221) (lf 57730333745221)) (lf 62129722712141) (lf 3424585)) (node (node (lf 972865490711134356) (lf 918844280784126024) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1089988771729391762) (lf 7748515297854340235284) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 16577880279) (lf 3506545)) (node (node (lf 4362346525) (lf 134153237331976) (lf 4362346525) (lf 4362346525)) (node (lf 136903762043081) (lf 1098987168514752568) (lf 136903762043081) (lf 136903762043081)) (lf 140754468896988) (lf 14362001424)) (node (node (lf 94905178124558541550600218) (lf 122610042732600) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1135028616763637916) (lf 16375513192) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3277077) (lf 136349911810076))))) (node (node (node (node (node (lf 90119) (lf 7600959364060951412764) (lf 90119) (lf 90119)) (node (lf 137451705688218) (lf 778300) (lf 137451705688218) (lf 137451705688218)) (lf 778319) (lf 3522841)) (node (node (lf 3422724115) (lf 14630469696) (lf 3422724115) (lf 3422724115)) (node (lf 119310502125765) (lf 134148203675656) (lf 119310502125765) (lf 119310502125765)) (lf 13429788193594314408012) (lf 3293515)) (node (node (lf 1946378259) (lf 963880277192114248) (lf 1946378259) (lf 1946378259)) (node (lf 64327403610195) (lf 118757188632596) (lf 64327403610195) (lf 64327403610195)) (lf 2039929) (lf 3252619)) (node (node (lf 4362346513) (lf 12818251788) (lf 4362346513) (lf 4362346513)) (node (lf 136904298930329) (lf 852024) (lf 136904298930329) (lf 136904298930329)) (lf 974959) (lf 16912449552))) (node (node (node (lf 2617319431) (lf 8043744272225569259548) (lf 2617319431) (lf 2617319431)) (node (lf 11806492703664705568800) (lf 13288333382) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 1153045214564941984) (lf 3195179)) (node (node (lf 46730922074131) (lf 119860458373196) (lf 46730922074131) (lf 46730922074131)) (node (lf 8043708269824413548682) (lf 118754235842568) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 7852679251) (lf 3408215)) (node (node (lf 8043618171440365453450) (lf 8265123242996786741326) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 64327135043605) (lf 13288128550) (lf 64327135043605) (lf 64327135043605)) (lf 1153058410315284696) (lf 3408255)) (node (node (lf 11142328850567594852390) (lf 122609103093798) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 121510733373595) (lf 884796) (lf 121510733373595) (lf 121510733373595)) (lf 8658067569) (lf 112160387203096))) (node (node (node (lf 5033385995) (lf 16643981358) (lf 5033385995) (lf 5033385995)) (node (lf 13691822274) (lf 14764728412) (lf 13691822274) (lf 13691822274)) (lf 7852630117) (lf 3424567)) (node (node (lf 5838675991) (lf 16912449620) (lf 5838675991) (lf 5838675991)) (node (lf 120960038027460) (lf 7248216076) (lf 120960038027460) (lf 120960038027460)) (lf 68727597867123) (lf 3440993)) (node (node (lf 990879889489084564) (lf 1135043453861691504) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 9076798002144061472918) (lf 884778) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 16846315739) (lf 13422362659)) (node (node (lf 31339772796967) (lf 1564714) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718605853) (lf 972885278631592004) (lf 68725718605853) (lf 68725718605853)) (lf 3219847) (lf 7600977376260437671960))) (node (node (node (lf 1140973575) (lf 12482773050) (lf 1140973575) (lf 1140973575)) (node (lf 8486466157489772093634) (lf 1099000919389798492) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 66528037642313) (lf 3178821)) (node (node (lf 31337759285257) (lf 7527172402059630149686) (lf 31337759285257) (lf 31337759285257)) (node (lf 1071978770998050958) (lf 851980) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 8121147479) (lf 3178861)) (node (node (lf 1269911) (lf 122608834625544) (lf 1269911) (lf 1269911)) (node (lf 66526426865737) (lf 491576) (lf 66526426865737) (lf 66526426865737)) (lf 114852675792889672658419804) (lf 1134990677302771728)) (node (node (lf 1405158271937331224) (lf 105015306715186) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 123709890977949) (lf 118761349382226) (lf 123709890977949) (lf 123709890977949)) (lf 3244301) (lf 100066027552796)))) (node (node (node (node (lf 1138823) (lf 918820091528314908) (lf 1138823) (lf 1138823)) (node (lf 68723839311901) (lf 891820491177246788) (lf 68723839311901) (lf 68723839311901)) (lf 1827023) (lf 3490077)) (node (node (lf 5570453523) (lf 16912449600) (lf 5570453523) (lf 5570453523)) (node (lf 1663051) (lf 972885277557686280) (lf 1663051) (lf 1663051)) (lf 7584211047) (lf 3440975)) (node (node (lf 3959644179) (lf 8265105225299742343240) (lf 3959644179) (lf 3959644179)) (node (lf 51132995624981) (lf 134150351650836) (lf 51132995624981) (lf 51132995624981)) (lf 66528306077753) (lf 3506553)) (node (node (lf 15100813469) (lf 1826828) (lf 15100813469) (lf 15100813469)) (node (lf 1117015867454570648) (lf 1098997064119550008) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 2105583) (lf 1117002666804314128))) (node (node (node (lf 13355901063) (lf 9298167905236374257692) (lf 13355901063) (lf 13355901063)) (node (lf 680003) (lf 1004418179181199434) (lf 680003) (lf 680003)) (lf 876647) (lf 3359023)) (node (node (lf 10182728842672787832836) (lf 138552156323916) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1679437) (lf 945837291111350284) (lf 1679437) (lf 1679437)) (lf 8255332403) (lf 3539287)) (node (node (lf 33537050976269) (lf 1135024762163740756) (lf 33537050976269) (lf 33537050976269)) (node (lf 1761367) (lf 16375513126) (lf 1761367) (lf 1761367)) (lf 2056315) (lf 3539327)) (node (node (lf 63225878437907) (lf 122610042732582) (lf 63225878437907) (lf 63225878437907)) (node (lf 9224371956933029609626) (lf 8117459212916736180292) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 8658034785) (lf 119856968712216))) (node (node (node (lf 111061010333835) (lf 138546787287086) (lf 111061010333835) (lf 111061010333835)) (node (lf 98531217821735768226848834) (lf 1826920) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 7986815079) (lf 3359035)) (node (node (lf 10268893319) (lf 138552827412566) (lf 10268893319) (lf 10268893319)) (node (lf 120960038027460) (lf 13153894412) (lf 120960038027460) (lf 120960038027460)) (lf 112434676557187077582389332) (lf 3539297)) (node (node (lf 270363) (lf 14965587976) (lf 270363) (lf 270363)) (node (lf 48934106603593) (lf 11945869362) (lf 48934106603593) (lf 48934106603593)) (lf 16846119099) (lf 13691805772)) (node (node (lf 30239992635415) (lf 122609640030250) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725987057741) (lf 111063962566726) (lf 68725987057741) (lf 68725987057741)) (lf 3318163) (lf 1116976278525345816))) (node (node (node (lf 3154239495) (lf 12482936890) (lf 3154239495) (lf 3154239495)) (node (lf 8486466157489704943750) (lf 3758194696) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 8255283307) (lf 3293509)) (node (node (lf 84628054144109948558278664) (lf 9298167919530025418806) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 63227757748243) (lf 120953527566348) (lf 63227757748243) (lf 63227757748243)) (lf 7986798679) (lf 3342701)) (node (node (lf 1237135) (lf 1826824) (lf 1237135) (lf 1237135)) (node (lf 53332287234073) (lf 13153894456) (lf 53332287234073) (lf 53332287234073)) (lf 114852675792886373586534460) (lf 12214255632)) (node (node (lf 67624059232307) (lf 122609103093816) (lf 67624059232307) (lf 67624059232307)) (node (lf 139103322218701) (lf 14496366680) (lf 139103322218701) (lf 139103322218701)) (lf 3408145) (lf 112160655638556)))) (node (node (node (node (lf 872488965) (lf 927827290783072284) (lf 872488965) (lf 872488965)) (node (lf 516155) (lf 14966882372) (lf 516155) (lf 516155)) (lf 106390194929471084095537184) (lf 3490079)) (node (node (lf 14161191059) (lf 117661166649416) (lf 14161191059) (lf 14161191059)) (node (lf 99740291179273090748661770) (lf 990900775847247880) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16040943823) (lf 3162451)) (node (node (lf 10537361547) (lf 8043708269816829296716) (lf 10537361547) (lf 10537361547)) (node (lf 51133264076869) (lf 972858890352525332) (lf 51133264076869) (lf 51133264076869)) (lf 113643749955258445950943320) (lf 3375485)) (node (node (lf 352291) (lf 122605478920212) (lf 352291) (lf 352291)) (node (lf 67626206978131) (lf 13153894460) (lf 67626206978131) (lf 67626206978131)) (lf 2056431) (lf 7379400274593406222360))) (node (node (node (lf 40133852274697) (lf 13422362670) (lf 40133852274697) (lf 40133852274697)) (node (lf 1728707) (lf 14093533247) (lf 1728707) (lf 1728707)) (lf 1925351) (lf 3506479)) (node (node (lf 85772108734610) (lf 123159127523406) (lf 85772108734610) (lf 85772108734610)) (node (lf 59929625469003) (lf 344076) (lf 59929625469003) (lf 59929625469003)) (lf 16443662547) (lf 3391835)) (node (node (lf 85837127537679366701088780) (lf 1117015860944044116) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 103367511432038939215151126) (lf 134148203675690) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 8389615675) (lf 1134990677303123992)) (node (node (lf 102816619585683) (lf 12818251818) (lf 102816619585683) (lf 102816619585683)) (node (lf 53332555817037) (lf 115461874925636) (lf 53332555817037) (lf 53332555817037)) (lf 8657838145) (lf 138548666662936))) (node (node (node (lf 42332338626565) (lf 109963377180726) (lf 42332338626565) (lf 42332338626565)) (node (lf 118211393167559) (lf 16375513151) (lf 118211393167559) (lf 118211393167559)) (lf 6912794663) (lf 3350935)) (node (node (lf 14429642899) (lf 138553095848026) (lf 14429642899) (lf 14429642899)) (node (lf 43435743043599) (lf 1098986069003108364) (lf 43435743043599) (lf 43435743043599)) (lf 139104933028083) (lf 3260771)) (node (node (lf 516123) (lf 122607492284424) (lf 516123) (lf 516123)) (node (lf 66526963769431) (lf 111062620389426) (lf 66526963769431) (lf 66526963769431)) (lf 68727732019293) (lf 15033172035)) (node (node (lf 104465887019158) (lf 12818677802) (lf 104465887019158) (lf 104465887019158)) (node (lf 51132995575837) (lf 134153707094086) (lf 51132995575837) (lf 51132995575837)) (lf 3178761) (lf 9150548914451132366872))) (node (node (node (lf 113259295359110) (lf 12483166266) (lf 113259295359110) (lf 113259295359110)) (node (lf 40136939708425) (lf 311304) (lf 40136939708425) (lf 40136939708425)) (lf 16040943819) (lf 3227975)) (node (node (lf 119307817394325) (lf 963882476215304256) (lf 119307817394325) (lf 119307817394325)) (node (lf 120410953375891) (lf 81371108671508) (lf 120410953375891) (lf 120410953375891)) (lf 16712130791) (lf 3441009)) (node (node (lf 8191210140627507527822) (lf 122610311200776) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 123709622509769) (lf 107759387836472) (lf 123709622509769) (lf 123709622509769)) (lf 140754468946164) (lf 13690830864)) (node (node (lf 67623924949035) (lf 1826872) (lf 67623924949035) (lf 67623924949035)) (node (lf 1135030266232520908) (lf 14764834908) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3522833) (lf 119857237147676)))) (node (node (node (node (lf 4630618117) (lf 963856087936303132) (lf 4630618117) (lf 4630618117)) (node (lf 1564855) (lf 107764958167108) (lf 1564855) (lf 1564855)) (lf 123709890961569) (lf 3227943)) (node (node (lf 14161240211) (lf 138551887888456) (lf 14161240211) (lf 14161240211)) (node (lf 113813212455051) (lf 14764703752) (lf 113813212455051) (lf 113813212455051)) (lf 70926084186217) (lf 3375445)) (node (node (lf 14698111123) (lf 8265105227498765598796) (lf 14698111123) (lf 14698111123)) (node (lf 64327403610133) (lf 458790) (lf 64327403610133) (lf 64327403610133)) (lf 136905775554777) (lf 3506557)) (node (node (lf 10847144912192639614982) (lf 122607492284454) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 104576584825608357357895706) (lf 14093533244) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2023647) (lf 100065759117336))) (node (node (node (lf 1812045835) (lf 14362001454) (lf 1812045835) (lf 1812045835)) (node (lf 97926681115941660810297348) (lf 14496235583) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 133056612319426) (lf 3227955)) (node (node (lf 1237015) (lf 14630469716) (lf 1237015) (lf 1237015)) (node (lf 51132458639373) (lf 107756703383564) (lf 51132458639373) (lf 51132458639373)) (lf 16846315731) (lf 3277149)) (node (node (lf 85837127663781805736230924) (lf 9150593984532266614870) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 135804250415303) (lf 13556596778) (lf 135804250415303) (lf 135804250415303)) (lf 16980599027) (lf 376867)) (node (node (lf 133053122240658) (lf 14965768234) (lf 133053122240658) (lf 133053122240658)) (node (lf 68725718605909) (lf 13154222148) (lf 68725718605909) (lf 68725718605909)) (lf 141304157634784) (lf 900803493995544600))) (node (node (node (lf 9887797112474035109892) (lf 123157516910646) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 118210990497927) (lf 1004421478253002834) (lf 118210990497927) (lf 118210990497927)) (lf 66528037642343) (lf 3473729)) (node (node (lf 1253401) (lf 16643981424) (lf 1253401) (lf 1253401)) (node (lf 131405532717199) (lf 111057922768908) (lf 131405532717199) (lf 131405532717199)) (lf 16913441010) (lf 3211625)) (node (node (lf 1319063) (lf 14965768200) (lf 1319063) (lf 1319063)) (node (lf 66526426882073) (lf 11946229810) (lf 66526426882073) (lf 66526426882073)) (lf 68727329366109) (lf 16912449603)) (node (node (lf 35737953558553) (lf 11945893938) (lf 35737953558553) (lf 35737953558553)) (node (lf 105180088500219139439820828) (lf 13556842570) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 3293449) (lf 1134990677303492632))) (node (node (node (lf 1224996691971784716) (lf 13690830912) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 48933166948361) (lf 107756703383560) (lf 48933166948361) (lf 48933166948361)) (lf 68727060930661) (lf 3162443)) (node (node (lf 118757524684948) (lf 7896125307828606435400) (lf 118757524684948) (lf 118757524684948)) (node (lf 1089990970752647314) (lf 7969876226739257507860) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 16577880247) (lf 3539313)) (node (node (lf 6509830173) (lf 105013292728332) (lf 6509830173) (lf 6509830173)) (node (lf 119311441666201) (lf 13556596792) (lf 119311441666201) (lf 119311441666201)) (lf 1056891) (lf 14630469648)) (node (node (lf 138001260109979) (lf 12818677816) (lf 138001260109979) (lf 138001260109979)) (node (lf 1826911) (lf 16375513196) (lf 1826911) (lf 1826911)) (lf 3293461) (lf 138548935098396))))))
set_option maxRecDepth 524288 in
private def p21470 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8746524caf846e32ba668c1891915315e2db8c56992711d4649430189860c0261cc2291871176611585d8982f0fb460b43a988160ea2156c23505590a9e11a82a6854b08d415242e5881e0b92171c40f05c50ba620782e883b3087c0ec41dd843e077217cc23705f1080e10e82028403087410042fb846e0bea136c23304d90d262068348868f10341a34345881a0d120ebc21f03ad076e10f81da84df08cc137426b846609aa133c23304cd09a61198268855308d415442ab846a0aaa17fc23705fd0d062068340868710341a14425881210921d8c40b07610eb620583ac8757102c1d543af88160eba605c2351815108e20484228843102421044278812109a655c237195519ee206867a988b087c6224ccf81e2333636386038e1a180a665c3bf11891ab636686ac8c8f1c343234cc982320512663c66f0e0933162ff8704847f08a411f4cb7843e13ec06881da95ff10042db841695fb2bfc183831f06362bf2588c209196d2bfe588831506222bfa588cb11064e2f0a17ec23705f932de1e68cb68c2319943084cb7831632da661c1130a7a0bb41ce4cc18a8a080a20dc401083532fe2068409071532f61b5836306a21f5265dc21f01a2075a5e2c6c70e171c343854b0196022f241848bc48c5308a401080b10c5208fa17ec4c305f932e608b814485fb028417e4cb7880216dc20b8c59044932d608682ed0735081610e8204996705740b380f8848f0b141234cb182ca05cc07c4caf812e0bfa656c40d08120e3a655c40b081a0be20d9c199036532a60c680f8994f08dc04b82fc994b15141024ca388e6065c6264bd9846e0bf25d6c451005211ac01d8aef8dc6177e36085de8ba301a40d544ab88aa12ac0e88435033e174436d4207843a081a56fc21d0a8a081a56ac11902912b4e222846a8f6b065c02081a4856f0adc5e3827b17590ade140827717b10ac63da82b115a60acc57742b18f6a0adc1588ad495bb0a04222823e959b010415d8c36856f0adc3dacadf15ba0af4566479f8f3e1ed442a81e510c51ed60ef81e311191e7e3da879f03c21e8a650c5950b1614aa64fc5a70ad132760698344986f08b423a8c371925326e15c82b51799326600f8c90992f05740b380fa992b087425a84b90405324e0cb80490349324622482408c4b0b0422484730452065c020801f034a1894120466f8d8219ba317c15d02ce04022ffc6c10bfd18a633886018cae18022a8c437087215422f9c363082d03260c485b30802124c10d806903d61b0c36487250df6184c31787230be61be464781ab00fe020425084a308a6009c020801708e611040d2862d0c521b0438385cd0daa187c0068435033e0324276815b0b1204142978206991f124c10d8069035132362d58222991710042d984189913111c2b08488990f31c42dc85a0990b08cc207840d04dd18ee389863a8207040c5df8c8388962ffa081c44708922f0207fc0ff02be040a180c0a10601074e10c81d2990314b43344c7f8036005c5674c57842a315a63ec01b047931ee1a683590fa106e600a8c1b0372076a491cbb905822b8a17bc2f7124531e632c8c778e4a18ba63ac401083204dc362860b8e36182a639c0d3020119ce25186730d1531c62a0853f087d31be23b849a98cb31b45df8c65176131b663682b505662ba2636cbe105822b6a635c15500fd31a62a183ed0af1319e086839e98cb0aec1598ace98c70fb42bd4c61951a2a8c1608a7298bf317c5df82bf15d1317e15e82c3159d31765728bf705822eea62dc4010316315c20c8c598cc21b2e36686ca98af062c1134c55881608742a785a098a7130c05081be829b12cc21f84f709b9052e0a5815d0299313621a8c4d0911176622b802b04a914b638a85d88a5314b42c6852898a3157c1618488989f00143334c4d8dce1c4c3684c4b88e21212624c23d0912311e33586e98e0e1ba2620c56109a918966208624988b141406e81da8cff19fc620c7130ccd30e62258021064e0902387c315011202ca33dc50501ba0d12311c17f02b6105c30987250d8517f637885fc89171814366870e890f150c1d64429881210a2216c48b085a121a2bec093012205da000c0010af9186e2358c410c3515f600b8ae8848708c4121457b8af6162c2be42e7881e0b9a2e8c5d10c45187631085c78d8219ea000c069188a005c5598017000218742e3862718722ada622c01715cd19ce39286f28b871c4c33f40058b8619ca000c0050002114c0ce4c438ce6310638986dc987f08c41234c3d8e26189261dc6750d0130e6002800308e6068a34ec0d302ed172e2e5869c8dbf171c36f46418b96190233ac5c70ce909161188244986f0a5c2e7862c986b1224619c67f0e261b9a618c5a7094530be38a861c8d0f025405d45cf8b9e1a1a616c7130c3530ae30d87130c9530a631f8c278e0e18a2612c45308d5308e04b80ba9843020c60fc6c9183b1bec2f940db81ae036c00a4c1b81b2035400a4c19819e033400a4c178a86046c1d645d580d20202112c2150449174e24985b3080601a40c484190d861b242ea85d30d6a17cc37c839f00fe0aec2504c1586ca0d8c1a687d69827025425c81be9823057c0b38148981f0634606c0d10201302e08b811b055530262c985910282050c0bb4c0782c205a40a44a9584ea0a0413e8a94980b164c2c581190409) (ReplayFast.packedGroup 6 0x211c03484931ac6128402b80530dfa1bcc37f85f518ee1b5c33185d50356138c22a8227004e072c431819f03ba188405f800d02221732665c18f07e2052456a811b10f223541058ccb17453546112813b19e7183c3304cdb80d601fa3fec88d19b6238c67988ad1aa2236c2dd87fd0f0a0164565820910f215142bb8c95992a13726a8c7850ffa354446f4cf399b6238c3fe88df108e346c46d8cf31119346e2dd83ef1a2315ec2bc853f09b933ce3c2817b0eb61d64688820910f203246798cd099b722343fe878502f6347c33086cb1abe236c32d87030c1e195c2d5820f159601644568d1b19b62e8a6b1c4831ac5360e35286c30835172632085c8822b045408b80149b0303140794d7f85b609e42514d7d896e329a6bdc6b70d1935e637984a09a67046456f4cff9af2304467f8493043616cc0c484010eb61d64668871b19f61b0c0648c7710f2323c2e881f30dae138c0e58d329af31d6c3ac83b307da334446a80c910f2174e089853d0ba5359e2c685950af131f62f586ee98a3237c3c28847111a31440c4875b0eb2334467d80c91acd15ae2da84830a6e082c2b583b3078631f26bbc4fd0b4135d61488d73892a0b626b8c549040a12f625e85a09adf1984365841a8b9f173c30b4d6d803e017a6b5cc77191d35a62a682069acf082c43c4c7d98fa05226b2c54307ca15e26b1c0690926317268fc20f1a3d35461e8805902f633443648c1d1aa201fa6b0c06900fd357e1e985a9083134ee1078d3a8d3b103434e4d5d8b5615ae112856b1ab71c0c32d4d59816a00526abc6930db5355635483389aa70dec6394d5180d2211a1f9c5bb07e5353e01b80808bcb017c23586df0bc935360c58cfa99d733ac2504d4b851e0b626a4c6030be1351e0aa8d2a9a8b307c20d4d4398ee17b26a0c53d05220e7a69fcc1b03b934f603882da9a7705f41e98cfa9a73153c1d84d37815603c269ac4f301960ce2699c1dd10c534c606881da99f3124467c4d2f80d60b6c13d84a29a5b01a4695c2251a0201fa694c4931a0e33bc250460d8c1a01fa693c113073d34960b0816f01f5348e06881dc9987330c20c4c6b98d604ea690c0c701e5347e2d5822487e7063c1f984269a3b063c1f884269a370ecc1f188d5118a043429a839d02720c542b44d1982360eba68bc49105b1345608683c71a2714d41cf4d1199e633ea14fc29f009d343e05581389a1b095c1748d0b8b3a0d1a684c17f0831341e0be8d058b6a0892681c0811a0317d43304cff8792231267ec5b7044933ee2db822518b2106267cc06b05b133de60e808099eb1be42514cf3879a2312678c49104960b6a677c6630dfd33b60c88385085133ae670841a99d318143304ce7821a14d4672c2ed0739338e20c8ce18d961bf266fcc5b0101337634585ec99b70f64462460d983a183266cc5cb0cd9335e29a839c99ab05bc0804cc38ad632d638186c49937334464ccc1f010132463378616991b0b44165829b07f531f608d88d498eb17343614c67801a185a610cc2119a1317e0ad86da98bb01fc2508c5b8bee1bfa21ac6f1086931461e588c49893095c1a34c3780d602025d6c0a109860702580c0110175032610e80c88373087c0dc46238802188a56ec2291891174e1db85d289570654255472f84f62eb2396c17f18e91cae57e8b008e53100c65a45f38b5e17ca392c44718a11c6e10a8c5a8e33317c62e47158806330a389c2bb19351c361608c988e0f006c56e46fb809230da123c235048d174610d85d08d9b085464646c18452324235cc22918f919962018c66836306640d84227842a089a0d4c21b035106960cb81a48347065c0d145d5830e175220cc4010831093e115824e84ab08ac12a41d5843207520cfc195033d06760ca819c8357086c0d54297845a0a5a0d3c21b034d06d60cc81b4844708541114221842a088211ec22904790906114824084a308ac12842538456094a178c22f05e10bd611782f485e708bc179439b88060e6a1cfc403073d0b6620382d88733100c1cc46138cca184a331c6650cc518e633286388c0f199430345f78cca17da0adc6cd02b5183e366860e8d271b3434946578d9a1ae22fac6cd0be9181636686048bd7195c2f545e18cae1782321c6570c850036360800c8bd31b042f446f98df61be2348c6fb0d2118d637d86348d471c3435146a98e1a1aa233ec70d0cf91c0e38d87188d6f1c6c35b46a18e361a82328c71b0ca11b5e39286d68b9b1c942e646b58e4a1ad2352c7250d491a2e392868a8c9f1c9432746458e4a1912378c6f10e051afe37886be8cab1bc432a464d8de2193235ec7070d791a0e38386828ca71c1c32945e78e0e179a359c7150d651b4638986d08b831c4c2e046978e261a5a2c4c72b0b111c9e39785888e471c9c2c446db8e5a162236cc7290b111b5e3918588886b1b5c21a46d58daa10d2369c6d308691b4636884348c331b6c21a46178db210d20adc61702b5185630a815a8c2718640ad45cd8c26056a006c5cd001917262e4800c8b8b171400645c18b820032669c2d1055507ee10b81fa83fb085c0fe439d88060e7219bc405066d0cd620283348673101419c42db880e0b6a14ac22d05290a661168298852708b414944178802105a209c40108251056200841495ff062c57f4cc1843a3302243c40b090d32762068c9c994b)) (q (ReplayFast.packedGroup 6 0x28c45328a5f0622090246ac8d504790ae615c899a872b114c4cb42b99aa228f415c8a49072a0c3452e439585722924516839512ee16442cf840b0a4a24ca4bbc2b9148924764bb891d14c929165278a5d0a1e27da519c453134d28066b882d8936301ac0c48d450101268e22989a292ef1434522491d8a2a28021d4c28112ed0b2622989b085733944524891d1956166416482b9147a0c2c1d442b9857232ac2cc840902ca05b42058a19072a0ea449083cd0292204a48eccab145e28cc508830b057e16642c8840908160b3c48c891b077215e448e4e51859a30fa727c3cb11ad393625c8e4b812a0702724c02b08ae094a723c439190939165e2851c8f8b0dc43e24e43825202f2120c2b5048139061fd812900bd2096204840b104a24d41dd89389c7f16642c885789c7b12e40e04e3b8aa60fea11bc40d081608da71cc40d0816103c1338269086e003c1564e37857e090271ac095017138ce25c84de9c6305fc717cce1083138b604484a718cd38ae2f385da9c5316d424881871c4f33d41134e258b663344670cce1094533d667a865e9ab7356c2b44d51881a102c1804cab896e32aa180c09705f508de11b83009a8f0f6c02c817b0b4e083c6a38d509c472094710c3b91041387e2a78125040d387620083cb099617cc5e2851a88d322342344e1b84fa111461d4e19836a30a43da43a985d60ecc1d48395057224622e4c5c903690676229802703390a5e0218471052d3106228827b0052094a382cc41025e1c142ff870e9c2f114c6ca4e1588a209ec235429785760a5a709c2c1047936b62828dac986b010c23882bb186a0a5a090c1210401276e25b89cd874232ba111c5b10446190c28d49c1838e27fa4dec2b308e212224c9c0e90075002e00581b492ff0a0401d46438cc61c4230cc1b50c861862380c5b10a361c443318226838716c4113419b857a1b02059ce11132a36347088993043e08740de81bb130e25fc252808513b6070c2cd85930aee066c4e089cd016626f20cdc473033615844c4419b9352065410f8849111e21943af819b03c21b4438084d081670c9c010821d0ac2310443d888f0e0a08240594a1f81ce287a708c21d043e37ba6c6c21d043e363250fc2810c51276e4ed84430896287a4edc21d043e276c2228def14d5276e0d689da9c1f11cc244820d1925310618a84a718813836013803a8e4b11cc3924c3b8a2a11aa058c0eb0161283e61d829692c3258413d8a0e9c173794704c62d0bd2379a5ecc4b717b1185e2e386169c0f006c33886690bc21b7c01d81e315a5259613a828112c9381634886aa9c07023c2e0448b891603c2700c3a105f137fe014803a9bfb143c0294a21802202e24edc21d043e28846f789da9bf7010402d48df91be11aa6fcc4730da102ce2ff80b29bef08246a64df599e604e26f9c0ed0075093e228824e9be3010c02f44d9896e13620e1c21d043e028426181c2998b039c39744d3816233142694def897206f26f6c20910f537ae63e805e9bd315840f6887a9bcf010402f4de583da1ed623987b49bc71fac3f4820b0ffd378613d8451005209526efc27508a22b4a6eec33b194d376e04b80b89bb3215c3d281df10f9375e01b876e9bab12dc6574dd3892612826d9c35f1b65374610b85370dad373e43e820b10d134ae2da81871a5537363318726897b130425e413b80b205ec09d4dcb89ce0d6c28b4dc98926128a6e3c0711ae5371602582ca9b2306240358d910835370e092854f075937062de8db88ad706442dd856a9a0334041134dbf821636f629b81fa9b770fbc2dd85789b73063c2124db78312336a6dac189083536ce06384e7066d36c637c8588996b32d42b74daf878e0f0449c41d583c6031427481d48f8b0d7c1b5892a8f7f1efc3e783610f8936b606e834897cb139c28d4bb385621c4c5d982c117c9026e04f809b02ed36ae1b7836512191efe1b683630f7d327e29a83bf193d36a610e811902ed369e08c82069b0300dc6c0429f80e60a7a6c2c0cb1b0936960fe82250ca2196a6d1c4531b4322b411e4cfd831633f2693c53d1a4d367e08c8ca49b3b12e426e4d9b830e323c2da8c770cb2089a6ccc17b0b4e01646b14d798dae35e2635c17b0bea183c6354d97983e01fa63ac40106b2031c63a841a9b2b009c0cf4d93806e03ca6afc17f1abd36261e58d8881ab03540eb4d9185b2363e34886c89b1b02540dd4d8b81ba0d1a6c4cc9f196a33426c3c0d3068d330e2d48cc29b0b13cc0e942a18542048c1d74d7f892217b42fa868b0dfa35fa67fc29b19fd35566aa868e9ae3184c34a4cff8b16163c1d7816905cd23ce29b853511e5332e013845318cd3146086839c91c705a41d748df8dbe1b4a2e7c2db05b211442e7829891b7043c0fd48d58bd619c2462c1a5004e003431648ad88d6223636f866890f3166c2bc4863843a35c2423c6030cba089a3fec25b05c91e1608d83e702911d6e21d84dc8eb31aa4363456b87de109a029c05311bd0e7e0c6814880a71ff43c28053073e22b41f988db111a33fc423439f87e6236c1fa857b059a0a3c46284dd0a7e12e425b85790b22301460b88df10f2235429e8113076a0e7c66884558d6e1b12029c8e311be22343c281870ffa314446d818f199622b42b5887915aa0f9c46a85350806120c44685ab0f0a061c10a875b0eb2) (q (ReplayFast.packedGroup 6 0x26fe1e08ce68e530f0439445f3880217ca06cc0d903b926ee1068dbe936b15146dd49b382fa347a3c2c18f0f0926be0c88d528e1b08a4386470784521c1a4d6c40b182d269e2288453164d255e2228956934b0e8415549a38afa02ea4d0c5051b15267e1b18e1c933b13a40e9498f8832363c16d49818b66120c65a8d5e92d3046c1d64967831e108a4afc02f04d1254e23b82ac929300b40bb493392a624cc4a4827b177924ce4998a8c92a7254c4998a8a92a725245d5494f97ae09d45fe4949850209dc5e94933954209d45494925897a0702479c18301e11a6e35e869a911b0d941e68b14909f1fac44187d781561e8a38dc2090ff11bc610487f48cd330543ed8c1506a624fa314c49100d6198432f85f50d261be46978080892f125c21f462587c60a6c67f842702ba05841d7859705cd18660348d9719a118462db871a8aeb01ac24882da89b701341d382aa899f16e4291444d876e3342215c4911c49103e1a6871508aa10521cac4a903650cc62d781851b0636ca11bce23104503f6198890681d71644204840d0b3e32c426740b181120c24058402388a603ac011898081d705cc0b28237014a03f422989af134203ac2cf85910a56145420487db081a1f5c1a687ce846f114c22889a1085610242068395046e253c24280a5196226b41c684db01120c4c50f439588a626842ad8395081e1144514440f88a610ac226840d0816103c1338c85133e253c13882870022021c07389a30c520c4c17d89ac8ab7029424244db93460a1c51444cf8a4a0e3a242c023131d0ffe1438244872f062461042c9832e11046fc42b9811e12c430c40238046266a0d1c3c700b70f4c498402394aa0ae41cb8a171396293c52a8441003e0b0415c83970346008c13e823d0cd61ba433885eb0cce30f411482c906960ecc2c883ff0b3e102c0cb804108e6133c2ba87b500b62b746f384850da2148c10b81eb11e6042c106817b093a127c22781390c221c9a164c0231aa2110425282c9003e0b0413e823d0cce30f451e84a70962136c4f589d9012a1ed40f581c08047354401182c90c4a156c4e74625894e12c426d855b13b1136e2cc816d099e081c4b442c99aa216640b68a19094e12c451189dd040e3932011ca170882007c160855b13a20b242838cad09b6037c11e8953137619c428785e113b237fc01d84dd138a008c72344cf8582007c22084cf047a0a04499455b8582007c2208a2f099f11cc02082c1003e257a164c2c1003e110416489d9126626741408da28753223456942c99aa2273c11483110e1a19b437884cf0ac226fa0d1c397149e11040d182c913a6270c1148d51139e0c2c386866d0cd21bc436f855b094e0ea22adca4f109e2b4c6ef82711c7227121d4c55f099d0b261cb8a17149e0e5c6a883a9109e11cc2208229003e0b04164855b094a2494531830b096218944f581eb1c95249671f84de909f293c205840f089a114c22889b31c7e137c21d82ad001e32144d2455b8582007c1148473032e1b543688c4d0bce199c6f383d90e190b260cb8a4f0816103c1648a671c7e137c252843b0daa0ab42f38013134d0ea6239819708820ea4114884f0592298418884a719221c321d4c473032e110450c89a30ab628720d1c397149e11042838d510752068c4e18a1913462874511819708e6156e11782c30abe129c62641a3851e136c0d189d90a1e26ea1d4ce3f09c1068e160801f124a068c1d444db84e209d41408e3912cd068e23980410582007c220840907fe102c2078add0aea08f42ad855709ca199c338866b187a17ac37487b50346379c6fd8485042e0f1c1e98069093a249c6ab8d728753299c1d484da924b0b0400f8d51109e29841d484a70ae9213e11483210e4a311c38644db88e6141c2208add0aea154c25284da8aeb11cc0cb8441045208f4333866b0da21ba422f8484872f26d42cc8591048e15d461f82af048e3544527828f14ba110420483ff0816103c4e5819708e6252451e8a49045e129c186855f109e249449c8935189a24ec2498dc70b660e5c2278d5693cb005c39749b582e60594205840f187e0b141228e3f09be138421d82ad002602e41c48100934f379c09480ba92d339344da495f8812102c4f7495785021ae215cc99b14aa269c49982b912d124ce6a8859902da081c4a9897312be3934508895685730ae44cd8a5508e2010c6a889e5134e258c1608a45149e1104204840b126627be338866b0bd61ba402f8489025238ea4d3c2b9133627945228a551aa2293c2cc816d134e08b415d89ef143228245018207138639344ee8a11811e12c40f68e189413293c4d184411446129c5018a09138527be52782b914aa0aec2388043148a1104204840b05021ae456e86710aa617ac72049a7888228cc50882c105021ae433886690bc21b7c4f78ad30a0e14545188cad01be38344d34a098ac2328a4f2ca4514aa293c4b78a2d187e0abc220804308e2279424486ed0bbe17a402f8129048a09c405e80df1c1a26aa4f2cc3f055e1024205855307f604a4504856114ba137c25c89cb1c162792522c01712dd28d61408e06945f08f4140896e926729144998a2f062228d2499ca4f0b22167c2928932948b09045164933856a291411e893304e232fa522c2b504fa08f24cbce4300bd25de0c585b7044e316457f49339436) (ReplayFast.packedGroup 6 0x133a6ddc4f9068d36c62de8383084136ae1338cff192f116c2d04147992e051a4e8c35b13a134461c28422884b16f41c38424999f061c677453d831e0fc429e84229423124c3df453d870e0fc429e85bb1a2114f61f8818f15aa284429e45a3830e089229ec38700a60e14470889f0f0a063c21385a306f6119c447887b1092233c46b82150926372420284e70a7a36c2508c3f1031e2b541c2837b070e13846d58ccf1b76063c21385a31b7e20d44428883099628426dfc467031e109c2d182151b7e20f445e886f0926372420284e70a6e36c26dfc4cb17522fe410583bf0f0a21ca6ddc3f1031e2b54461888b10ee132c1058ba8999f0fc40c78ad5084e168c44e8dcf199e20da6d5c38700a5333e6d58869112e124c66786589423119c2498a111b9536be0c385b50c5208926d5c87d0eea061c68247bf8b5a1efa4e8c4910b5a119c25186f70dfa1aa44e84da59a0201fa4e8c69313a1368e25b82f89a7b0fc44b34a119422128a3e1c479054919462d687c28c63150c3bf414f8b6a124c0a781a902a205546d2414f8c6231dc328865903fa053c6824c9183220e1c593c5bd0851297646188830ef638a44584a018b6638c2486c15505b108ce119890c922b2dbc13e8b868e0b007438248f98b5e23e22e2c1e30b89244624a8d3c921f150c59345058a0a2972485c4071401241e483890b122a0d34488490d88b210fa3e7cb890f932b041608b6e8f8b061464846698cd21f143e789368f8b1f143e4490b920e0d8c4874907921624341ab8906975711dc15242799b462eac13c8bbc9b4709cc13e8bd296271cac57e831d060a2c4a35ec3dd0d7a19aa498c3c507a224c2568c31515a123b606280c711d9338e2d98ce30941319e6338d7499df319c6824abf94de0a0455f4c6799de35ba015c02b18cd135625384d4921f0d444874d8b87220e2c06983489b0f16cc7174d8396de2a0c1408b869b032a245d28281172d31be16e8c6e89a3306408044c3894e1342050c4c3014133d62da8cf51a0d35ee1bf8c7292330eec48c448b83c6122a3edc18303ca35d204dc09b05f51f0e533846719c11efe23384a28e131efc38487c30f9a0d9c3ed4d758b6a089a6b7c5b50941315e6b78c5699d716cc675488d8156223262cc18b0b6e106c62c8cfc8f9f24b41ac87ce9ae733bc6824cbd8f8a32f43e4c7c90f992ed629a810d078e0e72532c45914c92ece1e784188e27059c0b7804f18310ac61588bb30e260b0c15f8bb49ae300ac0cf4d618b2e163c1fa85789a1f0f6468746018c021b9247cc5b111f121360358069109914365c3850d17152fbe5c18bf30a1e2fba6abc18b0835355638185668143028417f4d5380a61dcc0f287609aa307844184d418ee6014c0f0876e946728cc2144d2f8f0e083c3b44d2d831e10a2384c0df0f7e1c241b9836b1215096e12d803091f3169447c4d29812e02da690c45904dd330e2418cc29a3f28c44454ccf880a333a68cca9d17720a045f74cff88b2099a159cb05161a0acc57d48e9818e03144744cfb81b206e2673c1e50f492f6e470820f0ff52f2e3f1820f109128c63fd820910ed28be5ed827717952746273824b145e0ce24cec3130e0d1f261ab87c88e13274449b836912291a3e00980b68c93132c3f9464583ca0dac5184605821a056a2f9c3bb021a188a192c6ad0cc103c64ce86490c8a1b2c30287090be603c4192851a850b060401b82848cfb1a4c33042858496031c1b48d3d0d1e180c33e86a901de0a1418983348d9b092c20d8d8f1a79190e0be820f0d9a190c656449b887210ec24d4a318156060c10783d90d9a197433086030c1e28c2245c0c509d2122a667c4e71ba133361bc89a08573066415c499f830a267a518ca3101e132fe6e88537041a32d638b8568996310144df85350d6e1c8a24bc499092d32b62d284cb0a35328e1e680ab082a324666680ee990b163c2ce83890a5528761b280c706622f9418a8a1c990314f4089839c98eb12dc26e4c21899615a2547c347151e0d024e5c9cb1af6273a60bc0ab0fc52a5603880cb1529305626587aa952b092c2798a9496830bac6d6413d815604f2593c3ed1a31122e245851a962b032c19b4aff8ff602ac4614add95ce143c5754aa794e62b9c1408ace952b355416d4a9385da0cda547c0d705fd253e4a78bc08b8b03144ce452d8a5a1712545c4e70671299e2d9841a945f056416d42b7856e28ba522ca451545299612b849a94c7155436b4a61824a047417f4a5d81ba077252ac3790a5529261888b40948b2efc13b8bd49467057c1a3413f8d6e196a09ec13d029e04fa518c153027101762d7805c945f2a9c54a8a8e8f7f27443df4a2d89d2031462f45d98b5e06141b8841a8b8f18842e385d894530aec16c4a2386be348250fc37b1b0d2876667841a9433092c19c4061812a06fa02ec36d1c8a106a001c0610006017250bc01b00721ae664086b894231c2c37b446988d208f2504c7090a350ae611782b8887b061463a41b9887a06e2501c44915b9103e1da840e933f16944cf4705888e1c124f7c1811b0127ae2da8d2893bb061c6964669997a19a230cc1890c310cc61ab83308483007c12049d988a6386a4dec01f1c6d259622489bc92c325944b049d3877636ba4e8c3711b55273e0388d749397044c6a049c5830e35824e1c18919f5)))) (q (q (ReplayFast.packedGroup 6 0x16d40c3862913653b7e0c38d749d9f061c7674d5b8416168a38ac4f30e292e362d88d008adf06141b2841a8adb15bc2bf856c9433092c34586a505b6161c50c4b1b81561fba589c51f0a42168257ec32306262e32395c4f708b90ade57e872b16262c6a110c5ab1ab6088213cc279056d00ae22b802a9dbb11cc76dc01b1405250e1e083d9079a250a76cc20d111d3b5e5658ba302622be276ac8c7041e1fca713c5b51c4d3b4e3148d7499d300dc6804b6d830633a44794a8584f62db2540ca8104ea2a125bdc27705022dea6a1c5d51a861742768c5bd070614aa22ac4fb03b903c60c285af09d203140784231846211523a7c01b0d71115622a874e9cd70ddc5f94a978a6614c43694153866e054c66b499f89d2078c4cf4715952e39ac38a4c4384120892296c52d00752aa60c18d74952f0bb458a423598863852118c231046a0b2a548ca91152e09d45544d1383123262366c4950d99243634986570522243468941118222335a6aacd550d893b3e2488cee836b12c40da4ecd8b6a128a765c1910b7610a26facdf50b453b2602c8618827305f408681389d8f14d42d58568985313ec0ec463d838e395431e8c2f180106d604781ed036a30a46494eaf8232080217ac40508060bd20f3c219042a079a6f6ceaf1bd92f9e5f38313160d35c651a89568d731ae401d4c0188ae35c258dcb1b06263002762c5251d8716542bb4ec1876e272a589c34b16253afe0348d97831201fa4dfc1891b2e106222ac231046a319220bc3d302fe16a41a689bf08aa105a75ec18919c53aee2488cea9d73034c1a1465186da1942212c19108493ade1c18e98872f01641cb4eb58322109a5d7c27b175d135622584d4996b14d44df85a509961ad465a4eb3897e0be2758c48319c536a60c68da89d5f083c6f14ded9bda378a756cbb917e60c9c5834821876e0f441e488209d5701341564ea9896e137a57fcaff0f653a9e27d8ea58b7214aa696c5bd1a593a8e43087b303be222a74ec0d71d393a862ce858f0a5539d673a8ae69d3f09bc21b82ac9d3b13e41a24e9b832210a2234c44508a611a274cc5bb07de1082005c1ed001606921cec0d309f20e041a2439b85da0e741cd8455082533c6035835519e2363c6da4e9782fe0eec20c4e95818a2152702c4e706be031c248806b05b2381419b4e9385d632720d9c4a903650ea614083a912ad3a461d080a09c1338243da4c3b88a630ea6f9c0271be50bbe014822f000a17041778de09d1f0b047448b509d1b2bbc2354e8b88f20e941554e89855e30fa743c4b707420bfa619c38901fd1816035817d042a101c6ba8e290cc218146194c0d83223032742c4fb1a4530ce32f86f90cc21a4c2fa85b5030e381c248806b08820b6403f847100a212246198e509aef077c6334d4b8876137a4dec321137915263308693092201ac6a582cc89a710346bb4151894e022426940839b3e08142a484de80fb01f40a880829b7f16b432e865f0e161be46df851c9d07086406286128d43105c19686a10d8934ae0358d2a9d0310e426f4e7f89f614aa73ec36f083533862498b778b6633846da43a387460be257bcaf706262dda73bce7715d539ee4518e2f115d39e602981e50f4d211e0c188469cab023c72a4e7797820b045ff4e75977a0b045fd4c838892320a739c38501fd39c600e812f00bd1d960c181870ec92a5624a8a949cdf11cc24441b388a6071c23586dd185a18ec0cf80090365331e0cb80410b8100ae0ca802a89ab0c441208cc709a91c561df871498a30f04628458189f20d021cec5810afe0bb419b839d1cd71adc35341239cd6108c210815d0b7a13640914e6d896e3272735c5bb07ca1082091c3ad0b16108208fc123023d39a60698e67831a03ea321c1e10c85399625a84b712d13986092854b05fa3982731c1251cc3153c1024e5f8e42198c1124c498b1e1634624411f823e005269cc2e305ca16740b7834891c70b8c172859711c5152e0928d388a8f151c2a5843e9cbb1afc1ef4e5b8b7a108272cc01f052a19fc11e4cd9880e100c2028401127a095c49349138b761082008c011016d1a6e201840107d60fc44894295880e100c14a43dd8806100472c42f18806101425382f0861b100c20284a7061a0f7434d82f087bb100c200855f061a0f72360c403080a0c442538cd90d8139662af83dc99b3336417846b1880a1004074830906ea0bcc34b86b08527101c20184710525093e2038405049d0a56021829485e7100c202808905e5094601482509caf12c417a410f987a01140d2810f0b81395625881b29ca70fd42bd4e5188e20a6251ac453004e199c51a8c2d1b29391e24883cd140139161c08dba8eb3299c3ac83389c87135c24b4e41843e13ec2d04e398a020d1a71bc4bd037938c644f88951c5f132c02944bb897e12ec2d049fd89fa168425f8348896712d425985a093f727f44fd817698af16dc62b4e238b0e147262bc18b18ad38762da85d518b6372270dc22702b219743018d9293df061c0ef884713dd383624985d09c0f12442504d01830e34026fdc4e706be1472624c257189205bc1744d019a0202026fcc0c709ce16c4113865d0c061aa438588f31b660c5428d4a8b818e0d7c5454d938302364a674cce91ae914fe2a1853f0b2a0df4547825d18e136d62d98db49b7f161c25144cf89ae) (q (ReplayFast.packedGroup 6 0x2bb641a8867110e2224760888095bb22243d881df10bd24de04e817686b70d6c49b471b91121c6c43a4ac59db2219a084c36106da042255fc7ed10fa083c44f40db81b60cec0184ab18b52355420c4a9f953e2eec1408bf4955f13e475244d389a60672555c04d054d246e2b08aa48f9b165c2bc459982f216621d7cba715960b045cb425f8a8e27da12ec25d04be0eba383c207023a1c1c10147cb8f961f341dc87d08347068c05b4821901e248448d83c11029203e410880e94bf0f141dd8902897712ec71c843e949f0e041c48cfe905b0ed4416402f805e034c1374a3d886e09ba015c22b005528d64818d4d11e9286e01881148a3b16b428e49fd982e1e624fdcb6f0a1e2f024fcc0990e0d27de010826c8c87004c03b450189d2190a1a0cc530681134e2698501087d1dbe3b9876103be1dba3b1c1850ec527a6287823493b32ffc2878bfa93570c4c1938aec93472aac5588311155d267628184ff087d0ebe118811f075d11e623c819c8f8b1f1473e4975831a05124b9c0f501ee05da4b7cadd1581258e55f8ac48367143c22181b292b716542c585249293063434e492d97362a2413b8b96924b103421f478f822a05da3c5c77b0ec202ac3b447898f121e3c0f0878a923b07840294863823e0eb22b1c5650ac62ffa383c355037d0ab623c82ac8c9b2e145b385651711149e08e801489eb149c27a81be82e70f640b9456d89960f642b645df805209ec2ef4601888630922efc0e7003200ea2d0c0130171167e6be84b706fa137206bc345193a035c05c459986d634da2c8c4f906fa14aa010c0211291151e01085468afb0084589455b804238da25ec0211b51026e010809a897700844fe44b380422492242c0210975103601084b2881700846d54409804239021cfc02113450d5601084bc847f008443141e78042321a0d1c0210af9067601085a082ef00840bb417582360fb41cf41738b4a30820a3c18d028d05b6010894904d505961b288ca82130d5449640eb86c60d4446540b191820d5c45e40218ab600842c8859f149e1494075891d00a5008e3d8834d0f59008652789f702ca05cc2ad80f9090a0084084896f195628f44d5848501ce3bd400c803b0bae30b470b81c70bba17f40588023088216644f44109881210341388245071a102a011c089045e039c4d58ef50032065401181a3081200ec2eb85dd0bc230b42e085fd0c9a1b9470b819d00da02bc0f3846b0392078408485130c461eea010c16502e603e44d58023195610242068021088a05b44b9860106260e341c78271047d05b6222802102ca05cc07c80230812103477a828112c605b41c7850715a61b8c2ef866f00761c1c073831313f105b60ba817302ca05b44fd8a5f146a2672300c02112b625cc4ba89d90c0202c2164c4a70591266e21c84dc915b22141258880847f141c456823e92c7293c141834b1dea008c0b98409081a05944cd80fb132632f474645998b3e05cc0ee859902da12e410381bc904b30f43da440b94360a0c4b141a383460ecc71f41a39cf2102c0d188248817102420589431c420ed41df882e9c43102c2048943105a0f2c41541a39cf2102420581a31c42208a0d1c4090816068a1adc35b125539e61d9816502da052248cc6c9183a365a409ce7910fd203e40783cd1231203e40983b5101d3bd601389aa9de7087420485bb0a8a151a778c3f11b812c562798b149ddf367404a8c131d0a02e211ac2351bc10d061a080d70685142632f86f90b4e124c69d8dd30a12128a776c5a70906374a775c05913b93ba62f18de69d9301a464d45e5831201a42d9840109261a5434586390bee1b0c3798c8f0356020403f8db50832374c2518027002e0b0c23984410506122437386ed187a30b42ef85e90f6a385c01d8de702163a0a2abc3d11d91142623f84930312337c03485b30802086c33086590d9617d463b8db50832020403f8c8f0356155c00b82830082114c36b85090bc9252601789489a1316cc6844dc3824a153c6e182fd04093b9e0c68cb302893b9603a801481e705640794eb1896e29846524c9b8312326a1a0c341134213f40df46178c2e094a721c83510fa220442a8a95110938ae040807f0052005c021803b1c56017a66fc3cf1d61325e0c0803719be1efa2e3c5c71801264e00c89928a8f116464b42318462151a08fc231023d045611881148a7f08c429f4d3f846234fa6e5c2311c85134611884d08e2708c438944978462125a6acc2311ab1321e1188c86829b08c40a64c71846231c260dc231183530661188c1881b708c406d40158462005221fc231087d34460c88d10921b119c6e5471f8786124424185a70a6a243438f85669dc70e3c1454ca386ca328a6b1c5a71ac5356e2d58d5a9d9b124c7664e7d830a39f272cc2b51cb1355e2db8d56874712fc1d149bd870a3032225c44b13791d960c58764899f13d42674a2d843228b250ec1851439328e0bc8ca29a1f05e46874cfb89fe33ea366c3550d9926061e78980837313fc0dc493187ae24c212dc07504b5302e1578149181630fc1584e4598ee17426b2c1e506e2315a63cc5bb1ac912ae67e8c79035507f62498cee83f7063c1f884aa834307ec0d081fc895716f421341f7803e379a0d0c1a1095507460698e44839f07dc0e781d118bd3b860358d009da7061c2da8ed28c53) (ReplayFast.packedGroup 6 0x1aa435b86d902ae335a6b6c06b030207943ed8a2998ce19842fa8693145201fa519c2570b1e16741bb8a3298df11cc0d248d5803e23546b649079ae63b323e6c1df10b10d6e2c787cc869f0f9c6dc410986b6241c084834e952b0fd40a5413782f6016409b48e9896231323e0c1850f191ee642c88a1114a2a5441c405d8b0e017222cc45918dd06160c2818b0f45032e47487c101961ee277ec453033d3bee45489f91df3353443f4ef7913e227424188909db3163c2cb85769b7f0d9c2804c478a523a9426f4c398a8e09b25e2cbc50a392dce0218e50946b11cc51a4af5972e2e945448b231ae22d9a555cb7315fa2bd252fc5051d0a0e2a43cc59310f128d62238489188e30e248ec91d10c10e9e1d38aaa900b28d44028a5f120128f60078a3c94c7222c30888d89343119c6df47bb8b3615da3b2c49d14c51d8e3b287628f1b1d943dd81810f191eee3b287630f7517ee33a85fa868326841a04d3590be34d44654ed790ca34d4467476383121d8a5b8c30f16e132960b38ca49a6f071c429452787121382288c5111111048610081210a4d295676b805289ab02e46ed84d493f327e446088dd07aa22a24fcc9f911460f2c45749f987920f3c46343b9877234dc46e83bf11a103c61b180f08ffb07944fc407580ea1ff2417c41111f120b62de8a548343160c0d041cf842e073a30bc22b0c2d1f161b787c487370d341cd4237846e20b44174d09819234221dcc3b9118113f627e8cae836b2ccc5bf8b67170206d45a54ae5822a0522099c13315c91356048834880c3025403081ff037506f65c08b8b16fe2dbc26a8ac0813b06fc0de809d15bd32761bf8c9c897b392c03080d10979180628786009c6f3b640294d19915e21fc105886a97df38dc41a8d19111114460c487728a1b2fbc288850c872f0f441cb45118a2214545fe4ef593f62ef208ec1bf023a06f2772c0590fe538867108c449db320d40f287989daf1fac0f287949d83222c0f287b29a5b0e0c6964c5d82f6016462e4eb3958a2e8a24cc25909320b8a027c117009d3a3641a87730aae222a172c2e705ca12641364e7f892e0b9a438caf906122e7a099c1331dad1bc643886f1110939e61e586a0876313f406b411f823e0ec20a2c18f028910a60b084289cdb2bec585828114e901de0168076826704cc09a8aac92332464209451b8b5e146a321cb01073e190c05d4e4f831e0fc456a4d1997d2222a576caed10fd208623c84dc901f21a443e82090fd90ef640783bd104109fe68c827f04fa0a0c546427f977a09fc5504de3849215d2562cded158a378a720c4930db538fe16e828891f323e42d485b3128d01ce0398ee49c732ff45e08281154938de62b88d907ae210a49fca61069a2214438820b119d0d3e1b3834f127d05de5098a4104fe09f44bc40fb81f6050e0a1814102ed38865bd867a9bf331145bd8dac8443082c1104df5977a2fac1888bfc9b9f08a41178bb69b571eac4418d65118107fe2608da6813305dc0ff809881d70cec0754da9892620d26bbc5431d650c961928a8a8773231c1dc88be9a6f0ed472748239a6e229c1da88a89043203c4118820980306346004d698f421edc10587a294c32f7444444bf9c3e02841018201097e29821ebc49318cd0ef641083bd07ae20aa417c82f077e20aa69bc3c9077a23425bdcb7b014130060a58ad51c9505c6030817101f50d6e1ad890696f7387c5d64ad780b201f230ec61d18010d6e084835a95a3014c3d481e511010ec611883b093570e2414646b98036009c35c49a3934626ac5688ad6901b284c4b582811495200640081e11019286e50d81489693014c44481e110bd216e029888303c2216a0b6c02102ee05b40398014933b26746914a8183c22162524cb3b14922d224bbc3cd12ed215e029885703c221f211fc23f1a6d295627c8a548f8f1f1c5bd8a809aab2a941888a9a9a5f2fb41898b0c9437301c50d4ce789ee3552131c25904c60e3264cc0370312326473e4b7592ba25f42b0897a950b21f4673805294ff34bc3b947c796ea2a1453f479b80960aaa269c053111207943d844858f8e24443cd40eb890a0be2058c05301d602c225dc0d309a612ec2ce8e6d046535761e68d4c816302c4029495f8a0a099c4af845b03b9355627c826c8aa30e942a84d379ad210fa685c99d03b12e462228449172131ee029837106d623025f4c49319d5026604c81c0905b250c1e5882c97bb21d410588dc9263373c44f48239262208a5aec37d1b752d165f48b4517ba06d45ae493990fe1fbc10788ae925f24e463d892e853b096414e843e892b059c24a4cff8a5213e42c08ea51d5124de11883ac8133026449b4cd58b7a16ec2704cbd8b7a39fa1acc8d90f660d64466447788ee0a92156c5710a860ab41674cb58b72149224dc4df08f3126c206447788ee11e2655c1e500a505961a981648977342c25d4c87930e0b044ff4c258b0a3572572cba315ca04bc584416382c60512610c49705d112560af8144850b12541424c1b82c23352078c1e301e1305e0c18c1a93f3060c60b417182e227e2486c5ad121910ce0bd8df487370ed41cd4151862a0542041c11901050bbe21982ee9837124c6bb410f832e043a60bc3511bf128762d78a1c97eb0f0465a492392462fc208ec11d040d2eee46e8889041e1fe2589cc1b03b5))) (q (ReplayFast.packedGroup 6 0x353a04ec09d198121760c3849100d628a476f405d8ca2119c02e478f816606343c74853825202f44238e7b09c22c3a423c7a70156228a406ccc71dd106de0db8b12893702cc24d47cd838a34c442d459b979620d214ec29d1cfd0c6e18d831d161d15de0598bbf151a31fc59d8b6f164a2ef45cb84410cd22ee4777803f0bd22d440ec85768b271a1c6008e348a771edc10787948a371f9c42a820f10c913a61f18d1088eb3354213421f843639020fbc4530a7502ce0fb82450165087642388f2809311d402441f7931625ac00b80b3135229444f98a4b140a271c220866914820a1c512821d1d1207da10ec9a908a609c4300846b14b2141c7088c7513c218f451c417789d2146a0b1c4451b4102ce52580b3142638444d4821d043e058c4c48985130615dc4c34163888a058c0bb85930f9a25622c9c9a9043a087c6b8895112ba25542bbc1ed1a6d05de4d4897b1ae227fa0b1c21d043e0b0450689d713ce058c0f6885282c726a44e089e68167058c0598a13135226444c2899512960a040d9898682c7284c00f8c830b26166c2bb8229135206540b182c1101a25e44a8897d16ea114c2398a35140631344a6817712c212942538ddd12e12036160801f043a1f344ea8a6b141615846b6812915891f36160801f1352255c6b8866b13da06e44db41639906164c2cd8577135208745348a6d12f628344eb828100822b14094816311aa36344f381b3190d1f2604380ae8ec70cec5ec4707804e331a359c2bb0d650126116804919951ace2388043191231f4738467b959e04bc5cb43758d660dd2005c561088e11cc73786e7187a18ec254800a8357124c0d5463f98e215e22e9c04b00e60aa2139ce9d0cf606fa07ec27301f911f6073879481b7003c06d43c1845e18fa1dbc3c119c902662cd809883eb11343618c77191e0edc30c86c90df216cc6e985d30f6a309c23e8493094611042e8819508a6189c61780691936385c10d84010d961b6c276868b139e2b3435a8399045e1b520e7c1f5039d1bb61608d2e8983087438340998982026230ec61d1c9119961f38dc28c1301ac0868291026e182434586b505b216143324343831a2b92135c3450686116c1354671831235143c6448b83be2db2234c027003611244ab828108a6199c2348a170e9e0ea4616849f0302122c70b4669850630ec5778df28ca7165c4b489528c7f0664701461b85022a6a2f4c4f50401167e6b3835b03cd00fe2c685950b3a00fa29dc61b1c2d06be29d81af11b51496029886503c2223a27ac21d02ba05a408c839e890b3be4454446d858a349221fc2bb1896010c6f5442d982613d21c7c18d19923abc742806085f723b45b642f996ce2e942878ba884c716d410a81e109d2373476f425990fe1fbc104886a8373010461385e7037107de02086dd0dc61b8461e85e903731ba43da805f041a39ba03dcde503da00f631586550425000e26780d500061f2401e403f833a15f43ad814c807b03545c4400381aa2e2406a84cf16de000c06a8b86800703545c884cf0aa6000c53789631dba2ad2001c5530252007c001848914061bb414085e903ee29e2001c553025210bc239846d08de29e4140895711aa19c43358007007a00fc2f586e9000610b403d849f12ae199c616828113720ea43a78b1d145a385a08ec5a11971035606a879f0b723b1406a879f0b7206e42a0857907ea096406a879f09ae06e42a0811d1b3e16e42bc83b318d20fcc2678add0ec63a8c64586c30d6a098c1478c6484c7098c4338d27110d098e1318d2710a6077c3d0426390ba077c3d7425990fe1f343d341b9837215c426782d107e603543cf84d7037215c42cb814d1d4a10fc75184cf08ba2b743b1834b0492098c53386c30d161c6443f87cd090906e606a879f09ae10fc2dc8c69099e15e41fa81b91bb224cc406854683730a2412c8547054a26a45098a4b12d631946b840d587e603540dc8505071d0ade6088454837316e427d852508aa30a4777849481ab3a9c1f980d51c4219a206ac2b7037207145f380b91c6a035215bce21056e0be417d801319f50ade1f68c631cca13720dcc4cf178e06e46fe8c75179106e626781c5025206e20e2c7ab00a6079444141b9973207142a982b71442168471a81b9162613746dd42b797860adc26e859f09722d4a2cfce550c7e194c10981ed1679133e2678a95187d133e7618c3f07ea304443c8d67048a35841f984cf0b3e0a1c1a4845d1436079c0c68ee2899f30fc1fa8c11099e063408044cf9d8630fc1fa8c07181230446b382451bb626b41a285a114420fd416682af07e604a41458e9f053a133c3348ae317e22e845ad8a9d002e382c5a14c09897212f471a47bb8af6050c60487ba9d87394c61f4d2585c60b9c1438d249c37112446a478d80fe365c3c64dbb8b1a3b0a0b5c88910ce1444443840f1109058e0b581628f731ee44484925933624926b6cde718fa39ba519c4911ad90b2611782c885d328cc1744ce5821a33926dcc2910bda1a2c67c4d7393423b7a67bc29119f1335e364815919ed1c060c1835f09ce07943804ccd870614a2624c0690926325a593c4fb1da1257e2d384831c0d10a64af8ccc85d30ddc12b8c4908520ba250cc181006e0dcc2d881e51c363402353c06b186e28642f6415f9b76057c593415789ce14d41768db30d4e) (q (ReplayFast.packedGroup 6 0x1b6a0edc0750dad032e06580bb00260914777816102d20804321824103b62b141d78af483b7372c2be85710a86150466982cd0562076a120c4e10eb6090447682e105be24cc1658948848315cc168871903b7096457a40cb819600fc12280b5180e01cc0ed84e10ae620820edcc0702c205a42908381093609ac1f683f5126611dc4a440cb807e0d2c05e82410006148426f8eef02de076c2068245014a11e417082df09aa24cc1658c650195090627083f30721066e0ef8ce8824701cc34e411f960203ec510409f8972164a03ac09f00ea2934140896c813f01d45298449023e027c4cc898d003e0ad44a78e590cce28ac34b819b13c60bc4091419b813e266477782b48247276c51d411f94a6291c03a809f13320ad408f83170616290c51d84b71bba289c0918a4c823f01d411c8a4712ae2634386866d0d7e0bd204fc98d00ea007c201840114a60b0404f8a4706460afc0cd409f80ea294c22482b5023e28ec25b898d080e100c5268123144e027c521831d04fa09045158e871c020e8417b82571211027e5298a4d0246289c15a811f1476263403a82c1089212dc11c840508021d8c19d809f1c020e8c51582cb1cb2247c138841d083e097a091c98d00ea007c13a8320823f263403a831305e6172c336870d14a501d603a8271048a285203ac24f131a28544cc825100ea291c098811f048626345238131023e0ad42038403080a0a4c12e881b10320ddc091425d931a291c098840505d2097440842938262100440a825d8586294a08fc40708061014200811f052620744158829053609744714293948e0ad420384051b62241426c8a3b061e205c174881e823f101c2018401100e202c312880880eb30fc1228999080e100414988b7058a0ad403a825705c634e425b849680eb0b1403a8499056a26642018405080224ac49e8829023e02ac25b87d5092e11b2149c2b5080610141f1829305d224a46d18827147602ac18487d3070a290a149c407080622d2128c12913320a4c5218295148e30fc4b682af060e1aec002825107fe289a183c2b5080610041f083df0aa60c3c1834295856a30fc34d82c507d60fd41438ea907e2101c20184050802249c69c893c852726644c682b5080610041498a4712da1ac451d82471d5228ac529890f07ea0fcc15d892085270ecc0a5424f931a093c50a896d0526291c122828714861014200829518460c3405e8a3b0d32037c1818374852b0ad4122828712ce133c66c8e6509bd0a4e00b8c3f055e091c5298a2b05261a2434285eb0b96112c186424f944e285461f82af149a093c33c86770d7e1a0c14a8a5314560b1452382f585ea281a186c403080a308c34380bb1476278c0428e56860f3aa451d42f58806100409a856507c10bc6258808f05e90946203840504a10ad64c68a5b080a294c22382f1148e157c15a8a15060e0c6452183ff149a289c4b689e913e90c1e52d8a5305e2291c1ee86bf0dd61c944e442f194b6294c1788a3b088e101c5038561186a28ac1238e91142a278c160800b13910bc633f8a1505e228ac1838247148d0c1e161830c85e319fc50a8407052e1a1434085cb0cea0bc41838a43048a29341388287049e289a33fc01f05821b021eec2c307b9112e0948df0864325544a742bf8cda04c472e42b58806100422582bf06421af2120c2b5052a19fc1204957931a291c15f8a1492ab313c1274951803e253e2248e12929700dc43c8d4901dd1f0e249806908f611fc20086191936334400b86c318ee193c64781ab1c12379c0138dd10bc6043c0d040b381662c922e9c88310de082c46340fb81f63b9a29ec5971d160b9a07dc0fb070a0e1c1f9853d048613842e9814102321c6473d8d191751174e29e80fb070a090c05a837b070e0fcc0c687bd00e6174c1f3826b0f86252c6ac804b1b4e25424a5c26b09c2003c1538c651cf6253c44847c381f6174c05a87bd00e614f41c2824307ce1f0c4a54953926622424a8cc651a3224b444845d3831a03ec1bd83850ba610dc46d853d048624cc38c88908ba714f407d80b50f7a0fcc1c383850486174c15884e1129b39ec71c8890929724cc4a4cc65112119f676f867d0ae903ee07d853d02d9225e00b8e0a89fb061c6d244238ac2223c47088491b361e1a0b6cc3f051903ee07d818d084503ee1f384fd01a603ec0b644fd89fa324444a894900a60d4444b494989fa0fcc6078c911c62138442b8b8e89fb14f4121827e868f215c5c1426b804209a20b6c3471d7213f473440fb81a6063473380fb016a0504016807302da09ac21c8cae9287198c2d1493584920a2a492c19d0a8611da482cd1b1d6e091222ecd6708ba18fa47ac77510fa2274695889291e7284402940b395660b04596403f816600fa0d1c0b30345167e059859e91db02cc49248e7816630e2410c0b3104103ee05980fa81d702cc07541438166050a321c0b30c8505b6059816c897702cc25d4477816611da23cc0b308f1097e059825e91b702cc4fb47bd816625ca34ec0b31291008605980208a8f02cc2a3457d816615f22adc0b30ab5026e059809a896702cc259440d81661032205c0b308150e7e059839e891702cc34e435581660d520f3c0b303cd0676059819c8197032c48288f511ce122c3de4237850e0b1a02dc23713a6250c02d893491ab00a43a748798302) (ReplayFast.packedGroup 6 0x16ac010838f10ea14dc5308781031a14a465084c50b46196c3818569005b0ecc1dc89f905421342010c021022a00c407d818d0252037c01680cf00c200bc30a80b11a822d2431d806919c2124c0c488f91b6a2fa436186c918ee307464785d1010201fc0208027002e00ec2eb85db187a30b42f38c6f1c2e017c0e78e8e805f033c017804b158d033e05a8cbb0932348a025c03109c200bc5648ab500c23abc55e8de9157100be01884e1025200bc61f82af00c23abc02580cf166e108c59840cf819e2a1c5b5889716c5033e5b384470016158453d80171ad9012e2708b35172a2d345b481ed0ba638bc43d402f831a00c408a8021005a0a2408b402d89c2037c6bd85051c62091442b8b7d172a2b240818b79150e00a4160874e8043045401884e1014a063401080d31af631cc19f8e310696077442b8245172a2a1c5c98b2116f22b2416084688043008408b8115006203ec2df802d01ea00bc60c8167053e05b2017c0d1019e03d40c6802f1a42151c0b8871302421544608402d831a04a408082870745008608b812301ea0084183825b1976348c13784ff005a12f2010c0fb169235040c4811702460a1c07a834b049200c412d863b080a1b0c345857500420b4438c88a0804303ec0c68141028600846ac80611d5e012c6e28c651a323bea091c18d0202048c61f8713058a3042091c28d022f045407d838b0212303c1a3411581f609c41228115071609fa08ac271048a360c0c68c730696141401880fb1a822d2431d8189080a1b2437c88f30c29036e1388245126500c60188cbb1a46087c6dd40318aa602d407d818d025200c411b80f5071609140ba8d330376036c3de81230292032c1fa805315da04544998857074504563de818d00420cec6ac804b18ca2a040de40db871605a40a08117022a1eec06d875b19a6302c1678af5168a208c4514237806203ec0c68c7302122e0c42b824504fd00c6018834b0a9900c62a680f5031a35ec1388553016a03ec09484cf04b605d40dd8301054a1d6c4108573180e0d0c0a48c0b00623aac124823707462bd46a0885b169218ec30a8b450bca24441da8916854b0c0426782710aa604a43dd8e53020615ec03183b307460a2424f8d4110b62d2431d861500a60a9428989fb1232326c524818917d2319400d8d6c8a9b133c146449f9a822d2430a863b0926389212dc0b500e6096c3c7437583f6172a1aac35306e90c661ae83188407153410141ff8b6a07fa0dbc013036d05c61aa817082af0efc0ab42df893e0b7a1e2c3c50c111ac6395838104d11ab643e87751386226a353c48307aa1a766128cee8d3702f4584469999ba36da34bc44103ed08fe317823e879f0f3c66146898b522eca342c9b3041e33cc687415180aa0542341c4e503b51a0640987ef017a211c57942a782960a9a33fcdb517d21b0c7048d6a8cf3393c4984677911632ac3d94671892601a46b1807f0bea1bf476684a30b5a23ea336ccbb09fe392a31dc91d1115185641a8d5100a5184e24d88388b9b05f40c387688b97324405e45b186f237022cfc65717691656443888f176a1faa008c9690022218a2c9c43909ee311a2c4c1870a81157e3f780bd108e2be2153c1330fdd0a961528a3d054d11e623c86d08a8316ac72f8ec6872b34f461f409f85ea027a004c63b185a071c1ca80091df902ce00b852d0b82037c2f18996812f025c25b80b28a7b02f457982f785ee225226cc0bd109e2bca26ac9151705131e2708e2f161d130e1be8cfe893703246da44998b1a16542ce8da70965121e244847989ca14c426385a503b6282223bcaab15fa2dc2236c3791de11126225844914fe166c5dd8ce117b5112662c84490ff205ec3c0444b8ee6222c41a8ce11111112662c8843120e23620ffc5b10b56251a0dfc8c311161ecc3fe88cc837706ec0ff81be886f38bc5c54435850e090a120c6ad0481101e0ca8cca880b20bc20d4403803a006453844018abe2e8a1f6c0270a59086610c8215042e23921f0c7b309061eda1efc069010233746e343dd9c5e220a1d6caad15f60b0458643a38f9e2b045998b8916de010470d439b941e3102183c43713390bde17b83070f2d0e465fb856117f10dd60638a92864710d426143218ae215cc0ce4319818e060401b86a6862f11fc189c47b11bd0c361ab8db483471ef40d1430781561e9217bc0ab0fd902ce26f80b3017508c61d684871d0208c217acc3f09721a1c1fa84de85e7160425b8a8e85e316c427e416f82de14f2170c5e31be102860508eb084c3137427d8c46843f013c6ce4165983e36d2089c0690ce102ce02784dc80470594011404f809e0e3c001404f809e3b9c001404f8b7231a426b8e4d1baa133c001818d196e0e740278d6706b615e42cf834308ba311c2a0800f19a60994130834b18160b3c3dc404f8b7231a46ea8003073a063426783f307ea050410f84d10202306c02780bf051e0a3413f85770226248c3e78e7518c202cc2228c7f0cd1044e47f890111fa23c448181130735087e1c480cb0f7901d603a821e82af01d40ab426380ea098a16fc0750ec9073e03a81ce858701d462f42bf80ea35e215ac0751d050a5603a8cbe852701d46e8427d80ea1b6213ac0750c29056e03a815a84d701d42e6425f80ea184a12ec0750b11094603a8726849f01d4391424180ea))))) (q (q (q (ReplayFast.packedGroup 6 0x11c42288441049e091c17a82350072025c0da4235842e277c15c8097146d00e6127800905ea0c8c05b844108e208d461f82af05f20d2c1d98271014a00e211ac4510456142c70a82350dba0cbc19984eb1afa2d640cc86d0849f002419180b705f21584143834b076609c4052801d14ae2ff45eb8441187e091c1578aeb17c62e2c01c850b046a13cc0fb8b2e807311c4021839b05ae0b5400b855d0ab215840ed824f0d3e1adc19680390ea2044623884510456110408886d08073005c01485d70bc637fc01c8df10302038c09682c2822300a411585c30b820bbc0888e5085f302dc143855304e22e945cd822b08a20f041238b9d08e20be40a08b4e85f32ea45d28441033212a417c88de87831144115844105ea091c5a78b9d07230664238835d89c2137c28384a511bd02de5d38e89016e091c5f040b7850e2f545518bfb0aa60d742218c3f17fe2ba47198b610a4e02da1aecc3f050e2f545518bfb0aa62ba400b835d016e05045b040b78086005c014822b016e04a41f58df10bc600141e08de108422fb205bc0431a5202dc5f6820d07820b821aecbfb01be0e243978b8909c2276205bc1991a5202dc5f6808509621722191c245001108463de868e83db35fc61b41c18ac60e420d8c0590ff1002e5c48b8b00162d2a00ecaa312362a22004cacf177e2e5c59d800915f6007433d81b116a207045e081030e0a15843598bb708ae35b20e0c1b116a22a3425c800915f619ec567801d16762e5c5df8b6f06ba07b401e81eb175a07046e78085015e17e43838b24807b010401e8e0883db1ecc03987fa8363002457d867b159e007459d8b97177e37940f680870c5a18ac2ff86410caa1f240d8821103be2dba004c577177e2e5c5e0856102062cec239819716de2ef477a8a8d164a014c229800900be2d443af8b7b176e129c1914009835a071c00481b300a6192c6148dd703d1115e5d88e910e3110c667c8d8f19a1108e269867714aa38dc2ab8d5287b70f6c34e4421865e0c0218fc78900b22004401425b9d5a096c5e0831f15f50f861f087a681af09d406b44138fd61e540ef87e6880b056c31b81aa87a30f2c46141e79b96079a1e7c7b101561fe21d1cac1025e2d9a1c5c47715e50d1e248834686f712443398d1686bb2a340738afa86ab124c1a3c5ad09450d0e34b85d0867f0f444df433b87022aba19cc02102950c960c48e7d19ae1f1218dc02119510a962bf858509450a763fc87f3076a1fda13acddb0042308a12dc31b1d59058e2298162846f154c26342139c5e2fe2095c353160d03be1a68882811b02f43c58af280af16d411b81df011a197c2d180c7030e0854034827503e2015a046c0690b6a307431a86f910f217540d58dd31d9a12040fb4057846e096c04686a50be2015a046c2370b6a180c3548057183a17d432f86fd01de168a02bc215030e01a4063825b04d6011463b81ab0d16065c0ef8879138a175402b80ed006604ac6ca86210c3e309c0d28c93086233e4006861d011a0cd2095c4ef08ae0ce201ec483007a31ba077c215030e01a4063823704b609ac0228c770356077c2da8dd31dda3b342408c6f08a618ac3138655185e1b7c1098e1708d604ac1ae80ee84b716d42f686590de627142d18dd31dda016401e87b4846f01a42da8493030e3b7c6338d9b09fa3404713865d0cb2120401b864718ee06ac22981f708d6361436e81cf104903365448ba505062e82051c0cd0145088601080fe828f00840a341dd821a1a120dec183064a070a0ddc17b00b219c20bac37b143e163474d417181f61e9a0b6c4910b6636420b3c3e3084105261be85288283025405c8021017504fe29b822082470a74610411786f63b2a08ac3cd07b22372080c9fd107903d64d9813f1a29033e2e888c5035102d66518159193502c61db858306a901ce0108ee680c303ec4444031804230ca017c93f0ba500b633681dc804300841c7802f005a0e241c08031009e017e6dd8cb4806302d407d88c711ba223c43d8849113e233c2db818b0d9a103c45d88d700e6046c3de402d805e00841c7850701f6063406f852919423934027802d196e231c46e888f0f0e21240c5806911c2270c66884930c32326c3638ebd1b0e005c354844118e61cbc49f8ed6805f017c0108031069600bc2d4838f01f604a462c88830ee614443a28867106a222c1e5853717d20f3c3e1405f80420e3c0188389069600bc28385530ba60f2c49885a9014a03ec094804b08261b2460e86f900be082c3b98511106a112c0348be91dda118464d8561075239e202fc8670ee220cc0c58ebf0baa3bb400b867e806300bc2a98021071e03ec094852919421314726802d196e00c4025805f10ce1dc4419818b19a201a424986190d86326c75e8cdf18ee005c70481a880bf16a429b820b0ee614443a2874310aa20d466880690926186455886c31936337c23d847f18ee0a4c00b81a909e213b40dc86d48097222c1058876806300c429b886713861dc2018c5a90ad200c444187731b12222a018c7210cc6062c112402f8aa600841c780fb0f02222443a8a610b5614dc017834b0a523284262802d0ad2250c390402d81f60634016402f81f622242a98021071e298443a8781118202d4742885f005e0e241c0889b11961c5446c88d11b5e046c45b80730f7900be2a980fb1112) (q (ReplayFast.packedGroup 6 0x8420a2c3fd028a0fda0f3c1e719ce09e2111c35b08b9087e6e58ed88243048445141d388e2199c33585c30dd20a644b283931c75071e1578321124a0ac20d9c073000504f626584e706a2088a076c0bd0455039e6cf821f0af502e646183d9027902be32288c2811f031427681db095e074a044c3ad064e39da03dc47b08f1012616088a2807f0f8c150401d8eb623b200dcac115ce0074005823914e62a9c559801b08a6009c4bf85d70bc230b43728d950c022b4c0e38aeb0a0e367455d401d81be00745398ac101ce2ab4005823915d62b045738aa7156606cc71a8aba803b002c539801b003a2b8c06f823915ce2a9c2228ac101ce2ab404b80b91c6a2b8451085a1017a00fc0428abb01aa2c4c0cc84b109be3a042708dd9096a0df4144857d04de0b7456d8ab300922ada00ecac101da29ca005c00b15c62b9c560801d155a29cc1718ab30cd21104574401d959e002c5718ae71582145403d805300b602f2005cacf003a022404783230022002a00ecacf01120c8c00e84e1071201ec05e401d81122b3c04f8323050e2b0456c801d015e0dfc05e40af95762b046be8ae10c7a2aca044cacf155a0b9c1ff8ad9187e0abc5398ae705c62ba42208ac101ce177c2eb85dd0bb630f400285fd0dd237841978089159602bc09982c515b6383c55b42e7959e0b8c5398245050e2b645758ae708862b044b78cc4811302140448bd915c10b8e00c8a7285af0f446a642d580b2336a0bec17d18850b0e29b81728517090c73a423184da116c69141c980d20944161863903921742091ca91145e0a045d740c38afa396a02dc245006203dc0c6816102ba030421280c30d0e09d41ce823100b63284102405b960230fc145859304de048c26b805b1d65030e01880f70a5100c61228c33048a00c41cf82450712306a060c245071214a475080c10042091c1458c1b05ce025c2c98b01073a09ba060cc330489003606080c300190ae65e8831117ad093e1d18af2846b2d1c1608ab6845f132c64f422b85ee2be20ebc8871902219a0e0cac515f106d605e8af3030b0f3c460412196361e9a06bcbe91d76212a05bc4f905e502ce13c8ca108150246241869c810700dc192407b84720c8c010800300f634b427080b280f708e4191807b0696024400880830042000c05280b3013e035c270837d185202da06bc7670fbe1e7439a87370fba126c6b440b7816e315c17d8944816f077c432407b81660e5403d40b38472004419180210006002a03dc2390646024400880830042000c0948c3f013e01ec059812116be2d2c28a80b70fc21f443ee834d0fb213e406b41218b6a0abc01087c1025204845c48227158219842fa8185038206d441e836510a107063c883650f2506d62ea8d9b006a382a0c2c7670f3a175444b8d9a824300843db80b783be02dc1b283531282311447740b7925e311447540b38fbe24ec1b2894480f72fc45718b5b00f62d0a048c021000608e4008888e8017020c61f82af0166008471a80b90122223c3db81d710ca077c0058b328167020c3438b0102422b12047c009064615ec76c8dbb196a133c12380bd00a6143414380f705c6190a041c27116722e9c5448ba50882020c5658129002e3a246b64083832e2a24565801700822a2413a8b9f045e2c8c05e80bb01be02141f6401d80420352008c3230012154c00e8011050e020c5448ba517362e9c01c8441187e1384283838906fa148470a8d7d0dba001462082d309be0b3405e85a10ca61032041c01d0022023c191838307120d2c2a980a5038213140a080bd0106174c53087c10b5239e2047c01d0aa600be27081c0802300742a98323005e00e42708323003a36c401780110aca00e426285531dde137c04b84b5076206d40c24011805e00e42a98a891742023c6d8864d01da2e8c5d084df012e10e425a8b9f00220c0c0108e650f95023e01780390aa6138201cc1c108022ea2008c05b126e18bc008402f974e07045f885531dde137c04b84b5076213840da8db1005d00762a98323001200e4059801d17e22ba405b8bff0886023a05bcc3f17e22e9c17a84df012e12d41d884e1036a0dd4017408f9546005c5c48669165900760048323007202dc61f824705ea13142a980b3003a11041d984df012e129425a83b109c20dd40da818515962e745a78b9f002e08b423880430332023c6658b22830b154c052855d158a29842e9802f0042061435041b589ea081205bc0b3003a110405b81b50ac22bac00b8b8b0cd22cba0dac4411596005c5b386691645007600e824705ea02cc220855314fa2a642388a99045a066413884df094a138428388df08a629da059cbfb036a02cc55041b5836a2e92059c271187e0bd412382af15ce2d7c5ef8199045a010c04b8beb011e02cc0138b2a836b15845fe40b7974215845f940398012154c1918287049e0bd4123803917be2b9c5508b5f17a608b40218029033230fc15782710a4e02e404280b280730024127824705ea0c8c05b82870aa609c42208039179e2d5411684710332269c1ae403980120c8c05b8441049e091c17a855304e208ac228803915320e4453e403988a208ac0048323016e1104127824705ea154c138803916ae06641ae8473167d00e6228822b00120c8c05b8441049e0bd42a9827108e200e455d819906b900e60048323016e) (ReplayFast.packedGroup 6 0x254400d4071806a3822031c09509ae023424b848d0766013c28380630f2a1d843d987990f5205ec03480710f6216cc7128ec90c3233ac4c7844113c901c63b083ef07ca1e9c3d782c319ba273a031c09509ae023424b83b3009e01c43b487fb0fc61fc40c080630ff20fbc1f287ef0fee272c14887e907be00dc3f68b270139018e02787690e761ce42b880790936018c3f54071812a013c05e84d7011a125c246859d076601e426280ab02f2020c3c187790eda086c03880990f0210542d986c70d861a844c786a90d461a2c35a823904920cac16c82eb051e0acc3bb83e90efe17cc05880bf06921df204cc77907de0f943bb8bab01321dfa041c17900f202ac04a84d7011a125c1d9808307de0f940508069016a22d4450810d00b2183409b40b589ae023424b83ef00f202ac1f280a1016a01a410d859d0ae20ecc26280c3114e037443c8ed1112103760868179015617c42f686a90d461a2c35a826b065615d405880bf05d609241a488a481870f1416185ef0c1604dc082810b040e21ca05ac8b911560f14469408382f202541d9808311b2211420a821b00d21b2460e888b0f1a020453185b7025a038c311408389ae023424b8079012a013c24684c50a0e05e405583b30aa6030c2d98a0119c602d40aa86a10106016476d842f0751030e0bc80ab076622dc421884d11121c6c10d80c30bda196434f86f3138a0b0c04088791aea0cb46b7812d00a2254407181d31215030e34586a50d6a15d41248e1f097e02744688dad0162232a04ac4d7011a125c03c804f0aa60d2c04a80c306ca1fe446c88b70f0209844448add10be031417140c3812a0ecc03c87610e621ccc3d987b10f32334406482f50f45025626b808d092e013c1f783e5012a1e543b087b30f521e9c09887ae8143210441d83c51071025603c835307de0d2c26b808d092e013c06180a10ed21fec3f887ef012a2172050c07906a6030c26b808d07ca0d2c2ce80ab041204ec0be80dd0efa02843b8417d89ae125c2ce88b3014221b209dc3e507de02342ce84d7009e229412c80a1951e028411982730405037616183c50bda2324469868b1bc62a3a061c3e507de0d2c26b808d092e013c4278887018622043f583c50ee5030e046859d09ae013c12c88f701420d141398ca481330a445824095997a104a046c5710b72030c04a85710b72067427c84e30afa102403c804f098a08646f786f10132023438d834d1706104c3b78d1f0b6636d4361813b16322c5c57880dd093a219c0f781da827702ac16a87d6811b02642b885b9033a13e402786f1012a15f4204807907de0f9412c8da3011a104c3b780b380b2006a046cb8315e602341a983090f2a016456140998ae215f407f80958ae216e42be8409009e02f404a8b01018218bc102828d0ae216e40ce84f909ee15f4027880f03ce02ca03ec0c9083101e603c84d7009e16e43f9877b110601f4104886f0186125c45888c30af20ecc04c89b518f2228c45f81319b720b0a061c4090981026646087530ea21dec41e8d09118501f6441877b00f216e403e88c113860ecc2bc407d809e1fcc03e88bf07ca02644518eb70c4a09ba04cc8831186341c33085f5084a1eac3bd8ad7006e36c444a407d809e1fcc08688830ef6230c68386610c1e195c03e813b114626d41f7809910dd01f603c83b31b6209bc6e580c280f3013c2b885450a861fcc3bd886f117e220c10480791182109405e87ab11862be42da817d0cc2183c2fa8657013204c46d88895006e01f204cc209021604ec69388a3051e241416740799106013c3f9854510de08242a188bf0ef60eec4e1406385ea013c0c585b918b215e4031807901321bc43f487ef081e0fa43fb40999aae1b0c63b8c59009e141c031807905aa026437887e31a3e015c647407985ea316402780630de2355c36186b5162201e42978543076e21ca03cc04f05ea316403186f1013201e416a8b111aae1b2460e84c50b7215e406e80a5025e36dc43680ff043e15f206ecb11079a02646ab86c70d4631642db832b02aa0bb402c887307d2096203cc3cd0b6e085406380ab1946055403c812d087902663b48b110ee1018e17a8c5718b2013c2db84110b72018c2bc83b3155e16441c0880f0a0a1dbc16a81010105018e17a8d570d92307436186b518ae316402784110a5e150c29f880f05321da43f4829d0fee3204175839d03261e542098879188a03740318098853316dc588877110e63144175839d05321e8217ac04f069a0bd43788d5d0fe90bd6027836506760b563ca87a1079a37da0bec7f302fa21ba0b0c1610c850b0e0bd82d4841b083416141bd83ca06f2179c02112e90bbe1c486b085cf06044a54095812a10b2171c85d0c0903f618280fc85bb05042f441578b4a055a15cce7500120a04630405d8a220172158c0590015073642782368397086c0e581cd08090a860048e391bea0c4430d42998156020a0b2c1651b2d0a1e02987870efa1dcc3bd87611c5e1c0213cc8b30ffa22c213bc7c70a7909be44a88c30ef622c46d7888284bf140c0098d3e830b344c6da41098e1212ec08441558e5a05544df4113857209dc6aa41018f821e2c0c2884f020210542db86c918b2315c0898c1d025e11f42ea422b843601a412f421198ca380438c414387422734180843b067a136c4d2879b0286))) (q (ReplayFast.packedGroup 6 0x9c4283888b0e861d143f5808d1106213c05e804f16062c3c5858b0d111e114422384c9062501fe06f805d111622242d985110a0e1314007888f00c21fac1e98883109e32341b282390d410186157888b106a124c3b98069111216cc28882710e8a04a400d888306ca15bc1e5844b030a1b0c01a803318ee02840d48163101a029c350405d911621f4027805d00e63244043405d8ee621f402787a300ba16f4441836900c220d4034882d00c50186441888f10fa222c68e887f00c2120c11d83d507ce090c5e6405d8f461dcc43e888906de00dc04a888a808b011443e805311161dcc41a80690926284462486f70dfa1e8c38585f500e61fac0bd865100fe222402c89af10fe22142b5890d07ba223a022c05d1116014c2d688810e861dcc13880990f4606040f180b511120ba444284e7106a086c0348493017e374c1aa846308be028c0408033008a028431986350d5209746d98a8b08de12b430b404580d2086c06384e70302187470b8a8b0c3e1aac35786a9184e18d4115827d0352011423781f90349028e2f880a30bd902fe37b86f301471aa463b80a2816b014c02e888101321e8c0f1879f04e2176436386c30d5231dc282888501472a2c30e80a1911602843b94099813222141bf80d31836343204cc053111616b43b988350926028c444830d06ae3384361846308be31dc04c40a3906a01cc3f580df04e2222c3b98ced070a02d47398a9d0b762fc4447847f1b32004435c8b288143383441a405d9102017402980a101461e8c44485d90d9230743618c770d8e1c2c323877303021b3c44580bf0b5a220c50e888504ae20d45f7821b00d2124c75f85d1035203046fc885481830ad4078808f039e022c70c40a39102028444184d907e6028c44740bf86e20d7c44482e91109028602e8053014202d44448363110502d6174888506a2220a050c77300e61fac0bd805d00a6222c05080bf016a222205fcb7714ce161c5e240a1814218e444585ad08c6117c05a8da9013309c444180730fd622241e6888b0ee605ec6758e8d14ce1b1c35180df0e861d1441a809900d206ac0d48ec900aa0144013852d00761d3c05485d70d420b2419440b5870a2e0a050c77300e61fac0bd888b0b5a1b3c3888a67111233b417483850b7622145f88a3f111e139c5f2851d0aaa1274128405d80a6222c3b9887d014201743d140a188ce16b41b980a10dfe1c4471187be814317dc303887902b2364a02ec05310fa0174050887f0ad6223c44180a389c210da050c2af00e6028202ec88b00ba2222041c037010502863f5887d10fe1dcc02c8883001708ec005406190fe1dcc445888f00c21fac6cc883480c321fc4458887111e14d43b9806103ea20d2030c87f1116221c44783c30a6a120c2d38773111201843d18835043601a42498eed057e1bf437a84e30bea1c0c43c856710fa3b445c48e2f0389027643f87731116221c4408cf70d161bcc04e895f111d02763b98887111621fc4408cf70d161b0c22688890d2a17dc1f982c30fd502664448773106a026430c4095830a01a441a408d8ee6222c04a805910fe092444485b30a220234440806b092202644c7408d80a6013c444888b0252023443e8257110a014c2d987430e8a223c6af86c90df20284077808d10fa095c44282491112222c2888759018e1e8c1c4809d01fd02862c384ef09d6128418b84a2813b016c64640958252023443e82491112222c3b98511013a220412b8885012a014c027888f07a6186441a409d8d3215d204ac35709ce1d640ac8164811b02540464099879a220a04ac88b1112013c029836d08ce112a046c88b010f20d43f588890ee6223c6af86c90df23074361864f18ee16cc28887430e8a124c0348c8f142206ac43c80530f463a1442a80c910ce2b1408581cf1b79020e444808313621dca041c5af0b52014c03cc04f111d018e06f8885109e031c173405f84760ac2027c05f001f003c03185b91ace14ac1ff8222801f018c2dc800f194215e2007c0630b7215e42dc806309ae18fc0418079009e165c2a28543001e023412f80871aee03ac1bc853f04ee2b746ec8413079a048a043c5970b72151403184d70c7e013c03c80830a86003c046825f010e0e2a046c51f09660bfc1c581d9010f04cc209400f8a8615142cb85b900c6147c31f8083009e10946598c3306760c1c6bb855b0446028c043800f04ca0ab40e383bd04b22a7c402408785de005414f8719054d020e031804f0b7202f405d80930af2328407b81a30712032a031c06300f2135c027808304e2023405e8af9012a0d2c438831d04c200246298247169e2a24201801b173a066404380e9045a010c2968027164502560278063011a02f457c83b317420e0c080408d818226aa041c0630ae2135c02785b9010606742be84f9011a030407f8b01194e239c5d08009173603f45cf408d819a03b2041c0630766013c04180bd01da2be404683ef0abe090c1d7408d80f2013c1e783610201020e26b849700c615c41d985b90182324419d840b125a1ab2031c57109ae013c2dc808d092e018c0418b0102c2321419d88e71d42036c3de84f5101d020e04180ff00c5020e03180c109ae023424b804f0a0e0d2c1c48387149e24cc004889d101e08a4041801b025e202c3b587e50e7a126a041cb0316162c346ef86e30cde) (q (ReplayFast.packedGroup 6 0x169429a83c70ad21c7438b870b03b6127428c4045821e0114774405d856a09ac006ce17001a1882022c0690216041c067403b88e6010400b803b0a5a175c2ed8c3d0da206e40d78c6e807f00fc03c8052807f01143b9888b010609242ba868d0d6e018c444806100be220c02e808106d60d443d18885007e165467682eb0b1a327201fc88300ba1fac02287731116020c12485750d1a1c0c03188890102223c106886700c20dac3d1819106a222142a78125091601143b9888b010609242ba868b0de6018c44482d3106a01dc776803f10fd01e602287731116020c12485750d2a018c44480610696017c441805d0fd605ec03585bd00f21e8c42780bd06a6221427c8cbd10aa148c15a800f1a9604340e0888714ca3152041c08300c62224030888300a60dac1a887a302ea2212041c063111201841a5888300f21e8c1a9815f110901e603188890b7a33b402f406380c2220c3b9805d0fd605ec4458045092201ac2d98363079a263c1b2834d00a609243d181d11109018602e87eb00c6222444580450ee605ec75d8079055e018444780450ee6222c02e87eb1106018c44483cd08620a3c0bd85b308321b2c248806b131e1d0c3a28471059a10ac1f4804f08a211044438053189a20d4272853900e901e602e87eb0ee602cc43f4061808a1dcc445805d0fd6220c0318889079a10c4147817b0b661064361849100d6263c0418885082e221c043807900c1021e441805d0fd6221420b8887079a1dcc445804502f616cc20c86c30c9e10c414781ad05fa26ec2a5886680c301743f5888300c622241e68773111605ec2d984190d8e1aa40418885162a215420b888700c21b143818cb700a6083473188668107018403188890ee6222c022805d0fd6154c44183cd02f616cc248806b131e092402f81d106fe38bc2708bf280c3154c0228773111601743f5888300c622241e68431051e017c3d1884f017a070411b806105d6152c44383fb082e22341be888480c301744278883017a08dc02f877311161fac0318889079a05ec2d984190d8e1a8c19584c500c2052444240618ee6222c022805d0fd6220c0318889079a05ec2d9841900d61b1c3548491131e0934030406380be220c02e806300a6020444784e11c5e2fcc1c280bd03990206445805f110601143b985bb010633b474c890507de020400482c70f460ddc185828f1c0a2212041c04505a631e404e406380be0e0c2de8ced00ba213c05e8b0680bf020c02f888f10fa1dcc4458045092201ac169806318621bf42fa869310f215d43d189af1159018e445805f111e169c43e877300ba1fac0bd804500d6018c14181ec80c7222c43e846700a6020c022877300ba01ac16980870f46213c03182e708523a52043c88b10fa119c0298083008a0b4c742882d1c85020e02e87eb1106017c44783d91116169c43e877302f60114248806b11120d844c7818504f610aa02fc87d110601743f580451116013c029846700be391c444405f8ee621f40278053008a222c2d6846700be01ac48283ef059e0a3c1bd408180ba0fbc2b5884f0d35017e43e888300ba1fac3b9805f10fd0176441805d0ee601cc3d1888b008a020444485b306ca15bc0b686c3051e31dc34585750106021c487888f012a02340294095810222243b980730f46222c0228365010621f42d9856f0d861a2c2ba824900ba22141be8b5d0b0209d424a408780e61e8c040888906ca020c43e80450ee6222c2d9856f0d861a2c2ba82490d6a01744428887076a021c1be84f9016e0d042c0852305d630140eb40878102222402282d3013a01cc3d1836501061dcc44585b30ade1b0c345857518ee0174029808707ea223c046c99f0b8e0282043c0531112221c1da80450ee6222c03987a30b6615bc361868b0aea092435a86c70e160d9402e8885010e131427080d501ce05dc0eb8b4110a9021e02282d3013a021c729888e810f222444383b50425020e02280830ee5020602e888500e61e8c02282d311161dcc043809d07e211b4029808110fa312441a408780ba22141f385b107ce01cc3d1888b008a12443b9806b00a6020464b887c810301cc3d1805306d60fcc4478e2f09c2017444283771a7a300c1ea887e80bb02041f9888f00ba221c197866510ce14dc10b888b0b4e01cc3d18353018e0114248808705d602341208336811b0174443808107ce01cc3d180450ee6139c0298dc1070621f41428834810f222c1f9888f0b4e0f9c08d80730f4601142488773075625a4147858b19f20d3c348825d09ce014c1c1831910f9020602e888700e61e8c1a987731116011424888890b6605b42b7828f0d8e1b0c48786a90d16223c2ba824d00c201e617583330a960a4c4334061808a222c3b9888919e21e8c063818105a61d0c3a28331066e13ac06b83170895017603987a3065e1dcc44587430e8a0e4c02e888902d616cc2b780c91069017602e8053008a0b4c1c981fb0139017617680730f46222c02284910662055c44483f3111d0116440804500ba01841748383192234b444287a31106213c05e812a80c3222c4448511106a124c030887f19be01e2030c05d00c21e8c03fc9ab00b630ca030c05d111620d4249821b111216cc13885070e861d143b980df00fe020403c888300c20f2c2b784c9099a3af471286c305be11ec22788de8103) (ReplayFast.packedGroup 6 0x35cc14087b100a62d94011c073009e2eea00cc8d91086124c3c0803f030e389c76f865918ee17445418d9b00d216d427e8c6708a6009c327865d0d5211042398041001a2bcc00c87550eae09c401180530076038403188cb0116141442f403b8eaa1d5c3c087b1007601cc0d8400d807e1e04421806911b2124c541805b0f6200d40c08077014a1d543ab85b51dbe366c71384fd0cb2010463b80230ba231ec5b680c50019016e03b8271150623643aa87570f02037c010805b0ff2014c2d6803f1dbe198432c865f0bea31dc32786f91086124c7668d9b0ba227146e9846308be009c02c803a80ef1e04541889b006e1ec402d80530f02236401f8edf0cbe1be4508884280b7016c03b408f97062bcc54180ff01d21ec203bc9ab004223643c0889b007e3b7c32e86a900ee0d2c1c08b010f8e08c41248d3480ef135444d402380fe1e0446c8edf0cc21a4c04788cb0b6a2a0c13887b1018e008c10e80a5009e237446081b501320bac18a82ed061e01dc468813f10ea2e1461f82c50a9502663d880c70f02236476f865918ee197435481870a0e2c5419b85871c4e319c1a1884280ef0bac1768af70716234403b83eb1151008e3c088d91dbe1984349808f00462302047c4c311b21e0412482570131022e3c0803511b200fc76f865f0df219842fa865d0c8e19642da821503021d5c0ea85c51086124c0348355182e366c4e2808f02b6118c23980410116101a04cc575116d02363c0889b007e23642da809910be02340cd409990861e0444d88d9007e2864029804f006e060406f85d5183a197c2828d0517762f746d3838d1941024e01f88d90f02060406f8a8309a6024c60e865f1a0a013c5dd8bdd012b04641008da71c66256a049c03f0f02175442140898112217a046c06910850226279832f0b4e398443a82930cb21e046ad803e810f19143bd40838d4a1ad40a94061800626f429240578f5e14ec3ca87ad17ea1eda018c3c71c621622009c3830b7a33347508060801300fc2da8013192200fc0c380690b6a124c01880091ade317437e86cb00e61ffc34487f8806322a44578d3b0a12356c3f7838f10d50026034848300ee155c3ff818d0062002416082bd137d004e03484930026006c02b8ef7193201dc4544057807e060400f889b1122337c027889e8037004c0c080690926000c01f801b003e227c4488d99199e319c3f689311bb2063c66481411851007e43c8c5b1add006e01f85b50006004c28380691dee21e40cd85ed183a31dc32f882d191e168c00d8939114a216468c818f06320adc22a8da7023a05bc450401b8906015c46740138f4e124c01f804f030e1edc1f08cdf1b32333c3d887951ad2063c16e8cc88007000c48283ef05a1000e61f800307e63b2c009801b017a096c02781c50f9d006e009800307e63b2c05e825b1145004e00183f31d96244c007801318ca1a02001cc3f0106006c63280030e31006e61f83f3003e02f400d80830112002200fcc3f0b7633b4041801b022e3ad400f83e5010e004c632401b81060fcc00d8ee50ef5021e38c8c65083e021c108809b08761e6a043c9a30dda0022041c04f0106064404640838b760fcc0418ced003e30fc043408381060e0c046c3f30d01020e1f980bd0b76109c04188911cda10d406d40878fde22446c08e6d025e006a042c49300d2086c0e581c881070fbc090405d8cb2193c33085f50baa271401d89ea804b16cc74b86c90df23074361864f18ee1b3c08683bb0312086c249855700d208ac0d58c8f1d7e3b246e98e25004a114c02080550882017401d40818306089c32e860301e6340203cc3731341018e0f2835f018e1c046d98e2d16d9004e0098573001e116400e401380060b144998289001e1d6c1fa80130ae215cc26e814d096e362c0848ba100c6203a001c00f0ae615c40098003074201e43ad82a9187e01840a684591c7e362c49981091246224203cc2a31041000e007875b09b6004c1fc82f30005004e2b9800f07ca0fbc1f9875b09b60aac56f8013048e38f4030845912660a246858857101e2d9a03bc8dd09062362031c04f19290186206801d009e137a024c1910091013615d8b72802301345b3801708822c7c4f88195004e114c0308c3f055e0b141228b7f04e208b4021847100222bcc1278e710bce10fc2f585db0dc21b5424e86ef1326121c23540118472027c04b8011169623a45c0406188a606542208b8b0ac230fc12382af16fe08b4359847115e631340a084a9169501365b38c3f055e005c220864d170a04d46b68b328093034407c801f9922007c606824304fe215c3e78890803f32440c88243003e3ad423a85bb0e32253200fc061083a047c1218c91135e037c191801b00ee050c00f83e5074a1384473804d02260124522404d89c2040c7188e77154a23545eb401f80360c8c00f8229023e090c64889af01f6037c02688910f9e318411a82c1063e065c020823117aa02ec01480850a59013612182b901f60ff408f89af00c601e41368ef301260134093407786460b4c08f8243192226bc172816900ee0f940408079112102061218c6480f326bc180824319220644451806311b6266c15040778036007c270810318da39ec5ff8be3052e170c3338e390479018608f89af04d20c8c0308c6d00c7090c4a9406181f60e9c0b087bc80bf)))) (q (q (ReplayFast.packedGroup 6 0x400187951ad2393c1458170801f2274007805300321ecc50c80068033003c029889d0002000c47080fb0ff6083c00c8307135e2334010801d1172099c125800309c2230c7178bd680430124000401d800203ec3fd800311c218944698bf511850066000800311c203ec3fd805310c236fc461400f80023244000800311c2003c3fd820f000e22743d980370b56061c42280691a06168a007c007113a1ecc01b8001000623842d5818f001e3a8c27d884501b2175460e865f0b46012c08e8014801f227400087b311860da40038037000623842d58080800f000401f800f03061e0c001878700321ddc24180070ed229fc1ed40078f060004001878700321ddc2418007007e003c0c1818f0ef60f54353820b105a1db43b8877d0926004c08c866506a635bc3ba877f0dee08ec17686a3065202940a28ad48033006400081fb000d0066000800f01be000c53f878b017a2be2007c007000232443b04007800e003c3bd8053007e173400080030f0e29fc00c89bd1a8226bc09e877c803300fc2e68001000629fc3c1877508ce241c3b6400f807e0004001876900a61e1c0438760800f000407d8d530ec200fc029878300061e1c55480790eea1dec14384e11c5e0ddc5ff8d3d09061dda000c001000e1dea006c34b0a2a002e49a867c800f00fc0068189000200642d9883d0016231c69d85090fe6168c76f85d3000e0ecc1dc814b0282398a005c001001606cc3f9400b8002013c0298dab003220f4249800d031219443a88753007e16cc2ab8025114622fc1f48d6700160824437800f026a01f2007c0690b6613f40b287cd0696050407f400b8aae124c0c486511aca01a462c8d051512241c25580270a2a117c231805d1b350006007800b0032003401f818b19161b3c3318001003a1db476f80731c6d007600e800b0ed90076000804f001e003401f800b13862124105809510650006000800b0fc5003e011800d0796002c00087e3001a006401f8d570d9e198c0c583b3003a27e43c383b9001e0a3c14d816d1175007601f804f00a6070c19c80d48017003400583b507920f2c1d98001003200fc00e8021004700341b1805306ca0d2c1e583b30002013c3ff81470f6d0086034818b0926355c0c28b7717d205943618017088231dc6b68c8e803b1da43c387770efe18c47298a95012e25a2005c0190002003401f818b0c22353400387690016013c3c3820b012a1dc2005c0731aa5001e64586c318ee1b2c367849319c6361c2d986191d92323c2e88017007a07c40f9822b00ea0214071850b03d230ac70b4001801a0f340008053000e00340bf8019191604a401f8d4d1a76013c53f875f0eba03246f640078002014c027800d109234ec01f4001801a05fc00c83cd19161b3c33186c90df21b0c63b86cb02520d8c0118001055e002c010803f1a762c4467e80070b36002c283800d003205fc1e68c8b0d961b0c63b86c90df20d8c0118001055e008401f8d3b1622001c71b801d1061001e2d984931d9a2fa4231850b00ea11bc24486e7187a30b401681a5000e01b477e81aa805b06a40d3806f033d008622f848f1401002e0068363007600fa000c00d06c600fc4bb800d079a0d8c0bf801919161b3c331803f19fa04a400082590eee1d2c3a686128003141c016803f195604a42118001003a3502000c00d079a00642d9855700b20e5c010873f0e8205540328067000202a4005852c807725dc006402d825200341e6802d12721212016c03f001a0d8c0948019005a1e1c2ab859b18b100b6265820f1301008e0068363007e07844bb4019803200fa010c059067d006600c87b3001a008c4708d3b0ff60b5c0c680211992012a011c02300321ecc006802d00e628c456f8cb302d205741cf402d80a631641b188c2804700643d9800d004635341e8804f11c1008e02788e1041e012c1c787fa803300342db87830312037c00c8053004623341ac841b0d921b3c60e8c570cc6031c06f85b70f0606247518845138a168c115812d00761fea011c0df004614147514023801a230c1b28c5680333594006400f87d6046c0a58275075500363c0803f030e23642da800f11520064112865f0df2003446e8eed1085003600c88d9007e16d400788a9001a1e0402784d3005a08844218eeb0ff100660068023009e2d24269802d0031008e0068bbb00e6134c01d8adc802b06dc00a400f8f02236401f800d001e1ec4046809303ca077c1388add1086008c269804f177600ee22a8c2902821252011c493030e16d411281fd120e196422081f71c89003e0078023005b014c0068b4911b2297c1bf88cb09ce034418d87f911820d2c4218493007e16d410a802d0a1e007446e811519620a544688e1f10e90076691858d0b3a00746dd402d91b2210c01f85b506aa112437b870b0a2e13146dd8d22804700340078b49003303fc0688307005a348c2c6859d047d003e007852900fe226c4218381069600fc3c0818711b216d401182250cbe1be433085f50cba1aa46e485d504f63a1469a400f8f022364011803f030e16d4112807f113636bc45b865b0e06131400788dd00320e0446088cb193e234414d8843092602247198cb68033008c06640118ba2009c02080170089003646c878115060034047834b1086124c034803f0b6a061c6338e2709fa004400c889b011a) (q (ReplayFast.packedGroup 6 0x1ecc46187fb06a214044de8860801f139c0028009000e061c10a80010006003c76f865d0cc21964385860f002e006c3f98ed50f56351c4518ced1a22163c1d983e30d3a22fc02f80f502720b7c14780a514ba3494165401b89ce0d446564017800e003c76f865d0d520cbc004800100061edc463838506a226f449a8ed6801f141c00480010006005c00780610f6d005e0048001038a26f442d400f8a0e000400184e1065e00247178351001e0e145f9400f8a0e38bc000800309c20014003879500ae351c42983d907c62fe2002c0090002000c07d8d2d09c2014c0078005182a2ffc1f083f1007100160008009000a34b4655800f000607fc02984e105d20b4c07d812904e2001c0df8015086e22f200ac187044e197438586a90c060d7c0638a231bf61c040de8db316da00a401a845f04a617ec387400f800200240028d2d00a60ba407d80030f6e233c3fe88c6800b000407d80070006003c00288e10f6e22ec2da85a3003622bc1f88548800b003c0038187000a22e400a88a10d4e22c200ac005000203ec3d4801d00a6002469e837704f1001600e80530b56003c094800904e2001c0c3821500d600547678d2b0b46120c33086590cbe17d434986f9186e345c2ba8347002e00a47158df108a2178c002825509ce0b7c3804015803a014c007800101f6002400381871d8200544558d3d06ee230c09e88cc802b0abc00a401d800234b40044019800e061c45c80911141003e00080fb0012000c00c88b91176003c45084830026001c45c818715a2319c249883a8033000407d80070006006447087b7003622bc0fd83f100a615243ed401b8002000c4708009000e28cc42e805303be0e0c65e88648033003c00ac001001234b42d5800700d6000407d8129030e085402980150922006476f885d1c523b841788c670cc21d2c3a687a71146118c22f80350d260dac03d82e11a2d0066029800101f632ac4098c150e3e1e143d74015800203ec0298ec10006138421b88c2801f000400181fb07e200ba004c01900a6002400081fb003a003c2da80070036007c01b80151b5e168c33085f50baa20ea00ac01f01be006c00a801d0032014c003800f0002083c3f88ed30632104c2148020803f000400c80531922006c00e800f000e000400187a90a7636ba00dc01500120064029800f0b6a001c00080031922189400d87ab0f2a14ec3d783d9136604342c484330cc20c542cf401b800e007401b800f0012000400c80530c4a16d400d85a30cba198435485f50cae1754000882d0fc620f442080b1107d006e003801d006e003c00480010032014c3128015030e0854001820f1daa1fdc1b483bf0a6a20b43f187f5092601a470e85d51a86031c176801f08ca17c42f682e7010611ec35486b504d6029c05684eb066a0e64023802a802b002400e801900a6001c000800319221edc01b80150ffe0dd446380ab14e900560fd80008013000400c8053001e000c0048c9100362122004c01900a6003c0008003000e005400480071072351c3f140158032014c007800101f6006c41e800f0032014c00080fb002a006e003801b00010056000801900a6063c07d801d001e16d400381870f3220e41b486a713de082c418811d106613ec06c8014803b00640298007001e000400180250046224c00e87a50002000c44f801900a616f43128d1d11321fb40ee88948047007400080030032014c00785b5000e124401184a30dfe198c41b85a3003619e455f4023803a1e943a387490002000c44f801900a6003c2da80070046168c55f89311c9e00960048836804701ac24885b5030e085433086590cbe17d434986f9186e0b6c703803308a211fc23d88df08d614c436e81db000a13ac12a401d8002006464880528033001c00781870002000c00c801d00461d1c449849100d6009406f80fb0fda2afc4d98d4719ea3b3c47a866100aa01442fa86570d2630dc68b82db1bfe175c2e18111078e0132012c0070032008c449806b001e12443a38749003a141c2da8187042a2a143d28edf1dc2389c33e8c6705e219743308659006a00cc231845f08f61aa43498d170086018c6f08675152e1a0c36940238032141c003800f1432008c3d48ed313a21e7c28287ac8047000407d800f003a001c2338019030e26bc01089d10fe2083c483883a8043001c45986290fe9007600c8007001e0004001889f117628644e887b7135e233a00cc507000e003c000800305a6006444f8a1908ce1edc07d87ff003a08242cd835503761bf437988af0cae31dc4d78625191e233c46b86fb0e523b5200ec001000600640078007113e119c0c389071091006600785b5000e00642d1865d0cbe1c2c37c801d08ce1efc5088587107a141c71783670a2d007600c8507001e001c0008003003a03ec3f68d47112218940188898803b1e9400e8645112900763d287470e92003c2da80070032168c32f86f90cb2193c63b86610bea00744348537106e124c1aa8dd31dda17544ee814f0ba20a4c231847b006600440d0401d8f4a003c003801903d620dc2da85a30cbe1be432c8c770cc217d46e98eed0baa27740388c8e8033141c003800f030e0004001820f00321fb449880fb1c9e2a1477b83d7106d00661078007001e00040018a1908ce006407d859b06aa1bdc38589af0fea19244864019841e) (ReplayFast.packedGroup 4 0x1fec00188e10016037c00688d307c636c40578052801b1984307820f078e2bfc09c400b8002000c0058053001a32443db400d801a0024000800b00a60e0c2de8005000e061c001800f0f2a14ec4d98d470cc21e9c30786571b62059c1d987ab0f5e1a7463585350b1204e4628847f02a1003e6488000801b0004005805319221eca005c0050012001c0c380010006141c007800b11c21ecc46688c30ff60ba471783d9041e26cc45c85410cc2234c2fa82c309d222aa005c00f0a0e00240038001000600343db88cf00c20e14174800b1175003600780050012001c0008003003a005c00687ef0c921fd468882e907660f8c3f887f7137a124429a858904c6146a006c0170012001c000820f1366198432d865f0d261c0c37c800d114622943a5874d07b205cc117856d05d231ac00c85850a6214cc152847f00a201ac2e7400d9366196c38186610cae083c0008009070a33b4688858d07c600341178bb51d2622f2006c0071366197c37c865b0e06083c28380010006138400488bf119238bc0b982e917e60a9400688b4803b141c000800309c2001400387950a761eac60a8d4710a60f642c48bf907c61eba00bc0050012001c0008d47002e006e3fa82e90fe1005e0028009000e000442e81e1137a1f9a007c00500120004001800f11c2))) (q (ReplayFast.packedGroup 3 0x5432e8603000a0dac3fe85990ffe192473587f4802f002c06f8005017a002c0078053000e32ac0ac8b8d01ca038406380090002000c5838377119e08dc45e4015801a16d4003800b000a002400080031dbe168c65581df070632f428d4013801a002c0028007001e014c00a87ef1466004a00ac6610bea0054005800f000e003406f80010006351c42940158002000c00280070ffe22bc02c89c51091004e0058cab00a600342da8007000a00241388001002a006a007c00100260022006c00b000a001c000800311c21fec107800f0cc2003430788ab00b202e2007c0010006238400289b30ff500360048001000a) (q (ReplayFast.packedGroup 1 0x17d463b82af001e32ac00b8009118e1fcc76a87530ea220f4249806913d627746cd85d502b611ec0084009801e000400184e1002e002c65580530012) (ReplayFast.packedGroup 0 0x3f000e00040018215030e0014005800d0b6a005433086590026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21470 : (runProg 6 (evenMask 217) (s21470,get4 s21470 0) p21470).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z4065 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6421 := (m.poolC false [24, 39] [30] 0 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6629 := (m.poolC false [39, 40] [30] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6633 := (m.poolC false [39, 43] [30] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h26 h40 h82 h84 h86 h88 h92 h104 h106
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u90 := (R u86 (R u84 (R u82 Z901 82) 84) 86)
  have u66 := (R u86 (R u84 (R u82 Z902 82) 84) 86)
  have u114 := (R u86 (R u84 (R u82 Z903 82) 84) 86)
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u82 Z997 82) 84) 88)
  have u68 := (R u88 (R u84 (R u82 Z1008 82) 84) 88)
  have u116 := (R u88 (R u84 (R u82 Z1009 82) 84) 88)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u88 (R u86 (R u82 Z1103 82) 86) 88)
  have u94 := (R u88 (R u86 (R u82 Z1113 82) 86) 88)
  have u70 := (R u88 (R u86 (R u82 Z1114 82) 86) 88)
  have u118 := (R u88 (R u86 (R u82 Z1115 82) 86) 88)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s21470 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5117,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z6492 u92 92),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7836,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3420⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R (R Z5534 u26 26) u90 90) u96 96),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1834,(R (R Z6820 u68 68) u92 92),Z1834,Z1834⟩,Z2765,Z3663⟩,⟨⟨(R (R Z616 u68 68) u92 92),Z5756,(R (R Z616 u68 68) u92 92),(R (R Z616 u68 68) u92 92)⟩,⟨Z2135,Z7136,Z2135,Z2135⟩,(R u127 Z3061 127),Z3842⟩,⟨⟨(R u15 Z763 15),(R (R Z6040 u70 70) u83 83),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2278,(R (R (R Z7667 u40 40) u92 92) u104 104),Z2278,Z2278⟩,(R u63 Z3233 63),(R (R (R Z4822 u26 26) u72 72) u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5173 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1628 u24 24),Z6566,(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R Z2501 u104 104),Z3505⟩,⟨⟨(R u65 Z452 65),(R (R Z5551 u26 26) u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1906,(R (R (R (R Z6866 u40 40) u68 68) u104 104) u116 116),Z1906,Z1906⟩,(R (R Z2883 u24 24) u40 40),Z3708⟩,⟨⟨(R u79 Z658 79),Z5807,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z2153,(R (R Z7342 u83 83) u92 92),Z2153,Z2153⟩,Z3109,Z3879⟩,⟨⟨Z1038,(R (R Z6248 u83 83) u92 92),Z1038,Z1038⟩,⟨Z2326,(R (R (R Z7713 u40 40) u94 94) u104 104),Z2326,Z2326⟩,(R u127 Z3263 127),(R (R Z4967 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z5426 u26 26) u87 87) u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1737,(R (R Z6634 u40 40) u104 104),Z1737,Z1737⟩,(R u49 Z2542 49),Z3559⟩,⟨⟨(R u15 Z513 15),(R (R (R Z5568 u26 26) u90 90) u106 106),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1943,(R (R (R (R Z6975 u40 40) u70 70) u92 92) u104 104),Z1943,Z1943⟩,(R u113 Z2956 113),Z3756⟩,⟨⟨Z704,Z5859,Z704,Z704⟩,⟨Z2236,(R (R (R Z7468 u40 40) u85 85) u104 104),Z2236,Z2236⟩,(R u127 Z3152 127),(R (R (R Z4315 u26 26) u87 87) u90 90)⟩,⟨⟨(R (R Z1286 u81 81) u90 90),(R Z6310 u85 85),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2355,(R (R Z7753 u40 40) u104 104),Z2355,Z2355⟩,Z3317,Z5015⟩⟩,⟨⟨⟨(R Z273 u22 22),(R (R (R Z5518 u26 26) u90 90) u120 120),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1801,Z6660,Z1801,Z1801⟩,Z2653,Z3618⟩,⟨⟨Z567,(R (R (R Z5585 u26 26) u90 90) u120 120),Z567,Z567⟩,⟨Z2022,(R (R (R Z7016 u40 40) u70 70) u104 104),Z2022,Z2022⟩,(R (R (R Z3017 u90 90) u106 106) u114 114),Z3795⟩,⟨⟨(R u79 Z744 79),(R Z5990 u68 68),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2253,(R (R (R Z7616 u40 40) u104 104) u118 118),Z2253,Z2253⟩,Z3195,(R (R (R Z4737 u26 26) u72 72) u90 90)⟩,⟨⟨Z1401,(R (R Z6422 u40 40) u104 104),Z1401,Z1401⟩,⟨Z2372,(R (R (R Z7801 u40 40) u104 104) u118 118),Z2372,Z2372⟩,Z3359,Z5056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z5152,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1503,(R (R (R Z6508 u40 40) u94 94) u104 104),Z1503,Z1503⟩,(R u127 (R u79 Z2437 79) 127),Z3451⟩,⟨⟨(R u1 Z415 1),(R (R (R Z5538 u26 26) u90 90) u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R (R Z6832 u40 40) u68 68) u94 94) u104 104),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,(R Z2778 u22 22),Z3670⟩,⟨⟨(R u15 Z620 15),(R Z5769 u106 106),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z2140,(R (R Z7154 u40 40) u104 104),Z2140,Z2140⟩,Z3079,Z3858⟩,⟨⟨(R u15 Z767 15),(R (R Z6058 u70 70) u94 94),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2288,(R (R (R (R Z7671 u40 40) u92 92) u104 104) u118 118),Z2288,Z2288⟩,(R u63 Z3247 63),(R Z4828 u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5179,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6576 u40 40) u104 104),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R Z2505 u104 104),Z3521⟩,⟨⟨Z466,(R (R Z5555 u26 26) u90 90),Z466,Z466⟩,⟨Z1920,(R (R Z6878 u68 68) u116 116),Z1920,Z1920⟩,(R u49 Z2921 49),Z3719⟩,⟨⟨Z671,(R Z5838 u106 106),Z671,Z671⟩,⟨Z2158,(R (R (R Z7378 u40 40) u83 83) u104 104),Z2158,Z2158⟩,(R (R Z3121 u92 92) u116 116),Z3883⟩,⟨⟨(R Z1153 u24 24),(R (R (R Z6266 u40 40) u83 83) u104 104),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2342,(R (R (R Z7717 u40 40) u94 94) u104 104),Z2342,Z2342⟩,(R u63 Z3267 63),(R (R Z4971 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R (R Z5430 u26 26) u87 87) u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1765,(R (R Z6640 u40 40) u104 104),Z1765,Z1765⟩,(R u49 Z2547 49),Z3578⟩,⟨⟨(R u15 Z524 15),(R (R Z5572 u26 26) u90 90),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R (R Z1972 u70 70) u104 104),(R (R Z6981 u70 70) u92 92),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,Z2971,Z3761⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R (R Z5926 u40 40) u104 104),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨Z2241,(R (R (R Z7473 u40 40) u85 85) u104 104),Z2241,Z2241⟩,(R u127 Z3163 127),(R (R Z4383 u26 26) u90 90)⟩,⟨⟨Z1349,(R (R (R Z6323 u40 40) u85 85) u104 104),Z1349,Z1349⟩,⟨Z2359,Z7762,Z2359,Z2359⟩,Z3323,(R Z5036 u106 106)⟩⟩,⟨⟨⟨(R u15 Z308 15),(R (R Z5522 u26 26) u90 90),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1813,(R (R Z6702 u116 116) u118 118),Z1813,Z1813⟩,(R Z2670 u20 20),Z3633⟩,⟨⟨Z580,Z5611,Z580,Z580⟩,⟨(R Z2028 u104 104),(R (R (R (R Z7020 u40 40) u70 70) u104 104) u118 118),(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u63 Z3025 63),Z3813⟩,⟨⟨(R u79 Z748 79),(R Z6000 u68 68),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2257,(R (R (R Z7641 u92 92) u94 94) u118 118),Z2257,Z2257⟩,Z3200,(R (R (R Z4754 u26 26) u72 72) u90 90)⟩,⟨⟨(R (R Z1418 u20 20) u26 26),(R Z6444 u118 118),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨Z2382,(R (R Z7819 u40 40) u104 104),Z2382,Z2382⟩,Z3378,(R (R Z5103 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5159,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1521 u22 22) u26 26),Z6540,(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,Z2454,Z3458⟩,⟨⟨(R u65 Z434 65),(R (R Z5542 u26 26) u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1873,(R Z6844 u68 68),Z1873,Z1873⟩,(R u63 Z2814 63),Z3684⟩,⟨⟨(R u15 Z631 15),Z5777,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z2144,Z7158,Z2144,Z2144⟩,Z3087,Z3864⟩,⟨⟨(R u79 Z791 79),(R (R Z6090 u70 70) u116 116),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z2294 u106 106),(R (R (R Z7685 u92 92) u116 116) u118 118),(R Z2294 u106 106),(R Z2294 u106 106)⟩,(R u127 Z3251 127),(R (R Z4888 u72 72) u106 106)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),(R (R (R Z5418 u26 26) u87 87) u90 90),(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6612,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2519 49),Z3538⟩,⟨⟨(R Z483 u26 26),(R (R (R Z5559 u26 26) u90 90) u106 106),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1929,(R Z6900 u70 70),Z1929,Z1929⟩,(R u49 Z2932 49),Z3725⟩,⟨⟨Z689,(R Z5843 u106 106),Z689,Z689⟩,⟨Z2191,(R (R (R Z7423 u85 85) u92 92) u94 94),Z2191,Z2191⟩,(R u63 Z3125 63),(R (R Z4065 u26 26) u90 90)⟩,⟨⟨(R Z1256 u26 26),(R Z6280 u83 83),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2347,(R (R Z7741 u40 40) u104 104),Z2347,Z2347⟩,(R u63 Z3271 63),(R (R Z4975 u26 26) u90 90)⟩⟩,⟨⟨⟨Z249,(R Z5505 u87 87),Z249,Z249⟩,⟨Z1787,(R (R (R Z6646 u40 40) u104 104) u118 118),Z1787,Z1787⟩,(R u49 Z2597 49),Z3591⟩,⟨⟨(R u79 Z544 79),(R (R Z5577 u26 26) u90 90),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),(R Z6995 u70 70),(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,(R Z2987 u26 26),Z3765⟩,⟨⟨(R u15 Z728 15),(R (R Z5970 u68 68) u85 85),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2245,(R (R Z7590 u40 40) u104 104),Z2245,Z2245⟩,Z3175,(R (R (R Z4393 u26 26) u90 90) u106 106)⟩,⟨⟨Z1356,(R Z6332 u85 85),Z1356,Z1356⟩,⟨Z2363,(R (R Z7776 u40 40) u104 104),Z2363,Z2363⟩,Z3328,(R Z5041 u106 106)⟩⟩,⟨⟨⟨(R u15 Z320 15),(R (R Z5526 u26 26) u90 90),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1818,(R (R (R Z6720 u68 68) u70 70) u94 94),Z1818,Z1818⟩,(R u49 Z2706 49),Z3641⟩,⟨⟨Z588,Z5663,Z588,Z588⟩,⟨Z2104,Z7102,Z2104,Z2104⟩,(R u63 Z3036 63),Z3823⟩,⟨⟨(R u79 Z752 79),(R Z6006 u68 68),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2261,(R Z7646 u92 92),Z2261,Z2261⟩,Z3209,(R (R (R Z4814 u26 26) u72 72) u90 90)⟩,⟨⟨Z1455,(R (R (R Z6465 u40 40) u92 92) u104 104),Z1455,Z1455⟩,⟨Z2389,(R (R (R Z7825 u40 40) u104 104) u118 118),Z2389,Z2389⟩,Z3394,(R (R Z5107 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5166,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6548,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R Z2478 u40 40),Z3467⟩,⟨⟨(R u65 Z446 65),(R (R Z5546 u26 26) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1896,(R (R (R Z6856 u40 40) u68 68) u104 104),Z1896,Z1896⟩,(R u127 Z2849 127),Z3699⟩,⟨⟨(R u79 Z647 79),(R Z5797 u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z2148,(R Z7165 u118 118),Z2148,Z2148⟩,Z3093,Z3874⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z6143 u40 40) u104 104),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2316,(R Z7692 u94 94),Z2316,Z2316⟩,(R u127 Z3255 127),(R (R (R Z4952 u26 26) u87 87) u90 90)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z5422 u26 26) u87 87) u90 90),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1712,(R (R Z6630 u40 40) u104 104),Z1712,Z1712⟩,(R u113 Z2531 113),Z3543⟩,⟨⟨(R (R (R Z509 u66 66) u90 90) u106 106),(R (R (R Z5563 u26 26) u90 90) u120 120),(R (R (R Z509 u66 66) u90 90) u106 106),(R (R (R Z509 u66 66) u90 90) u106 106)⟩,⟨Z1933,(R (R Z6959 u70 70) u92 92),Z1933,Z1933⟩,(R u113 Z2947 113),Z3739⟩,⟨⟨Z694,(R Z5849 u106 106),Z694,Z694⟩,⟨Z2214,(R (R (R (R Z7437 u40 40) u85 85) u94 94) u104 104),Z2214,Z2214⟩,(R u63 Z3136 63),(R (R Z4133 u26 26) u90 90)⟩,⟨⟨Z1277,(R (R Z6303 u85 85) u92 92),Z1277,Z1277⟩,⟨Z2351,(R (R Z7749 u40 40) u104 104),Z2351,Z2351⟩,(R u127 Z3291 127),Z4981⟩⟩,⟨⟨⟨Z262,(R (R Z5512 u26 26) u90 90),Z262,Z262⟩,⟨Z1797,(R (R Z6650 u40 40) u104 104),Z1797,Z1797⟩,(R u113 Z2632 113),Z3614⟩,⟨⟨(R u79 Z555 79),(R (R (R Z5581 u26 26) u90 90) u120 120),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z2001 u40 40),(R (R (R Z7002 u40 40) u70 70) u104 104),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R (R Z3012 u106 106) u114 114),Z3773⟩,⟨⟨(R u15 Z735 15),(R (R Z5982 u68 68) u92 92),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2249,(R (R Z7612 u40 40) u104 104),Z2249,Z2249⟩,Z3186,(R (R Z4413 u26 26) u90 90)⟩,⟨⟨(R (R Z1389 u83 83) u92 92),(R Z6348 u85 85),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2367,(R Z7788 u116 116),Z2367,Z2367⟩,Z3352,Z5046⟩⟩,⟨⟨⟨Z354,(R (R Z5530 u26 26) u90 90),Z354,Z354⟩,⟨Z1826,(R (R (R Z6781 u68 68) u85 85) u92 92),Z1826,Z1826⟩,(R u113 Z2743 113),Z3647⟩,⟨⟨(R (R Z612 u68 68) u92 92),(R Z5749 u96 96),(R (R Z612 u68 68) u92 92),(R (R Z612 u68 68) u92 92)⟩,⟨(R Z2130 u106 106),(R (R (R Z7121 u40 40) u94 94) u104 104),(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R u127 Z3050 127),Z3829⟩,⟨⟨(R u15 Z759 15),(R (R Z6018 u68 68) u116 116),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2274,(R Z7651 u92 92),Z2274,Z2274⟩,(R (R Z3227 u94 94) u118 118),(R (R (R Z4818 u26 26) u72 72) u90 90)⟩,⟨⟨Z1467,(R Z6472 u92 92),Z1467,Z1467⟩,⟨(R Z2396 u106 106),(R (R Z7829 u40 40) u104 104),(R Z2396 u106 106),(R Z2396 u106 106)⟩,Z3412,(R (R Z5111 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5138 u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z6496 u94 94),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7845,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3434⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R (R (R Z5535 u26 26) u90 90) u96 96) u106 106),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1838,(R (R (R (R Z6822 u40 40) u68 68) u92 92) u104 104),Z1838,Z1838⟩,Z2767,Z3665⟩,⟨⟨(R (R Z617 u68 68) u92 92),Z5757,(R (R Z617 u68 68) u92 92),(R (R Z617 u68 68) u92 92)⟩,⟨Z2137,(R (R Z7138 u40 40) u104 104),Z2137,Z2137⟩,(R u127 Z3062 127),Z3847⟩,⟨⟨(R u15 Z764 15),(R (R Z6042 u70 70) u85 85),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2285,(R (R (R Z7668 u40 40) u92 92) u104 104),Z2285,Z2285⟩,(R u63 Z3237 63),(R (R (R (R Z4823 u26 26) u72 72) u90 90) u120 120)⟩⟩,⟨⟨⟨Z88,(R Z5174 u106 106),Z88,Z88⟩,⟨Z1629,Z6568,Z1629,Z1629⟩,(R Z2502 u104 104),Z3506⟩,⟨⟨Z455,(R (R (R Z5552 u26 26) u90 90) u106 106),Z455,Z455⟩,⟨Z1912,(R (R (R (R Z6867 u40 40) u68 68) u104 104) u118 118),Z1912,Z1912⟩,(R (R Z2884 u24 24) u40 40),Z3710⟩,⟨⟨(R u79 Z659 79),(R Z5818 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z2154,(R (R (R (R Z7346 u40 40) u83 83) u94 94) u104 104),Z2154,Z2154⟩,(R Z3118 u116 116),Z3880⟩,⟨⟨(R Z1046 u22 22),(R Z6256 u83 83),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2327,(R (R (R Z7714 u40 40) u94 94) u104 104),Z2327,Z2327⟩,Z3264,(R (R (R Z4968 u26 26) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R Z5427 u26 26) u87 87) u90 90),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1760 u66 66) u106 106),(R (R Z6635 u40 40) u104 104),(R (R Z1760 u66 66) u106 106),(R (R Z1760 u66 66) u106 106)⟩,(R u49 Z2543 49),Z3561⟩,⟨⟨(R u15 Z517 15),(R (R (R (R Z5569 u26 26) u90 90) u106 106) u120 120),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1944,(R (R Z6976 u70 70) u92 92),Z1944,Z1944⟩,(R u113 Z2958 113),Z3758⟩,⟨⟨Z710,Z5865,Z710,Z710⟩,⟨Z2237,(R (R (R Z7469 u40 40) u85 85) u104 104),Z2237,Z2237⟩,(R u127 Z3153 127),(R (R (R Z4377 u26 26) u90 90) u96 96)⟩,⟨⟨(R Z1287 u81 81),(R Z6312 u85 85),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2356,Z7754,Z2356,Z2356⟩,Z3318,Z5017⟩⟩,⟨⟨⟨Z300,(R (R Z5519 u26 26) u90 90),Z300,Z300⟩,⟨Z1808,Z6672,Z1808,Z1808⟩,Z2658,Z3619⟩,⟨⟨Z573,(R (R Z5586 u26 26) u90 90),Z573,Z573⟩,⟨(R Z2024 u104 104),(R (R (R Z7017 u40 40) u70 70) u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3018,Z3799⟩,⟨⟨(R u79 Z745 79),(R Z5992 u68 68),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2254,(R (R Z7617 u40 40) u104 104),Z2254,Z2254⟩,Z3196,(R (R Z4740 u72 72) u96 96)⟩,⟨⟨Z1404,(R (R Z6423 u40 40) u104 104),Z1404,Z1404⟩,⟨Z2376,(R (R Z7802 u40 40) u104 104),Z2376,Z2376⟩,Z3372,(R (R (R Z5088 u26 26) u87 87) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5153,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1504,(R (R Z6522 u94 94) u116 116),Z1504,Z1504⟩,(R u127 (R u79 Z2443 79) 127),Z3452⟩,⟨⟨(R u1 Z423 1),(R (R (R (R Z5539 u26 26) u90 90) u96 96) u120 120),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R Z6839 u68 68),(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,(R Z2779 u22 22),Z3680⟩,⟨⟨(R u15 Z621 15),(R Z5770 u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z2141,(R (R (R Z7155 u40 40) u104 104) u116 116),Z2141,Z2141⟩,Z3080,Z3860⟩,⟨⟨(R u15 Z768 15),(R (R (R Z6074 u40 40) u70 70) u104 104),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2289 u106 106),(R (R (R Z7672 u40 40) u92 92) u104 104),(R Z2289 u106 106),(R Z2289 u106 106)⟩,(R u127 Z3248 127),(R (R Z4849 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5183,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6603 u40 40) u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2509 49),Z3522⟩,⟨⟨Z472,(R (R (R Z5556 u26 26) u90 90) u120 120),Z472,Z472⟩,⟨Z1922,(R Z6891 u70 70),Z1922,Z1922⟩,(R u49 Z2927 49),Z3721⟩,⟨⟨Z677,(R Z5839 u106 106),Z677,Z677⟩,⟨Z2159,(R (R (R (R Z7380 u40 40) u83 83) u104 104) u116 116),Z2159,Z2159⟩,(R (R Z3122 u92 92) u116 116),Z3884⟩,⟨⟨(R Z1154 u24 24),(R (R (R Z6268 u40 40) u83 83) u104 104),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2343,(R (R Z7734 u40 40) u104 104),Z2343,Z2343⟩,(R u63 Z3268 63),(R (R (R Z4972 u26 26) u90 90) u106 106)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5456 u87 87) u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1770,(R (R (R Z6642 u40 40) u104 104) u116 116),Z1770,Z1770⟩,(R u49 Z2549 49),Z3581⟩,⟨⟨(R u15 Z531 15),(R (R Z5573 u26 26) u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R (R Z6985 u40 40) u70 70) u94 94) u104 104),(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,Z2977,Z3762⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R (R Z5954 u68 68) u70 70),(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨Z2242,(R (R (R Z7571 u40 40) u92 92) u104 104),Z2242,Z2242⟩,(R u127 Z3164 127),(R (R Z4385 u26 26) u90 90)⟩,⟨⟨Z1350,(R (R (R Z6324 u40 40) u85 85) u104 104),Z1350,Z1350⟩,⟨Z2360,(R Z7763 u116 116),Z2360,Z2360⟩,Z3324,(R Z5037 u106 106)⟩⟩,⟨⟨⟨(R u15 Z309 15),(R (R Z5523 u26 26) u90 90),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1814,(R Z6706 u116 116),Z1814,Z1814⟩,(R Z2671 u20 20),Z3635⟩,⟨⟨Z581,(R Z5637 u106 106),Z581,Z581⟩,⟨Z2083,(R (R (R Z7021 u40 40) u70 70) u104 104),Z2083,Z2083⟩,(R u63 Z3030 63),Z3814⟩,⟨⟨(R u79 Z749 79),(R (R (R Z6002 u40 40) u68 68) u104 104),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2258,(R (R Z7642 u92 92) u94 94),Z2258,Z2258⟩,Z3201,(R Z4758 u72 72)⟩,⟨⟨Z1447,Z6448,Z1447,Z1447⟩,⟨Z2383,(R (R (R Z7820 u40 40) u104 104) u116 116),Z2383,Z2383⟩,Z3380,(R (R (R Z5104 u26 26) u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5160,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R Z6542 u40 40) u104 104),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,(R Z2475 u40 40),Z3460⟩,⟨⟨(R u65 Z437 65),(R (R Z5543 u26 26) u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1892,(R (R (R Z6849 u40 40) u68 68) u104 104),Z1892,Z1892⟩,(R u63 Z2815 63),Z3686⟩,⟨⟨(R u15 Z634 15),Z5779,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z2145,Z7162,Z2145,Z2145⟩,Z3089,Z3866⟩,⟨⟨(R (R Z810 u72 72) u96 96),(R (R Z6094 u70 70) u118 118),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z2295,(R (R Z7686 u92 92) u116 116),Z2295,Z2295⟩,(R u127 Z3252 127),(R Z4900 u72 72)⟩⟩,⟨⟨⟨Z146,(R (R (R Z5419 u26 26) u87 87) u90 90),Z146,Z146⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6616,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2522 49),Z3539⟩,⟨⟨(R Z484 u26 26),(R (R Z5560 u26 26) u90 90),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1930,(R (R (R (R Z6925 u40 40) u70 70) u83 83) u104 104),Z1930,Z1930⟩,(R u113 Z2940 113),Z3726⟩,⟨⟨Z690,(R Z5845 u106 106),Z690,Z690⟩,⟨Z2203,(R (R (R (R Z7427 u40 40) u85 85) u92 92) u104 104),Z2203,Z2203⟩,(R u63 Z3126 63),(R (R Z4067 u26 26) u90 90)⟩,⟨⟨(R Z1259 u26 26),(R Z6292 u83 83),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2348,Z7744,Z2348,Z2348⟩,(R u63 Z3272 63),(R (R (R Z4976 u26 26) u90 90) u120 120)⟩⟩,⟨⟨⟨Z251,(R (R Z5509 u26 26) u90 90),Z251,Z251⟩,⟨Z1788,(R (R (R Z6647 u40 40) u104 104) u118 118),Z1788,Z1788⟩,(R u49 Z2598 49),Z3601⟩,⟨⟨(R u79 Z545 79),(R (R (R Z5578 u26 26) u90 90) u120 120),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1977,(R Z6997 u70 70),Z1977,Z1977⟩,(R Z2989 u26 26),Z3767⟩,⟨⟨(R u15 Z731 15),(R (R Z5972 u68 68) u85 85),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2246,Z7592,Z2246,Z2246⟩,Z3177,(R (R (R Z4395 u26 26) u90 90) u106 106)⟩,⟨⟨Z1364,(R Z6336 u85 85),Z1364,Z1364⟩,⟨Z2364,(R (R (R Z7779 u40 40) u104 104) u116 116),Z2364,Z2364⟩,Z3335,Z5042⟩⟩,⟨⟨⟨(R u79 Z341 79),(R (R Z5527 u26 26) u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1820,(R (R (R (R Z6724 u40 40) u68 68) u70 70) u104 104),Z1820,Z1820⟩,(R u49 Z2707 49),Z3642⟩,⟨⟨Z590,Z5700,Z590,Z590⟩,⟨Z2105,(R (R (R Z7111 u40 40) u92 92) u104 104),Z2105,Z2105⟩,(R u63 Z3037 63),Z3826⟩,⟨⟨(R u79 Z753 79),(R Z6008 u68 68),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2262,(R Z7648 u92 92),Z2262,Z2262⟩,Z3215,(R (R (R (R Z4815 u26 26) u72 72) u90 90) u96 96)⟩,⟨⟨Z1456,(R (R (R Z6466 u40 40) u92 92) u104 104),Z1456,Z1456⟩,⟨Z2390,(R (R Z7826 u40 40) u104 104),Z2390,Z2390⟩,Z3395,(R (R (R Z5108 u26 26) u90 90) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5167,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6552,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R Z2479 u40 40),Z3498⟩,⟨⟨(R u65 Z447 65),(R (R Z5547 u26 26) u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1899,(R (R (R Z6863 u40 40) u68 68) u104 104),Z1899,Z1899⟩,(R (R Z2855 u87 87) u120 120),Z3701⟩,⟨⟨(R u79 Z648 79),(R Z5798 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z2150,Z7166,Z2150,Z2150⟩,Z3094,Z3875⟩,⟨⟨Z935,(R (R Z6144 u40 40) u104 104),Z935,Z935⟩,⟨Z2317,(R (R (R Z7698 u40 40) u94 94) u104 104),Z2317,Z2317⟩,(R u127 Z3256 127),(R Z4957 u87 87)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R (R Z5423 u26 26) u87 87) u90 90),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1723,(R (R Z6631 u40 40) u104 104),Z1723,Z1723⟩,(R u113 Z2534 113),Z3553⟩,⟨⟨(R (R (R Z510 u66 66) u90 90) u106 106),(R (R Z5565 u26 26) u90 90),(R (R (R Z510 u66 66) u90 90) u106 106),(R (R (R Z510 u66 66) u90 90) u106 106)⟩,⟨Z1934,(R (R (R Z6964 u40 40) u70 70) u104 104),Z1934,Z1934⟩,(R u113 Z2952 113),Z3742⟩,⟨⟨Z695,(R (R Z5851 u106 106) u120 120),Z695,Z695⟩,⟨Z2217,(R (R (R Z7446 u40 40) u85 85) u104 104),Z2217,Z2217⟩,(R u63 Z3137 63),(R (R Z4135 u26 26) u90 90)⟩,⟨⟨(R (R Z1282 u81 81) u90 90),(R (R Z6304 u85 85) u92 92),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2352,(R (R Z7750 u40 40) u104 104),Z2352,Z2352⟩,(R u127 Z3293 127),(R Z5008 u96 96)⟩⟩,⟨⟨⟨(R Z270 u22 22),(R (R (R Z5514 u26 26) u90 90) u106 106),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1798,(R (R Z6651 u40 40) u104 104),Z1798,Z1798⟩,(R u113 Z2634 113),Z3615⟩,⟨⟨(R u79 Z556 79),(R (R Z5582 u26 26) u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z2002 u40 40),(R (R (R Z7009 u40 40) u70 70) u104 104),(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R (R Z3013 u90 90) u114 114),Z3774⟩,⟨⟨(R u15 Z741 15),(R (R Z5984 u68 68) u92 92),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2250,(R (R Z7613 u40 40) u104 104),Z2250,Z2250⟩,Z3191,(R (R Z4415 u26 26) u90 90)⟩,⟨⟨(R Z1390 u92 92),Z6410,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2368,(R Z7791 u116 116),Z2368,Z2368⟩,Z3353,Z5052⟩⟩,⟨⟨⟨Z364,(R (R Z5531 u26 26) u90 90),Z364,Z364⟩,⟨Z1828,(R (R Z6806 u68 68) u92 92),Z1828,Z1828⟩,Z2755,Z3649⟩,⟨⟨(R Z613 u68 68),(R Z5752 u96 96),(R Z613 u68 68),(R Z613 u68 68)⟩,⟨(R Z2131 u106 106),(R (R Z7130 u40 40) u104 104),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u127 Z3051 127),Z3830⟩,⟨⟨(R u15 Z760 15),(R (R Z6022 u68 68) u118 118),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2275,(R (R Z7657 u92 92) u116 116),Z2275,Z2275⟩,(R (R Z3228 u94 94) u118 118),(R (R (R (R Z4819 u26 26) u72 72) u90 90) u106 106)⟩,⟨⟨Z1470,(R Z6474 u92 92),Z1470,Z1470⟩,⟨(R Z2397 u106 106),(R (R (R (R Z7830 u40 40) u104 104) u116 116) u118 118),(R Z2397 u106 106),(R Z2397 u106 106)⟩,Z3413,(R (R (R Z5112 u26 26) u90 90) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5148,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1496 u94 94),(R (R (R Z6506 u40 40) u94 94) u104 104),(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u63 (R u15 Z2420 15) 63),Z3437⟩,⟨⟨Z406,(R (R (R Z5536 u26 26) u90 90) u96 96),Z406,Z406⟩,⟨(R Z1840 u40 40),(R (R (R Z6826 u68 68) u92 92) u116 116),(R Z1840 u40 40),(R Z1840 u40 40)⟩,(R Z2776 u22 22),Z3666⟩,⟨⟨Z618,(R Z5758 u120 120),Z618,Z618⟩,⟨Z2138,(R (R Z7145 u40 40) u104 104),Z2138,Z2138⟩,(R u127 Z3063 127),Z3848⟩,⟨⟨(R u15 Z765 15),(R Z6050 u70 70),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2286,(R (R (R Z7669 u40 40) u92 92) u104 104),Z2286,Z2286⟩,(R u63 Z3238 63),(R (R (R Z4824 u26 26) u72 72) u90 90)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5177 u106 106),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1630 u24 24),(R (R Z6574 u40 40) u104 104),(R Z1630 u24 24),(R Z1630 u24 24)⟩,Z2503,Z3517⟩,⟨⟨Z459,(R (R Z5553 u26 26) u90 90),Z459,Z459⟩,⟨Z1918,(R (R (R Z6868 u40 40) u68 68) u104 104),Z1918,Z1918⟩,Z2912,Z3716⟩,⟨⟨(R u79 Z660 79),(R Z5822 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2155,(R (R (R Z7355 u40 40) u83 83) u104 104),Z2155,Z2155⟩,(R (R Z3119 u92 92) u116 116),Z3881⟩,⟨⟨(R Z1048 u22 22),(R Z6260 u83 83),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2329,(R (R (R (R Z7715 u40 40) u94 94) u104 104) u116 116),Z2329,Z2329⟩,(R u63 Z3265 63),(R (R Z4969 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R (R (R Z5428 u26 26) u87 87) u90 90) u120 120),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R (R Z1762 u66 66) u106 106) u114 114),(R (R Z6636 u40 40) u104 104),(R (R (R Z1762 u66 66) u106 106) u114 114),(R (R (R Z1762 u66 66) u106 106) u114 114)⟩,(R u49 Z2544 49),Z3572⟩,⟨⟨(R u15 Z518 15),(R (R (R Z5570 u26 26) u90 90) u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1955,(R (R (R Z6979 u70 70) u92 92) u116 116),Z1955,Z1955⟩,Z2965,Z3759⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R Z5870 u120 120),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨Z2238,(R (R (R Z7470 u40 40) u85 85) u104 104),Z2238,Z2238⟩,(R u127 Z3154 127),(R (R (R Z4379 u26 26) u90 90) u96 96)⟩,⟨⟨Z1341,(R Z6316 u85 85),Z1341,Z1341⟩,⟨Z2357,Z7758,Z2357,Z2357⟩,Z3319,Z5019⟩⟩,⟨⟨⟨(R u15 Z302 15),(R (R Z5520 u26 26) u90 90),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1810,Z6688,Z1810,Z1810⟩,Z2659,Z3620⟩,⟨⟨Z574,(R Z5587 u96 96),Z574,Z574⟩,⟨(R Z2025 u104 104),(R (R (R Z7018 u40 40) u70 70) u104 104),(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u63 Z3019 63),Z3800⟩,⟨⟨(R u79 Z746 79),(R Z5994 u68 68),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2255,(R (R Z7633 u92 92) u94 94),Z2255,Z2255⟩,Z3197,(R Z4747 u72 72)⟩,⟨⟨Z1413,(R (R Z6424 u40 40) u104 104),Z1413,Z1413⟩,⟨Z2377,(R Z7813 u118 118),Z2377,Z2377⟩,Z3373,(R Z5092 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5155,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1510,(R (R Z6526 u94 94) u118 118),Z1510,Z1510⟩,(R u127 (R u79 Z2446 79) 127),Z3455⟩,⟨⟨(R u1 Z424 1),(R (R (R Z5540 u26 26) u90 90) u96 96),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z6841 u40 40) u68 68) u104 104),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,Z2806,Z3682⟩,⟨⟨(R u15 Z622 15),(R Z5772 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z2142,(R (R (R Z7156 u40 40) u104 104) u118 118),Z2142,Z2142⟩,Z3085,Z3861⟩,⟨⟨(R u79 Z785 79),(R (R (R Z6075 u40 40) u70 70) u104 104),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z2290 u106 106),(R Z7674 u92 92),(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R u127 Z3249 127),(R (R Z4855 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5186,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6604 u40 40) u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2510 49),Z3524⟩,⟨⟨Z474,(R (R Z5557 u26 26) u90 90),Z474,Z474⟩,⟨Z1923,(R (R (R Z6894 u40 40) u70 70) u104 104),Z1923,Z1923⟩,(R u49 Z2929 49),Z3722⟩,⟨⟨Z679,(R Z5841 u106 106),Z679,Z679⟩,⟨Z2162,(R (R (R (R Z7381 u40 40) u83 83) u104 104) u118 118),Z2162,Z2162⟩,(R (R Z3123 u92 92) u116 116),Z3885⟩,⟨⟨Z1235,(R Z6272 u83 83),Z1235,Z1235⟩,⟨Z2344,Z7736,Z2344,Z2344⟩,(R u63 Z3269 63),(R (R Z4973 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z5484 u87 87),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1782,(R (R (R Z6643 u40 40) u104 104) u116 116),Z1782,Z1782⟩,Z2594,Z3585⟩,⟨⟨(R u79 Z539 79),(R (R (R Z5574 u26 26) u90 90) u120 120),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),(R Z6993 u70 70),(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,Z2982,Z3763⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R Z5958 u68 68),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨Z2243,(R (R Z7576 u92 92) u118 118),Z2243,Z2243⟩,(R u127 Z3165 127),(R (R Z4387 u26 26) u90 90)⟩,⟨⟨Z1351,(R Z6326 u85 85),Z1351,Z1351⟩,⟨Z2361,(R Z7764 u118 118),Z2361,Z2361⟩,Z3325,(R Z5038 u106 106)⟩⟩,⟨⟨⟨(R u15 Z314 15),(R (R Z5524 u26 26) u90 90),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1815,(R Z6710 u118 118),Z1815,Z1815⟩,(R u49 Z2701 49),Z3637⟩,⟨⟨Z585,Z5639,Z585,Z585⟩,⟨Z2084,(R Z7026 u70 70),Z2084,Z2084⟩,(R u63 Z3031 63),Z3816⟩,⟨⟨(R u79 Z750 79),(R (R (R Z6003 u40 40) u68 68) u104 104),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2259,(R Z7643 u92 92),Z2259,Z2259⟩,Z3202,(R (R (R (R Z4799 u26 26) u72 72) u87 87) u90 90)⟩,⟨⟨Z1452,(R (R Z6450 u92 92) u94 94),Z1452,Z1452⟩,⟨Z2384,(R (R (R Z7821 u40 40) u104 104) u118 118),Z2384,Z2384⟩,Z3392,(R (R Z5105 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z5161,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6543 u40 40) u104 104),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R Z2476 u40 40),Z3464⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5544 u26 26) u90 90) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1893,(R Z6851 u68 68),Z1893,Z1893⟩,(R u63 Z2826 63),Z3688⟩,⟨⟨(R u79 Z645 79),Z5784,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z2146,Z7163,Z2146,Z2146⟩,Z3091,Z3868⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z6098 u70 70),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2300,(R (R Z7687 u92 92) u118 118),Z2300,Z2300⟩,(R u127 Z3253 127),(R (R Z4907 u26 26) u90 90)⟩⟩,⟨⟨⟨Z152,(R (R (R (R Z5420 u26 26) u87 87) u90 90) u96 96),Z152,Z152⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6628,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u49 Z2524 49),Z3540⟩,⟨⟨Z486,(R (R Z5561 u26 26) u90 90),Z486,Z486⟩,⟨Z1931,(R (R (R Z6934 u70 70) u85 85) u92 92),Z1931,Z1931⟩,(R u113 Z2943 113),Z3733⟩,⟨⟨Z691,(R Z5846 u106 106),Z691,Z691⟩,⟨Z2211,(R (R (R Z7432 u85 85) u92 92) u118 118),Z2211,Z2211⟩,(R u63 Z3127 63),Z4117⟩,⟨⟨(R Z1260 u26 26),(R Z6300 u85 85),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2349,(R Z7746 u118 118),Z2349,Z2349⟩,(R u63 Z3273 63),(R (R Z4977 u26 26) u90 90)⟩⟩,⟨⟨⟨Z258,(R (R (R Z5510 u26 26) u90 90) u96 96),Z258,Z258⟩,⟨Z1789,(R (R (R Z6648 u40 40) u104 104) u118 118),Z1789,Z1789⟩,(R u49 Z2609 49),Z3602⟩,⟨⟨(R u79 Z550 79),(R (R Z5579 u26 26) u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1989,(R (R Z6999 u70 70) u118 118),Z1989,Z1989⟩,(R Z2990 u26 26),Z3769⟩,⟨⟨(R u15 Z732 15),(R Z5978 u68 68),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2247,(R (R Z7598 u40 40) u104 104),Z2247,Z2247⟩,Z3182,(R (R Z4405 u26 26) u90 90)⟩,⟨⟨Z1366,(R (R Z6338 u85 85) u116 116),Z1366,Z1366⟩,⟨Z2365,(R (R (R Z7780 u40 40) u104 104) u118 118),Z2365,Z2365⟩,Z3341,Z5043⟩⟩,⟨⟨⟨(R u79 Z344 79),(R (R Z5528 u26 26) u90 90),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1821,(R (R (R Z6741 u40 40) u68 68) u104 104),Z1821,Z1821⟩,(R u49 Z2719 49),Z3644⟩,⟨⟨Z595,(R Z5708 u96 96),Z595,Z595⟩,⟨Z2109,(R Z7114 u92 92),Z2109,Z2109⟩,(R u127 Z3045 127),Z3827⟩,⟨⟨(R u79 Z755 79),(R Z6012 u68 68),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2264,(R (R Z7649 u92 92) u116 116),Z2264,Z2264⟩,(R Z3224 u118 118),(R (R (R Z4816 u26 26) u72 72) u90 90)⟩,⟨⟨Z1464,(R (R (R Z6467 u40 40) u92 92) u104 104),Z1464,Z1464⟩,⟨Z2394,(R (R (R Z7827 u40 40) u104 104) u116 116),Z2394,Z2394⟩,Z3397,(R (R Z5109 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5168,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6556,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,Z2492,Z3500⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5548 u26 26) u90 90) u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1900,(R (R (R Z6864 u40 40) u68 68) u104 104),Z1900,Z1900⟩,Z2860,Z3703⟩,⟨⟨(R u79 Z656 79),(R Z5801 u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z2151,(R (R (R Z7295 u83 83) u85 85) u92 92),Z2151,Z2151⟩,Z3096,Z3876⟩,⟨⟨(R Z940 u20 20),(R (R Z6236 u83 83) u85 85),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2318,(R (R (R Z7705 u40 40) u94 94) u104 104),Z2318,Z2318⟩,(R u127 Z3257 127),(R Z4965 u87 87)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R (R Z5424 u26 26) u87 87) u90 90) u106 106),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1735,(R (R Z6632 u40 40) u104 104),Z1735,Z1735⟩,(R u113 Z2537 113),Z3555⟩,⟨⟨(R (R (R Z511 u66 66) u90 90) u106 106),(R (R (R Z5566 u26 26) u90 90) u106 106),(R (R (R Z511 u66 66) u90 90) u106 106),(R (R (R Z511 u66 66) u90 90) u106 106)⟩,⟨Z1941,(R (R (R Z6971 u70 70) u92 92) u94 94),Z1941,Z1941⟩,(R u113 Z2953 113),Z3745⟩,⟨⟨Z696,Z5853,Z696,Z696⟩,⟨Z2219,(R Z7448 u85 85),Z2219,Z2219⟩,(R u63 Z3140 63),Z4149⟩,⟨⟨(R (R Z1283 u81 81) u90 90),(R (R Z6306 u85 85) u94 94),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2353,(R (R (R Z7751 u40 40) u104 104) u116 116),Z2353,Z2353⟩,(R u127 Z3296 127),Z5012⟩⟩,⟨⟨⟨(R Z271 u22 22),(R (R Z5516 u26 26) u90 90),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1799,(R (R Z6652 u40 40) u104 104),Z1799,Z1799⟩,(R (R Z2645 u83 83) u116 116),Z3616⟩,⟨⟨(R u79 Z557 79),(R (R Z5583 u26 26) u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z2015,(R Z7012 u70 70),Z2015,Z2015⟩,(R (R (R Z3015 u90 90) u106 106) u114 114),Z3793⟩,⟨⟨(R u79 Z742 79),(R (R Z5986 u68 68) u94 94),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2251,(R (R Z7614 u40 40) u104 104),Z2251,Z2251⟩,Z3192,(R (R Z4417 u26 26) u90 90)⟩,⟨⟨(R (R Z1392 u83 83) u92 92),Z6412,(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨Z2369,(R (R Z7799 u40 40) u104 104),Z2369,Z2369⟩,Z3355,Z5053⟩⟩,⟨⟨⟨(R (R Z376 u24 24) u40 40),(R (R (R Z5532 u26 26) u90 90) u96 96),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1832,(R (R (R Z6811 u40 40) u68 68) u104 104),Z1832,Z1832⟩,Z2756,Z3654⟩,⟨⟨(R Z614 u92 92),(R Z5754 u106 106),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R Z2133 u106 106),Z7131,(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u127 Z3056 127),Z3831⟩,⟨⟨(R u15 Z761 15),(R Z6026 u68 68),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2276,(R Z7659 u92 92),Z2276,Z2276⟩,(R (R Z3229 u94 94) u118 118),(R (R (R Z4820 u26 26) u72 72) u90 90)⟩,⟨⟨Z1471,(R Z6476 u92 92),Z1471,Z1471⟩,⟨(R Z2399 u106 106),(R (R (R Z7831 u40 40) u104 104) u116 116),(R Z2399 u106 106),(R Z2399 u106 106)⟩,Z3417,(R (R Z5113 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5149,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1497 u85 85) u94 94),(R (R (R Z6507 u40 40) u94 94) u104 104),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,(R u63 (R u15 Z2421 15) 63),Z3439⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5537 u26 26) u90 90) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1846,(R (R Z6828 u68 68) u92 92),Z1846,Z1846⟩,(R Z2777 u22 22),Z3668⟩,⟨⟨(R u15 Z619 15),(R Z5768 u106 106),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z2139,(R (R Z7153 u40 40) u104 104),Z2139,Z2139⟩,Z3071,Z3854⟩,⟨⟨(R u15 Z766 15),(R (R Z6054 u70 70) u92 92),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2287,(R (R (R (R Z7670 u40 40) u92 92) u104 104) u116 116),Z2287,Z2287⟩,(R u63 Z3241 63),(R (R (R Z4825 u26 26) u72 72) u90 90)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5178,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1631 u24 24),(R (R Z6575 u40 40) u104 104),(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R Z2504 u104 104),Z3519⟩,⟨⟨Z463,(R (R Z5554 u26 26) u90 90),Z463,Z463⟩,⟨Z1919,(R (R Z6875 u68 68) u116 116),Z1919,Z1919⟩,(R u49 Z2920 49),Z3718⟩,⟨⟨Z669,Z5828,Z669,Z669⟩,⟨Z2156,(R (R (R Z7363 u40 40) u83 83) u104 104),Z2156,Z2156⟩,(R Z3120 u92 92),Z3882⟩,⟨⟨(R Z1151 u24 24),(R Z6264 u83 83),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2330,(R (R (R (R Z7716 u40 40) u94 94) u104 104) u118 118),Z2330,Z2330⟩,(R u63 Z3266 63),(R (R Z4970 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R (R Z5429 u26 26) u87 87) u90 90),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R (R (R Z1763 u66 66) u106 106) u114 114),(R (R Z6639 u40 40) u104 104),(R (R (R Z1763 u66 66) u106 106) u114 114),(R (R (R Z1763 u66 66) u106 106) u114 114)⟩,(R u49 Z2546 49),Z3575⟩,⟨⟨(R u15 Z519 15),(R (R (R Z5571 u26 26) u90 90) u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z1971 u104 104) u118 118),(R (R (R Z6980 u70 70) u92 92) u118 118),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,Z2966,Z3760⟩,⟨⟨(R Z719 u70 70),(R Z5872 u120 120),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z2240,(R (R (R (R Z7472 u40 40) u85 85) u104 104) u118 118),Z2240,Z2240⟩,(R u127 Z3162 127),(R (R Z4381 u26 26) u90 90)⟩,⟨⟨Z1343,(R (R (R Z6322 u40 40) u85 85) u104 104),Z1343,Z1343⟩,⟨Z2358,(R Z7760 u116 116),Z2358,Z2358⟩,Z3320,Z5021⟩⟩,⟨⟨⟨(R u15 Z305 15),(R (R (R Z5521 u26 26) u90 90) u96 96),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1812,Z6700,Z1812,Z1812⟩,Z2664,Z3632⟩,⟨⟨Z579,Z5608,Z579,Z579⟩,⟨(R Z2027 u104 104),(R (R (R (R Z7019 u40 40) u70 70) u104 104) u116 116),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u63 Z3024 63),Z3810⟩,⟨⟨(R u79 Z747 79),(R Z5996 u68 68),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2256,(R (R (R (R Z7636 u40 40) u92 92) u94 94) u104 104),Z2256,Z2256⟩,Z3198,(R Z4750 u72 72)⟩,⟨⟨(R (R Z1415 u20 20) u26 26),(R Z6442 u118 118),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨Z2378,(R (R Z7818 u40 40) u104 104),Z2378,Z2378⟩,Z3375,(R (R Z5102 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5158 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1516,Z6534,Z1516,Z1516⟩,(R u127 (R u79 Z2447 79) 127),Z3456⟩,⟨⟨(R u1 Z426 1),(R (R (R Z5541 u26 26) u90 90) u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1871,(R Z6843 u68 68),Z1871,Z1871⟩,(R u63 Z2811 63),Z3683⟩,⟨⟨(R u15 Z630 15),Z5775,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z2143,(R (R Z7157 u40 40) u104 104),Z2143,Z2143⟩,Z3086,Z3863⟩,⟨⟨(R u79 Z788 79),(R (R (R Z6076 u40 40) u70 70) u104 104),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z2291 u106 106),(R Z7681 u92 92),(R Z2291 u106 106),(R Z2291 u106 106)⟩,(R u127 Z3250 127),(R Z4866 u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5189,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6608,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2514 49),Z3536⟩,⟨⟨(R Z480 u26 26),(R (R Z5558 u26 26) u90 90),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1924,(R Z6895 u70 70),Z1924,Z1924⟩,(R u49 Z2930 49),Z3724⟩,⟨⟨Z688,(R Z5842 u106 106),Z688,Z688⟩,⟨Z2189,(R (R (R Z7382 u40 40) u83 83) u104 104),Z2189,Z2189⟩,Z3124,Z3886⟩,⟨⟨Z1254,(R Z6276 u83 83),Z1254,Z1254⟩,⟨Z2345,Z7737,Z2345,Z2345⟩,(R u63 Z3270 63),(R (R Z4974 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),(R (R Z5493 u87 87) u106 106),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨Z1786,(R (R (R Z6644 u40 40) u104 104) u116 116),Z1786,Z1786⟩,(R u49 Z2596 49),Z3589⟩,⟨⟨(R u79 Z543 79),(R (R Z5576 u26 26) u90 90),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R (R Z1975 u70 70) u118 118),(R (R (R Z6994 u40 40) u70 70) u104 104),(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,Z2986,Z3764⟩,⟨⟨(R u15 Z726 15),(R (R Z5968 u68 68) u83 83),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2244,(R (R (R Z7581 u40 40) u94 94) u104 104),Z2244,Z2244⟩,(R u127 Z3166 127),(R (R Z4388 u26 26) u90 90)⟩,⟨⟨Z1355,(R Z6328 u85 85),Z1355,Z1355⟩,⟨Z2362,(R (R Z7769 u40 40) u104 104),Z2362,Z2362⟩,Z3326,(R Z5040 u106 106)⟩⟩,⟨⟨⟨(R u15 Z317 15),(R (R (R Z5525 u26 26) u90 90) u106 106),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1817,(R (R (R Z6719 u68 68) u70 70) u92 92),Z1817,Z1817⟩,(R u49 Z2705 49),Z3639⟩,⟨⟨Z587,Z5649,Z587,Z587⟩,⟨Z2099,(R (R Z7032 u70 70) u118 118),Z2099,Z2099⟩,(R u63 Z3035 63),Z3817⟩,⟨⟨(R u79 Z751 79),(R (R (R Z6004 u40 40) u68 68) u104 104),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2260,(R (R (R Z7645 u40 40) u92 92) u104 104),Z2260,Z2260⟩,Z3203,(R (R (R Z4813 u26 26) u72 72) u90 90)⟩,⟨⟨Z1454,(R Z6464 u92 92),Z1454,Z1454⟩,⟨Z2388,(R (R (R Z7824 u40 40) u104 104) u116 116),Z2388,Z2388⟩,Z3393,(R (R Z5106 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5165 u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6544 u40 40) u104 104),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,Z2477,Z3465⟩,⟨⟨(R u65 Z441 65),(R (R Z5545 u26 26) u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1894,(R Z6852 u68 68),Z1894,Z1894⟩,(R u127 Z2846 127),Z3697⟩,⟨⟨(R u79 Z646 79),Z5791,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z2147,(R Z7164 u116 116),Z2147,Z2147⟩,Z3092,Z3873⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z6108 u83 83),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2301,(R (R (R Z7690 u40 40) u94 94) u104 104),Z2301,Z2301⟩,(R u127 Z3254 127),Z4911⟩⟩,⟨⟨⟨Z159,(R (R (R Z5421 u26 26) u87 87) u90 90),Z159,Z159⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6629 u40 40) u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2530 113),Z3542⟩,⟨⟨(R (R Z507 u66 66) u106 106),(R (R Z5562 u26 26) u90 90),(R (R Z507 u66 66) u106 106),(R (R Z507 u66 66) u106 106)⟩,⟨Z1932,(R (R (R (R Z6939 u40 40) u70 70) u85 85) u104 104),Z1932,Z1932⟩,(R u113 Z2946 113),Z3735⟩,⟨⟨Z693,(R Z5848 u106 106),Z693,Z693⟩,⟨Z2212,(R (R Z7433 u85 85) u92 92),Z2212,Z2212⟩,(R u63 Z3128 63),Z4119⟩,⟨⟨Z1273,(R (R Z6302 u85 85) u92 92),Z1273,Z1273⟩,⟨Z2350,(R (R Z7748 u40 40) u104 104),Z2350,Z2350⟩,(R u63 Z3274 63),(R (R Z4978 u26 26) u90 90)⟩⟩,⟨⟨⟨Z260,(R (R Z5511 u26 26) u90 90),Z260,Z260⟩,⟨Z1796,(R (R Z6649 u40 40) u104 104),Z1796,Z1796⟩,(R u49 Z2610 49),Z3613⟩,⟨⟨(R u79 Z551 79),(R (R Z5580 u26 26) u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1990,(R Z7000 u70 70),Z1990,Z1990⟩,Z2992,Z3771⟩,⟨⟨(R u15 Z733 15),(R Z5980 u68 68),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z2248,(R (R Z7605 u40 40) u104 104),Z2248,Z2248⟩,Z3185,(R (R Z4407 u26 26) u90 90)⟩,⟨⟨(R (R Z1388 u83 83) u92 92),(R (R Z6342 u85 85) u118 118),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2366,(R (R Z7781 u40 40) u104 104),Z2366,Z2366⟩,Z3351,Z5045⟩⟩,⟨⟨⟨(R (R Z349 u72 72) u87 87),(R (R (R Z5529 u26 26) u90 90) u120 120),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1822,(R (R (R (R Z6772 u40 40) u68 68) u83 83) u104 104),Z1822,Z1822⟩,(R u113 Z2738 113),Z3645⟩,⟨⟨Z604,(R Z5719 u96 96),Z604,Z604⟩,⟨Z2122,(R (R Z7116 u92 92) u118 118),Z2122,Z2122⟩,(R u127 Z3049 127),Z3828⟩,⟨⟨(R u79 Z757 79),(R Z6016 u68 68),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2273,(R (R Z7650 u92 92) u118 118),Z2273,Z2273⟩,(R (R Z3225 u94 94) u118 118),(R (R (R Z4817 u26 26) u72 72) u90 90)⟩,⟨⟨Z1465,(R (R (R Z6468 u40 40) u92 92) u104 104),Z1465,Z1465⟩,⟨(R Z2395 u106 106),(R (R (R Z7828 u40 40) u104 104) u118 118),(R Z2395 u106 106),(R Z2395 u106 106)⟩,Z3399,(R (R Z5110 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z5172 u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6558 u116 116),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,Z2493,Z3501⟩,⟨⟨(R u65 Z450 65),(R (R Z5550 u26 26) u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1901,(R (R (R Z6865 u40 40) u68 68) u104 104),Z1901,Z1901⟩,Z2870,Z3707⟩,⟨⟨(R u79 Z657 79),Z5803,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z2152,(R (R (R (R Z7336 u40 40) u83 83) u92 92) u104 104),Z2152,Z2152⟩,Z3100,Z3878⟩,⟨⟨(R Z941 u20 20),(R Z6244 u83 83),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2319,(R (R (R Z7712 u40 40) u94 94) u104 104),Z2319,Z2319⟩,(R u127 Z3258 127),(R (R Z4966 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R (R Z5425 u26 26) u87 87) u90 90),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1736,(R (R Z6633 u40 40) u104 104),Z1736,Z1736⟩,(R (R u113 (R Z2540 u81 81) 113) u114 114),Z3557⟩,⟨⟨Z512,(R (R (R Z5567 u26 26) u90 90) u106 106),Z512,Z512⟩,⟨Z1942,(R (R Z6972 u70 70) u92 92),Z1942,Z1942⟩,(R u113 Z2955 113),Z3746⟩,⟨⟨Z697,Z5858,Z697,Z697⟩,⟨Z2223,(R (R (R Z7461 u40 40) u85 85) u104 104),Z2223,Z2223⟩,(R u127 Z3151 127),(R (R (R Z4313 u26 26) u87 87) u90 90)⟩,⟨⟨(R (R Z1285 u81 81) u90 90),(R (R Z6308 u85 85) u94 94),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2354,(R (R (R Z7752 u40 40) u104 104) u118 118),Z2354,Z2354⟩,(R (R Z3316 u96 96) u120 120),(R Z5014 u106 106)⟩⟩,⟨⟨⟨(R Z272 u22 22),(R (R Z5517 u26 26) u90 90),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1800,Z6656,Z1800,Z1800⟩,Z2652,Z3617⟩,⟨⟨Z565,(R (R (R Z5584 u26 26) u90 90) u120 120),Z565,Z565⟩,⟨Z2019,(R (R Z7014 u70 70) u118 118),Z2019,Z2019⟩,(R (R (R Z3016 u90 90) u106 106) u114 114),Z3794⟩,⟨⟨(R u79 Z743 79),(R (R Z5988 u68 68) u94 94),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2252,(R (R (R Z7615 u40 40) u104 104) u116 116),Z2252,Z2252⟩,Z3194,(R (R Z4419 u26 26) u90 90)⟩,⟨⟨Z1400,(R (R Z6421 u40 40) u104 104),Z1400,Z1400⟩,⟨Z2370,(R (R (R Z7800 u40 40) u104 104) u116 116),Z2370,Z2370⟩,Z3357,(R Z5055 u120 120)⟩⟩,⟨⟨⟨(R (R Z377 u24 24) u40 40),(R (R (R Z5533 u26 26) u90 90) u96 96),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1833,(R (R Z6819 u68 68) u92 92),Z1833,Z1833⟩,Z2764,Z3661⟩,⟨⟨(R (R Z615 u68 68) u92 92),Z5755,(R (R Z615 u68 68) u92 92),(R (R Z615 u68 68) u92 92)⟩,⟨(R Z2134 u106 106),Z7132,(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R u127 Z3057 127),Z3832⟩,⟨⟨(R u15 Z762 15),(R Z6030 u70 70),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2277,(R (R (R Z7660 u40 40) u92 92) u104 104),Z2277,Z2277⟩,(R u63 Z3232 63),(R (R (R Z4821 u26 26) u72 72) u90 90)⟩,⟨⟨Z1492,(R (R Z6486 u92 92) u118 118),Z1492,Z1492⟩,⟨Z2401,(R (R (R Z7832 u40 40) u104 104) u118 118),Z2401,Z2401⟩,Z3418,(R (R Z5114 u26 26) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21470 ok21470)
