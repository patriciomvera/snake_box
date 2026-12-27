import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit003356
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
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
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

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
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

end Q7.Orbit003356
namespace Cert003356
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
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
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
end Cert003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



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
private def s19547 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 426000) (lf 57349) (lf 57349)) (node (lf 130304007577741) (lf 891797948437413910) (lf 130304007577741) (lf 130304007577741)) (node (lf 1827037) (lf 6493992586751244533782) (lf 1827037) (lf 1827037)) (lf 3227943)) (node (node (lf 40133315338247) (lf 7822131141761518780444) (lf 40133315338247) (lf 40133315338247)) (node (lf 516123) (lf 1130512369932877872) (lf 516123) (lf 516123)) (node (lf 1892547) (lf 130855843250256) (lf 1892547) (lf 1892547)) (lf 3252619)) (node (node (lf 29139004497941) (lf 123156845821996) (lf 29139004497941) (lf 29139004497941)) (node (lf 14295801989) (lf 1108016360619688046) (lf 14295801989) (lf 14295801989)) (node (lf 130307833233580) (lf 140750642413636) (lf 130307833233580) (lf 130307833233580)) (lf 1008892084880957468)) (node (node (lf 352291) (lf 891797947497889800) (lf 352291) (lf 352291)) (node (lf 990906280788394124) (lf 8560226075896518934540) (lf 990906280788394124) (lf 990906280788394124)) (lf 2056427) (lf 139648916504640))) (node (node (node (lf 1204363) (lf 1144030862041055248) (lf 1204363) (lf 1204363)) (node (lf 91276186993368266130636814) (lf 13154607172) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 794717) (lf 9076843001849941131286) (lf 794717) (lf 794717)) (lf 3350935)) (node (node (lf 13624270987) (lf 963856087936057372) (lf 13624270987) (lf 13624270987)) (node (lf 1548349) (lf 1130512371275055172) (lf 1548349) (lf 1548349)) (node (lf 15906709733) (lf 135255903092846) (lf 15906709733) (lf 15906709733)) (lf 3506559)) (node (node (lf 30238650343447) (lf 9371954891426951331886) (lf 30238650343447) (lf 30238650343447)) (node (lf 44535120453701) (lf 96766150443016) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449944113) (lf 1071971067906162768) (lf 7449944113) (lf 7449944113)) (lf 1144003926154002462)) (node (node (lf 10847144912193109418018) (lf 698140415009931276) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8929188018558074372242) (lf 130851414065166) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 9408965512754617893054) (lf 17046683715))) (node (node (node (lf 10000343173) (lf 95661001654296) (lf 10000343173) (lf 10000343173)) (node (lf 8781505959233624260750) (lf 16510050422) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6376054815) (lf 129753513033766) (lf 6376054815) (lf 6376054815)) (lf 3342663)) (node (node (lf 9961448981879765196806) (lf 9371954881531346681884) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 4362592287) (lf 108862053744710) (lf 4362592287) (lf 4362592287)) (node (lf 7986798663) (lf 891802892078989348) (lf 7986798663) (lf 7986798663)) (lf 1597456)) (node (node (lf 48929945346057) (lf 1144037459110920246) (lf 48929945346057) (lf 48929945346057)) (node (lf 57730333810761) (lf 1153029265873731592) (lf 57730333810761) (lf 57730333810761)) (node (lf 7852679221) (lf 9003074085033454960744) (lf 7852679221) (lf 7852679221)) (lf 10939187252)) (node (node (lf 1908903) (lf 1107970729880502284) (lf 1908903) (lf 1908903)) (node (lf 1098995421161226388) (lf 8559964871516177481748) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3293449) (lf 196624))) (node (node (node (lf 4764852231) (lf 139646432968728) (lf 4764852231) (lf 4764852231)) (node (lf 133052920774802) (lf 140748495478820) (lf 133052920774802) (lf 133052920774802)) (node (lf 123709958095056) (lf 13154058308) (lf 123709958095056) (lf 123709958095056)) (lf 3195235)) (node (node (lf 44531361882121) (lf 123155906297886) (lf 44531361882121) (lf 44531361882121)) (node (lf 175926223011888) (lf 127553751547992) (lf 175926223011888) (lf 175926223011888)) (node (lf 1621353597059760200) (lf 8560172052492199690288) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 116553870237720)) (node (node (lf 846763051944411276) (lf 139652204838996) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1044949476249747592) (lf 9076842994153359736840) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 17114783959) (lf 116553870237750)) (node (node (lf 15772000427) (lf 1044920335231418382) (lf 15772000427) (lf 15772000427)) (node (lf 1108003719927611542) (lf 936830092259754004) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3391773) (lf 954849988058529808)))) (node (node (node (node (lf 286727) (lf 117653515976720) (lf 286727) (lf 286727)) (node (lf 6936768500368374268044) (lf 1044920335768289302) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1810587) (lf 792716003695263766) (lf 1810587) (lf 1810587)) (lf 3391789)) (node (node (lf 9739988966106397196292) (lf 7379472334386467536924) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1548467) (lf 138000521166896) (lf 1548467) (lf 1548467)) (node (lf 1925283) (lf 15838576728) (lf 1925283) (lf 1925283)) (lf 3187075)) (node (node (lf 83418980840614172431630340) (lf 11677368366) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12027736542807803314182) (lf 7674485120582419595272) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 140203773485231) (lf 9076734941847163109446) (lf 140203773485231) (lf 140203773485231)) (lf 783715955963707422)) (node (node (lf 1400995) (lf 137997836812296) (lf 1400995) (lf 1400995)) (node (lf 6510223433) (lf 1153049057351761932) (lf 6510223433) (lf 6510223433)) (lf 2089087) (lf 954873077803057219))) (node (node (node (lf 1089541) (lf 900805692213133336) (lf 1089541) (lf 1089541)) (node (lf 97318524477583) (lf 16845946950) (lf 97318524477583) (lf 97318524477583)) (node (lf 761885) (lf 114360215797796) (lf 761885) (lf 761885)) (lf 3473729)) (node (node (lf 24740957921293) (lf 1008892084880932892) (lf 24740957921293) (lf 24740957921293)) (node (lf 532541) (lf 1044942876092203076) (lf 532541) (lf 532541)) (node (lf 16443547845) (lf 17181884534) (lf 16443547845) (lf 16443547845)) (lf 107212987154448)) (node (node (lf 47832447049751) (lf 13422362676) (lf 47832447049751) (lf 47832447049751)) (node (lf 48933703852103) (lf 127552476479496) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315529777) (lf 8707908152260916215888) (lf 7315529777) (lf 7315529777)) (lf 11544059948)) (node (node (lf 11745419399) (lf 1130494775330652172) (lf 11745419399) (lf 11745419399)) (node (lf 64327403610133) (lf 6493992582353198022670) (lf 64327403610133) (lf 64327403610133)) (lf 3187075) (lf 1144030864524427348))) (node (node (node (lf 11074117765) (lf 109955995041816) (lf 11074117765) (lf 11074117765)) (node (lf 3288719405) (lf 2097403) (lf 3288719405) (lf 3288719405)) (node (lf 15101321375) (lf 107763951239216) (lf 15101321375) (lf 15101321375)) (lf 3359067)) (node (node (lf 86871016292486) (lf 783713200205316126) (lf 86871016292486) (lf 86871016292486)) (node (lf 8523341879) (lf 1130533262130511942) (lf 8523341879) (lf 8523341879)) (node (lf 16577798375) (lf 1044925280483475492) (lf 16577798375) (lf 16577798375)) (lf 86865915133976)) (node (node (lf 1261056275853262856) (lf 14362001472) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 114912455614661) (lf 1153030365385375752) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443662549) (lf 1153056760107286632) (lf 16443662549) (lf 16443662549)) (lf 109964249595956)) (node (node (lf 1351817) (lf 698140415144149006) (lf 1351817) (lf 1351817)) (node (lf 65426915254343) (lf 107762072190996) (lf 65426915254343) (lf 65426915254343)) (lf 3293453) (lf 711654505045000208))) (node (node (node (lf 9597689991) (lf 14227767320) (lf 9597689991) (lf 9597689991)) (node (lf 64324987297813) (lf 1130512369261789222) (lf 64324987297813) (lf 64324987297813)) (node (lf 140752589652176) (lf 135253084520516) (lf 140752589652176) (lf 140752589652176)) (lf 3178857)) (node (node (lf 10035389090457605750792) (lf 95669054717996) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 680003) (lf 138005219033176) (lf 680003) (lf 680003)) (node (lf 1908937) (lf 1153035865627951152) (lf 1908937) (lf 1908937)) (lf 139646432993304)) (node (node (lf 1302559) (lf 9371909876321398472788) (lf 1302559) (lf 1302559)) (node (lf 1663115) (lf 1153052355618258952) (lf 1663115) (lf 1663115)) (lf 16577896681) (lf 109955995164736)) (node (node (lf 24741897609229) (lf 1107970730014720014) (lf 24741897609229) (lf 24741897609229)) (node (lf 53332287348809) (lf 8707908119275567382548) (lf 53332287348809) (lf 53332287348809)) (lf 3359007) (lf 900814488306286608)))) (node (node (node (node (lf 1138821) (lf 139646432968720) (lf 1138821) (lf 1138821)) (node (lf 8707709974640019669132) (lf 140747891458070) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1826971) (lf 1153030366324899862) (lf 1826971) (lf 1826971)) (lf 3424565)) (node (node (lf 9740205143287027277828) (lf 8264925057125391384604) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1564843) (lf 1130533260654116912) (lf 1564843) (lf 1564843)) (node (lf 7315726437) (lf 2097240) (lf 7315726437) (lf 7315726437)) (lf 3416479)) (node (node (lf 954848892909928580) (lf 1008901980485582894) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 118210990497927) (lf 8707529810309797806088) (lf 118210990497927) (lf 118210990497927)) (node (lf 131407344877742) (lf 9076843028238220197958) (lf 131407344877742) (lf 131407344877742)) (lf 89620801388574)) (node (node (lf 10773348927598900822020) (lf 1071941932593037320) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15101206729) (lf 90169483231246) (lf 15101206729) (lf 15101206729)) (lf 141304358953199) (lf 14227767363))) (node (node (node (lf 4630585349) (lf 783713199668314136) (lf 4630585349) (lf 4630585349)) (node (lf 131403384971407) (lf 15570108443) (lf 131403384971407) (lf 131403384971407)) (node (lf 1810645) (lf 130852890460196) (lf 1810645) (lf 1810645)) (lf 3178821)) (node (node (lf 10537246853) (lf 116558702215196) (lf 10537246853) (lf 10537246853)) (node (lf 4094009373) (lf 1130534361507938372) (lf 4094009373) (lf 4094009373)) (node (lf 1892455) (lf 7305703376888051138596) (lf 1892455) (lf 1892455)) (lf 95668450738192)) (node (node (lf 86871553228934) (lf 15033172020) (lf 86871553228934) (lf 86871553228934)) (node (lf 48933166964745) (lf 135249057988616) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986913395) (lf 1071984262045827160) (lf 7986913395) (lf 7986913395)) (lf 95668450803758)) (node (node (lf 11879637157) (lf 891797947766325260) (lf 11879637157) (lf 11879637157)) (node (lf 134704470319301) (lf 936826793724870670) (lf 134704470319301) (lf 134704470319301)) (lf 3326211) (lf 85763786211344))) (node (node (node (lf 13221798021) (lf 442392) (lf 13221798021) (lf 13221798021)) (node (lf 35737416605713) (lf 882795697320525860) (lf 35737416605713) (lf 35737416605713)) (node (lf 1843297) (lf 127555160834096) (lf 1843297) (lf 1843297)) (lf 3318163)) (node (node (lf 783713206178758790) (lf 1008893184392462366) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12819226783) (lf 1107994370387132486) (lf 12819226783) (lf 12819226783)) (node (lf 16040911047) (lf 1153049058962374692) (lf 16040911047) (lf 16040911047)) (lf 4496736280)) (node (node (lf 1302683) (lf 1008923970718318656) (lf 1302683) (lf 1302683)) (node (lf 114912455614601) (lf 8781587002582412951560) (lf 114912455614601) (lf 114912455614601)) (lf 69826975260759) (lf 123156241842228)) (node (node (lf 1908913) (lf 792718756098211854) (lf 1908913) (lf 1908913)) (node (lf 65426780905495) (lf 129752305074196) (lf 65426780905495) (lf 65426780905495)) (lf 3408145) (lf 954848888546885648))) (node (node (node (lf 10134610055) (lf 1008922871206674456) (lf 10134610055) (lf 10134610055)) (node (lf 65424633159703) (lf 1062940781927301158) (lf 65424633159703) (lf 65424633159703)) (node (lf 942147) (lf 127556637229126) (lf 942147) (lf 942147)) (lf 3342697)) (node (node (lf 12013707411) (lf 1144008871808237612) (lf 12013707411) (lf 12013707411)) (node (lf 1728707) (lf 1130533264412213352) (lf 1728707) (lf 1728707)) (node (lf 16040943787) (lf 1107982273275953200) (lf 16040943787) (lf 16040943787)) (lf 89620667088924)) (node (node (lf 122606218043535) (lf 9127026696) (lf 122606218043535) (lf 122606218043535)) (node (lf 15906463941) (lf 90169349013516) (lf 15906463941) (lf 15906463941)) (lf 2023657) (lf 116559171977280)) (node (node (lf 59926403915789) (lf 882790749048438804) (lf 59926403915789) (lf 59926403915789)) (node (lf 53332287332377) (lf 108861718052886) (lf 53332287332377) (lf 53332287332377)) (lf 3178789) (lf 95661001654288)))) (node (node (node (node (lf 1138823) (lf 14227767312) (lf 1138823) (lf 1138823)) (node (lf 61026184060967) (lf 16845684774) (lf 61026184060967) (lf 61026184060967)) (node (lf 2056395) (lf 1044917583902081046) (lf 2056395) (lf 2056395)) (lf 3359035)) (node (node (lf 5033287691) (lf 1008892084880834588) (lf 5033287691) (lf 5033287691)) (node (lf 1400987) (lf 1107982275759226928) (lf 1400987) (lf 1400987)) (node (lf 7315693605) (lf 17181769832) (lf 7315693605) (lf 7315693605)) (lf 3359103)) (node (node (lf 116558702747780) (lf 123156980039726) (lf 116558702747780) (lf 116558702747780)) (node (lf 1035937878814244998) (lf 8559964864919107715080) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449976937) (lf 1153055658313941062) (lf 7449976937) (lf 7449976937)) (lf 10603749406)) (node (node (lf 1368103) (lf 1130538755527983112) (lf 1368103) (lf 1368103)) (node (lf 16309199059) (lf 108861181181966) (lf 16309199059) (lf 16309199059)) (lf 140203773386943) (lf 15033720928))) (node (node (node (lf 2483200005) (lf 94562295316504) (lf 2483200005) (lf 2483200005)) (node (lf 8781505959783715651750) (lf 15838961772) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6510338135) (lf 107763280150566) (lf 6510338135) (lf 6510338135)) (lf 3162439)) (node (node (lf 1171471) (lf 8265096193911231774748) (lf 1171471) (lf 1171471)) (node (lf 12684984476) (lf 1130538759554515012) (lf 12684984476) (lf 12684984476)) (node (lf 7047274535) (lf 9002803831672416895012) (lf 7047274535) (lf 7047274535)) (lf 4496736272)) (node (node (lf 117658348609670) (lf 13422362678) (lf 117658348609670) (lf 117658348609670)) (node (lf 44535120437257) (lf 7674728314962298044424) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577880275) (lf 1099008059235991640) (lf 16577880275) (lf 16577880275)) (lf 900815587818102830)) (node (node (lf 1450151) (lf 1062934733606715404) (lf 1450151) (lf 1450151)) (node (lf 134704470204565) (lf 140747018534926) (lf 134704470204565) (lf 134704470204565)) (lf 3514795) (lf 3489857552))) (node (node (node (lf 1543577607) (lf 109955995140120) (lf 1543577607) (lf 1543577607)) (node (lf 11879702701) (lf 1062939682415673380) (lf 11879702701) (lf 11879702701)) (node (lf 1585320401323098192) (lf 135251742343216) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3490145)) (node (node (lf 26939175854089) (lf 1008893184392560670) (lf 26939175854089) (lf 26939175854089)) (node (lf 1441187619047702576) (lf 138002668650576) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15503777959) (lf 8707908129171172032550) (lf 15503777959) (lf 15503777959)) (lf 109964249595928)) (node (node (lf 10478020865789331144716) (lf 123158724870216) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 128106595131529) (lf 1062924286098604040) (lf 128106595131529) (lf 128106595131529)) (lf 13798700558169410289718) (lf 109955995164726)) (node (node (lf 1400875) (lf 1130512367651176462) (lf 1400875) (lf 1400875)) (node (lf 135804116066455) (lf 17181081620) (lf 135804116066455) (lf 135804116066455)) (lf 3277079) (lf 86864908501008))) (node (node (node (lf 13355901063) (lf 1144037459110920216) (lf 13355901063) (lf 13355901063)) (node (lf 516157) (lf 140748629696550) (lf 516157) (lf 516157)) (node (lf 1876163) (lf 17181491270) (lf 1876163) (lf 1876163)) (lf 3482023)) (node (node (lf 14161436819) (lf 1008900880973955116) (lf 14161436819) (lf 14161436819)) (node (lf 14295834821) (lf 140753058881640) (lf 14295834821) (lf 14295834821)) (node (lf 893029) (lf 1153030369411907652) (lf 893029) (lf 893029)) (lf 10469531676)) (node (node (lf 999903581552459918) (lf 1130493675550572552) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 15906513037) (lf 17181016076) (lf 15906513037) (lf 15906513037)) (lf 2105577) (lf 123151745286179)) (node (node (lf 130304007577771) (lf 140754333892628) (lf 130304007577771) (lf 130304007577771)) (node (lf 778333) (lf 130851950936086) (lf 778333) (lf 778333)) (lf 3309861) (lf 954858784151683088))))) (node (node (node (node (node (lf 90117) (lf 116553870114832) (lf 90117) (lf 90117)) (node (lf 130304812884133) (lf 936833944711200790) (lf 130304812884133) (lf 130304812884133)) (node (lf 1810643) (lf 7305649325995941199894) (lf 1810643) (lf 1810643)) (lf 3260711)) (node (node (lf 40133852209159) (lf 7895918118056491204636) (lf 40133852209159) (lf 40133852209159)) (node (lf 417835) (lf 936845489918836784) (lf 417835) (lf 417835)) (node (lf 1892515) (lf 135253889826896) (lf 1892515) (lf 1892515)) (lf 3277175)) (node (node (lf 46731190542357) (lf 139649520484396) (lf 46731190542357) (lf 46731190542357)) (node (lf 8412670170696942895236) (lf 76974940848136) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1957999) (lf 1153049061109858372) (lf 1957999) (lf 1957999)) (lf 1008913529384468508)) (node (node (lf 417827) (lf 1130512367248523272) (lf 417827) (lf 417827)) (node (lf 1062970472298791052) (lf 9076734909961325903884) (lf 1062970472298791052) (lf 1062970472298791052)) (lf 208914994790460) (lf 139646432993344))) (node (node (node (lf 1335435) (lf 774704900767711256) (lf 1335435) (lf 1335435)) (node (lf 91277957880799342247591950) (lf 16845930564) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 6510321693) (lf 91270471270436) (lf 6510321693) (lf 6510321693)) (lf 3375425)) (node (node (lf 1155085) (lf 1008892084880850972) (lf 1155085) (lf 1155085)) (node (lf 4362575925) (lf 936856485035114564) (lf 4362575925) (lf 4362575925)) (node (lf 15638241477) (lf 17181818990) (lf 15638241477) (lf 15638241477)) (lf 3539327)) (node (node (lf 47830836387863) (lf 123151745204276) (lf 47830836387863) (lf 47830836387863)) (node (lf 48933166964805) (lf 107761266884616) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449747505) (lf 1098992666073038928) (lf 7449747505) (lf 7449747505)) (lf 1144001175226966046)) (node (node (lf 10847144907794593103878) (lf 10403020812) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1744981) (lf 135249460641806) (lf 1744981) (lf 1744981)) (lf 17249067233) (lf 17047249022))) (node (node (node (lf 11074084997) (lf 95661806960664) (lf 11074084997) (lf 11074084997)) (node (lf 1450033) (lf 16846340214) (lf 1450033) (lf 1450033)) (node (lf 8523603999) (lf 130853024677926) (lf 8523603999) (lf 8523603999)) (lf 3244363)) (node (node (lf 96217938911371) (lf 6420241643651337650206) (lf 96217938911371) (lf 96217938911371)) (node (lf 8523358271) (lf 138001997561926) (lf 8523358271) (lf 8523358271)) (node (lf 7986798631) (lf 8560181053094384680996) (lf 7986798631) (lf 7986798631)) (lf 116553870237712)) (node (node (lf 48929945329673) (lf 13422362688) (lf 48929945329673) (lf 48929945329673)) (node (lf 48933703852041) (lf 7674737322161552801800) (lf 48933703852041) (lf 48933703852041)) (node (lf 7852564533) (lf 1153051262549065832) (lf 7852564533) (lf 7852564533)) (lf 10939269172)) (node (node (lf 15637733513) (lf 1130538755796418572) (lf 15637733513) (lf 15637733513)) (node (lf 9003002017000365523092) (lf 1153003977911222292) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3326217) (lf 116553869885456))) (node (node (node (lf 2617434119) (lf 13422362648) (lf 2617434119) (lf 2617434119)) (node (lf 64324987412517) (lf 792724804284579878) (lf 64324987412517) (lf 64324987412517)) (node (lf 140752589668572) (lf 127556503011396) (lf 140752589668572) (lf 140752589668572)) (lf 3228003)) (node (node (lf 44533509398541) (lf 139648580960286) (lf 44533509398541) (lf 44533509398541)) (node (lf 565315) (lf 138004547862616) (lf 565315) (lf 565315)) (node (lf 15638257865) (lf 891809489148756016) (lf 15638257865) (lf 15638257865)) (lf 117658683621400)) (node (node (lf 990878240020267148) (lf 123159664394326) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1044949476249731208) (lf 1153049057083326472) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 140204310421719) (lf 117658683621430)) (node (node (lf 15772016811) (lf 1062934733740933134) (lf 15772016811) (lf 15772016811)) (node (lf 1108007568553853078) (lf 1044916484390453268) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3440925) (lf 1144001175226662928)))) (node (node (node (node (lf 548871) (lf 139646432886800) (lf 548871) (lf 548871)) (node (lf 8707709976289488486564) (lf 1071941933532561430) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1827027) (lf 9076590800270807924758) (lf 1827027) (lf 1827027)) (lf 3359023)) (node (node (lf 9740205138888510980100) (lf 7822194192156302082076) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1548459) (lf 1044931880975925296) (lf 1548459) (lf 1548459)) (node (lf 1990819) (lf 15972810840) (lf 1990819) (lf 1990819)) (lf 3219847)) (node (node (lf 117108525670547) (lf 1008901980485484590) (lf 117108525670547) (lf 117108525670547)) (node (lf 98531217821732469624815622) (lf 81372987424776) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 140203773452463) (lf 1153035867104346182) (lf 140203773452463) (lf 140203773452463)) (lf 89620801290270)) (node (node (lf 1466531) (lf 1044920334828765192) (lf 1466531) (lf 1466531)) (node (lf 53331750363153) (lf 6051198666989325418510) (lf 53331750363153) (lf 53331750363153)) (lf 1720444884563640382) (lf 954873085252239432))) (node (node (node (lf 872488965) (lf 10469212184) (lf 872488965) (lf 872488965)) (node (lf 131403519221927) (lf 13959913552) (lf 131403519221927) (lf 131403519221927)) (node (lf 15101305045) (lf 11006574628) (lf 15101305045) (lf 15101305045)) (lf 3506497)) (node (node (lf 9887652990688889487364) (lf 1144000075715313692) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 4094074925) (lf 1062957274601717828) (lf 4094074925) (lf 4094074925)) (node (lf 16443547813) (lf 6494001601647080685604) (lf 16443547813) (lf 16443547813)) (lf 94568939094032)) (node (node (lf 84023517546404981246148614) (lf 954873077803057204) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 57729796874311) (lf 129751499767816) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047094321) (lf 9076843033735778336848) (lf 7047094321) (lf 7047094321)) (lf 13087637548)) (node (node (lf 15503581351) (lf 792718755963994124) (lf 15503581351) (lf 15503581351)) (node (lf 64327135043605) (lf 7231862345302922264590) (lf 64327135043605) (lf 64327135043605)) (lf 3195139) (lf 1144030866671910996))) (node (node (node (lf 13221601413) (lf 426008) (lf 13221601413) (lf 13221601413)) (node (lf 35737416622097) (lf 747687708499165220) (lf 35737416622097) (lf 35737416622097)) (node (lf 17114587351) (lf 108863462883376) (lf 17114587351) (lf 17114587351)) (lf 3391835)) (node (node (lf 95667109314694) (lf 783713200876404766) (lf 95667109314694) (lf 95667109314694)) (node (lf 4228243487) (lf 1071965573368102982) (lf 4228243487) (lf 4228243487)) (node (lf 15638257863) (lf 140748494929956) (lf 15638257863) (lf 15638257863)) (lf 94562496643096)) (node (node (lf 237595) (lf 15033172032) (lf 237595) (lf 237595)) (node (lf 128106595147973) (lf 936823495189987336) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443547861) (lf 1153052362329145452) (lf 16443547861) (lf 16443547861)) (lf 1335348)) (node (node (lf 1908901) (lf 10403037198) (lf 1908901) (lf 1908901)) (node (lf 48934106488855) (lf 114359142055956) (lf 48934106488855) (lf 48934106488855)) (lf 3162383) (lf 85765396856848))) (node (node (node (lf 10134560903) (lf 14362001432) (lf 10134560903) (lf 10134560903)) (node (lf 11363464594523139899412) (lf 936839992360697894) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 843877) (lf 17181474884) (lf 843877) (lf 843877)) (lf 3211625)) (node (node (lf 1204243) (lf 11543150636) (lf 1204243) (lf 1204243)) (node (lf 1614019) (lf 17181139032) (lf 1614019) (lf 1614019)) (node (lf 7449976939) (lf 1044931877553242160) (lf 7449976939) (lf 7449976939)) (lf 139651063988248)) (node (node (lf 10551816850382935736334) (lf 698134917183275016) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 14027415749) (lf 1153055654153191432) (lf 14027415749) (lf 14027415749)) (lf 2023669) (lf 1335360)) (node (node (lf 26941055082509) (lf 1130538755930636302) (lf 26941055082509) (lf 26941055082509)) (node (lf 53332287348761) (lf 90170020102166) (lf 53332287348761) (lf 53332287348761)) (lf 3408159) (lf 11543085072)))) (node (node (node (node (lf 1204357) (lf 13422362640) (lf 1204357) (lf 1204357)) (node (lf 8707709976289488437388) (lf 11007123492) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1728715) (lf 936831191771381782) (lf 1728715) (lf 1728715)) (lf 3359031)) (node (node (lf 13490004103) (lf 85765531271196) (lf 13490004103) (lf 13490004103)) (node (lf 1564827) (lf 1071953478740197424) (lf 1564827) (lf 1564827)) (node (lf 7852597349) (lf 129757942218856) (lf 7852597349) (lf 7852597349)) (lf 3441021)) (node (node (lf 116558702747794) (lf 109962840309806) (lf 116558702747794) (lf 116558702747794)) (node (lf 127008023044231) (lf 1153002877594271752) (lf 127008023044231) (lf 127008023044231)) (node (lf 139654017663150) (lf 1153049061244076102) (lf 139654017663150) (lf 139654017663150)) (lf 86865915412510)) (node (node (lf 11611185285) (lf 1130534357481406472) (lf 11611185285) (lf 11611185285)) (node (lf 15034097864) (lf 91268994875406) (lf 15034097864) (lf 15034097864)) (lf 141304358953151) (lf 14228676692))) (node (node (node (lf 1409392645) (lf 10603446296) (lf 1409392645) (lf 1409392645)) (node (lf 131404458746023) (lf 15570526312) (lf 131404458746023) (lf 131404458746023)) (node (lf 14832803997) (lf 135250937036836) (lf 14832803997) (lf 14832803997)) (lf 3195205)) (node (node (lf 11610988677) (lf 117658213859356) (lf 11610988677) (lf 11610988677)) (node (lf 499757) (lf 1098986071620747332) (lf 499757) (lf 499757)) (node (lf 7449944167) (lf 792723700276658212) (lf 7449944167) (lf 7449944167)) (lf 107214061027344)) (node (node (lf 963857191810515078) (lf 17046683700) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 57729259986953) (lf 17180983304) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577896691) (lf 1108013059601662040) (lf 16577896691) (lf 16577896691)) (lf 95668450885678)) (node (node (lf 1368229) (lf 1130512367516958732) (lf 1368229) (lf 1368229)) (node (lf 117112149942421) (lf 8560226076996030562318) (lf 117112149942421) (lf 117112149942421)) (lf 3350935) (lf 86863432056848))) (node (node (node (lf 7231862348606289805445) (lf 116553870131224) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 4362477613) (lf 891802896575283236) (lf 4362477613) (lf 4362477613)) (node (lf 1585320401457348696) (lf 129754184122416) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3375457)) (node (node (lf 9346855575561) (lf 963857187447685150) (lf 9346855575561) (lf 9346855575561)) (node (lf 17114325167) (lf 1130538759688732742) (lf 17114325167) (lf 17114325167)) (node (lf 16040911015) (lf 1153030367398641702) (lf 16040911015) (lf 16040911015)) (lf 4496818200)) (node (node (lf 1269907) (lf 1144037459110920256) (lf 1269907) (lf 1269907)) (node (lf 128106595147913) (lf 9076734907762302648328) (lf 128106595147913) (lf 128106595147913)) (lf 69826975260727) (lf 123158389325876)) (node (node (lf 15637815433) (lf 882790748645785614) (lf 15637815433) (lf 15637815433)) (node (lf 135804116164807) (lf 130851816718356) (lf 135804116164807) (lf 135804116164807)) (lf 3457297) (lf 1144000075715018768))) (node (node (node (lf 11208351879) (lf 1144030862041055256) (lf 11208351879) (lf 11208351879)) (node (lf 11437260579116744491030) (lf 1071947981182058534) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 106994141370981130044981282) (lf 129755660517446) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3285391)) (node (node (lf 14161191059) (lf 1008900880973873196) (lf 14161191059) (lf 14161191059)) (node (lf 1613893) (lf 1071984265065775208) (lf 1613893) (lf 1613893)) (node (lf 9224444023324234301610) (lf 1153049059767681072) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 89620667170844)) (node (node (lf 855771350710796430) (lf 10402988040) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 14832771269) (lf 96766418878476) (lf 14832771269) (lf 14832771269)) (lf 17248985321) (lf 116553870237760)) (node (node (lf 90673421238059478307651620) (lf 891797948303196180) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 48933972287513) (lf 114359276273686) (lf 48933972287513) (lf 48933972287513)) (lf 3195173) (lf 95661806960656)))) (node (node (node (node (lf 1204359) (lf 14362001424) (lf 1204359) (lf 1204359)) (node (lf 61026184060943) (lf 11812429872) (lf 61026184060943) (lf 61026184060943)) (node (lf 1663131) (lf 1062931982679998486) (lf 1663131) (lf 1663131)) (lf 3391803)) (node (node (lf 9597722763) (lf 1144000075715215388) (lf 9597722763) (lf 9597722763)) (node (lf 2056363) (lf 140749300785200) (lf 2056363) (lf 2056363)) (node (lf 7852564549) (lf 135255768875116) (lf 7852564549) (lf 7852564549)) (lf 3383707)) (node (node (lf 1237015) (lf 139649654702126) (lf 1237015) (lf 1237015)) (node (lf 8486466154191170060422) (lf 8707538817509052563464) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449976913) (lf 1153056757825585222) (lf 7449976913) (lf 7449976913)) (lf 13087522846)) (node (node (lf 30239724199943) (lf 140747891343368) (lf 30239724199943) (lf 30239724199943)) (node (lf 14295916691) (lf 114358739402766) (lf 14295916691) (lf 14295916691)) (lf 9445881521099734106334) (lf 15033172035))) (node (node (node (lf 4630683653) (lf 11543085080) (lf 4630683653) (lf 4630683653)) (node (lf 8781442908838841073806) (lf 15973179502) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8523620447) (lf 108862791794726) (lf 8523620447) (lf 8523620447)) (lf 3211591)) (node (node (lf 25840603766799) (lf 9371900838335818137628) (lf 25840603766799) (lf 25840603766799)) (node (lf 1564735) (lf 140754334285892) (lf 1564735) (lf 1564735)) (node (lf 7986864231) (lf 9076590807967389319204) (lf 7986864231) (lf 7986864231)) (lf 10939269136)) (node (node (lf 963857191810515078) (lf 14362001462) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 57730333745221) (lf 882780299661443080) (lf 57730333745221) (lf 57730333745221)) (node (lf 16309182643) (lf 140753461166168) (lf 16309182643) (lf 16309182643)) (lf 11678277678)) (node (node (lf 11879637129) (lf 1071941932861472780) (lf 11879637129) (lf 11879637129)) (node (lf 1098999269653364932) (lf 1153049057485979662) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3547567) (lf 3624075280))) (node (node (node (lf 2617319431) (lf 524312) (lf 2617319431) (lf 2617319431)) (node (lf 11879694508) (lf 1071946881670430756) (lf 11879694508) (lf 11879694508)) (node (lf 141302345490641) (lf 17181311024) (lf 141302345490641) (lf 141302345490641)) (lf 3514795)) (node (node (lf 44531361898505) (lf 109961766567966) (lf 44531361898505) (lf 44531361898505)) (node (lf 175926223028284) (lf 1044949473161969744) (lf 175926223028284) (lf 175926223028284)) (node (lf 9076870068535266164902) (lf 1153049059096592422) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 1335320)) (node (node (lf 10478164998020038606868) (lf 139651399532616) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1044949476249747652) (lf 1071931485487562760) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 17114783987) (lf 1335350)) (node (node (lf 3154485291) (lf 936833944174329870) (lf 3154485291) (lf 3154485291)) (node (lf 1108007568553951430) (lf 6125057704176870785044) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3408153) (lf 86865713807376))) (node (node (node (lf 13356032135) (lf 6346391615862070296604) (lf 13356032135) (lf 13356032135)) (node (lf 499739) (lf 882802294390292528) (lf 499739) (lf 499739)) (node (lf 1876131) (lf 13959364688) (lf 1876131) (lf 1876131)) (lf 3178869)) (node (node (lf 7748434236364146507923) (lf 1144008871808335916) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 13490495621) (lf 1130534364192292972) (lf 13490495621) (lf 13490495621)) (node (lf 892973) (lf 936856480538820676) (lf 892973) (lf 892973)) (lf 13087506460)) (node (node (lf 8191210140077751713934) (lf 747682759421771784) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 15906611397) (lf 6493992581253686394892) (lf 15906611397) (lf 15906611397)) (lf 140753999134952) (lf 123156241842240)) (node (node (lf 130303739125925) (lf 747682760361295894) (lf 130303739125925) (lf 130303739125925)) (node (lf 761883) (lf 135249997512726) (lf 761883) (lf 761883)) (lf 3326245) (lf 963865983540641808))))) (node (node (node (node (node (lf 548869) (lf 139646432870416) (lf 548869) (lf 548869)) (node (lf 130303739076749) (lf 85222218203158) (lf 130303739076749) (lf 130303739076749)) (node (lf 1810635) (lf 8560027923010472411158) (lf 1810635) (lf 1810635)) (lf 3309863)) (node (node (lf 40133852209157) (lf 8264852999531353325596) (lf 40133852209157) (lf 40133852209157)) (node (lf 11584834534455200006170) (lf 1130517867491098672) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1990891) (lf 17181573200) (lf 1990891) (lf 1990891)) (lf 3342711)) (node (node (lf 46732801155093) (lf 8265096202707324796972) (lf 46732801155093) (lf 46732801155093)) (node (lf 1630279) (lf 7674476113383164837896) (lf 1630279) (lf 1630279)) (node (lf 7449960495) (lf 936857580050448454) (lf 7449960495) (lf 7449960495)) (lf 1144021518205829148)) (node (node (lf 1351843) (lf 936833943771676680) (lf 1351843) (lf 1351843)) (node (lf 1062970471896088716) (lf 1062926485121859596) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 208914994659388) (lf 13422362691))) (node (node (node (lf 1335443) (lf 85765531074584) (lf 1335443) (lf 1335443)) (node (lf 91277957943850287122169870) (lf 13288128539) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 761941) (lf 96768029491236) (lf 761941) (lf 761941)) (lf 3408193)) (node (node (lf 15944059559947) (lf 1144000075715231772) (lf 15944059559947) (lf 15944059559947)) (node (lf 4362575917) (lf 107762542116932) (lf 4362575917) (lf 4362575917)) (node (lf 15906676933) (lf 135256305746036) (lf 15906676933) (lf 15906676933)) (lf 10938941456)) (node (node (lf 47832447000599) (lf 524340) (lf 47832447000599) (lf 47832447000599)) (node (lf 57729259987013) (lf 108860778528776) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315726417) (lf 1107999865461997648) (lf 7315726417) (lf 7315726417)) (lf 94568939175980)) (node (node (lf 10847144912192639614982) (lf 738675560435449868) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 64327403610181) (lf 17181032462) (lf 64327403610181) (lf 64327403610181)) (lf 17249059040) (lf 1008922875703066708))) (node (node (node (lf 13221568645) (lf 11677319192) (lf 13221568645) (lf 13221568645)) (node (lf 35737416622125) (lf 2097179) (lf 35737416622125) (lf 35737416622125)) (node (lf 15101321431) (lf 135251071254566) (lf 15101321431) (lf 15101321431)) (lf 3424597)) (node (node (lf 96217938911367) (lf 774706001621647390) (lf 96217938911367) (lf 96217938911367)) (node (lf 4228309039) (lf 1044943975603830854) (lf 4228309039) (lf 4228309039)) (node (lf 6912794663) (lf 9076689887159191650340) (lf 6912794663) (lf 6912794663)) (lf 139651063988240)) (node (node (lf 1261021641035644936) (lf 954873077803057216) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 57729796874249) (lf 891787498916200456) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852433461) (lf 1153052362060709992) (lf 7852433461) (lf 7852433461)) (lf 109962102112308)) (node (node (lf 1450149) (lf 140747891376140) (lf 1450149) (lf 1450149)) (node (lf 1098999269653250196) (lf 91269397528596) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3195149) (lf 117653515730960))) (node (node (node (lf 4764917767) (lf 954873077803057176) (lf 4764917767) (lf 4764917767)) (node (lf 64324987412501) (lf 882796796832153638) (lf 64324987412501) (lf 64324987412501)) (node (lf 1153045214564942032) (lf 129755526299716) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3309923)) (node (node (lf 44533509398537) (lf 8265096195010743402526) (lf 44533509398537) (lf 44533509398537)) (node (lf 581699) (lf 138004682096728) (lf 581699) (lf 581699)) (node (lf 1908967) (lf 8560181059691454447664) (lf 1908967) (lf 1908967)) (lf 117653516083224)) (node (node (lf 990895282651873428) (lf 139652339056726) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1486246156182241290) (lf 9003074032256896827400) (lf 1486246156182241290) (lf 1486246156182241290)) (lf 140204310323415) (lf 139651063988278)) (node (node (lf 8633859947400709554314) (lf 1071941932995690510) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 9076798001593970114710) (lf 1062930883168370708) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3490077) (lf 783720896249823248)))) (node (node (node (node (lf 77978150488493595035746308) (lf 524304) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8707655931444491223180) (lf 1107970730551590934) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1827019) (lf 7674737329858134196246) (lf 1827019) (lf 1827019)) (lf 3457327)) (node (node (lf 9740205143286557491204) (lf 7379481341585722294300) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1548443) (lf 1130531061630828592) (lf 1548443) (lf 1548443)) (node (lf 8929278100447367282850) (lf 16375513176) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3375485)) (node (node (lf 117108525670533) (lf 1008901980485500974) (lf 117108525670533) (lf 117108525670533)) (node (lf 12027736550504384708614) (lf 7674512142180183867400) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 139654017663206) (lf 1044943972181147718) (lf 139654017663206) (lf 139654017663206)) (lf 86865915314206)) (node (node (lf 1351717) (lf 1062934733338279944) (lf 1351717) (lf 1351717)) (node (lf 5436416017) (lf 82472901722126) (lf 5436416017) (lf 5436416017)) (lf 1720444884563509310) (lf 1144024264971190339))) (node (node (node (lf 1409359877) (lf 1008892084880637976) (lf 1409359877) (lf 1409359877)) (node (lf 131404458762415) (lf 1269848) (lf 131404458762415) (lf 131404458762415)) (node (lf 1843421) (lf 127554355527716) (lf 1843421) (lf 1843421)) (lf 3522881)) (node (node (lf 10537246859) (lf 109961632350236) (lf 10537246859) (lf 10537246859)) (node (lf 4094074909) (lf 1130533261996294212) (lf 4094074909) (lf 4094074909)) (node (lf 15369543845) (lf 8560036937906308562980) (lf 15369543845) (lf 15369543845)) (lf 94562496643088)) (node (node (lf 118208171532435) (lf 14227767348) (lf 118208171532435) (lf 118208171532435)) (node (lf 44535120453641) (lf 130851011411976) (lf 44535120453641) (lf 44535120453641)) (node (lf 1657385143260282928) (lf 1153049061915164752) (lf 1657385143260282928) (lf 1657385143260282928)) (lf 954857684640227372)) (node (node (lf 15503515783) (lf 882790748511567884) (lf 15503515783) (lf 15503515783)) (node (lf 102762089264516544363790356) (lf 738668410120208398) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3219847) (lf 1144031964036055126))) (node (node (node (lf 11074183301) (lf 123151745187864) (lf 11074183301) (lf 11074183301)) (node (lf 4362477615) (lf 1130494776941264932) (lf 4362477615) (lf 4362477615)) (node (lf 14967038111) (lf 114361021104176) (lf 14967038111) (lf 14967038111)) (lf 3490139)) (node (node (lf 95668115988618) (lf 95668115193886) (lf 95668115988618) (lf 95668115988618)) (node (lf 8523341871) (lf 1130534361642156102) (lf 8523341871) (lf 8523341871)) (node (lf 15638257831) (lf 9003056033251550101540) (lf 15638257831) (lf 15638257831)) (lf 10939170840)) (node (node (lf 253979) (lf 17046683712) (lf 253979) (lf 253979)) (node (lf 110514274869385) (lf 8560226073697495678984) (lf 110514274869385) (lf 110514274869385)) (lf 134706416615636) (lf 116559171977268)) (node (node (lf 15637717129) (lf 738675560569667598) (lf 15637717129) (lf 15637717129)) (node (lf 65426915254295) (lf 9932832788) (lf 65426915254295) (lf 65426915254295)) (lf 3211535) (lf 85765531074576))) (node (node (node (lf 11208302727) (lf 15033171992) (lf 11208302727) (lf 11208302727)) (node (lf 11363716799950764785684) (lf 137999850078246) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 827459) (lf 114362497499206) (lf 827459) (lf 827459)) (lf 3260777)) (node (node (lf 1543675923) (lf 954857684640104492) (lf 1543675923) (lf 1543675923)) (node (lf 1630403) (lf 17181925464) (lf 1630403) (lf 1630403)) (node (lf 16040960235) (lf 1062946276331159600) (lf 16040960235) (lf 16040960235)) (lf 878288799225069596)) (node (node (lf 10551960982613777399830) (lf 698136016694919176) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 15906513099) (lf 1153056753664835592) (lf 15906513099) (lf 15906513099)) (lf 17249001705) (lf 548928)) (node (node (lf 59926672416805) (lf 738675560972320788) (lf 59926672416805) (lf 59926672416805)) (node (lf 48934106505241) (lf 91269531746326) (lf 48934106505241) (lf 48934106505241)) (lf 3490079) (lf 954857684640038928)))) (node (node (node (node (lf 1335429) (lf 963880277192015888) (lf 1335429) (lf 1335429)) (node (lf 1433647) (lf 16845668388) (lf 1433647) (lf 1433647)) (node (lf 2056403) (lf 8560226081394077073430) (lf 2056403) (lf 2056403)) (lf 3408183)) (node (node (lf 109960357789828) (lf 900805692213329948) (lf 109960357789828) (lf 109960357789828)) (node (lf 2056383) (lf 1130534360165761072) (lf 2056383) (lf 2056383)) (node (lf 7047258181) (lf 130857453863016) (lf 7047258181) (lf 7047258181)) (lf 3506557)) (node (node (lf 116558232961156) (lf 116559910174766) (lf 116558232961156) (lf 116558232961156)) (node (lf 1035945575462789314) (lf 82472499068936) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 139654017630382) (lf 1153051260267364422) (lf 139654017630382) (lf 139654017630382)) (lf 900806791725080606)) (node (node (lf 15369347237) (lf 1098963530357309448) (lf 15369347237) (lf 15369347237)) (node (lf 5839167571) (lf 96766553096206) (lf 5839167571) (lf 5839167571)) (lf 141304358887647) (lf 14362001475))) (node (node (node (lf 2483134469) (lf 1008893184392282136) (lf 2483134469) (lf 2483134469)) (node (lf 131403384938639) (lf 16846225512) (lf 131403384938639) (lf 131403384938639)) (node (lf 1810589) (lf 17181212708) (lf 1810589) (lf 1810589)) (lf 3293509)) (node (node (lf 11611119757) (lf 123155772080156) (lf 11611119757) (lf 11611119757)) (node (lf 499741) (lf 1130537660042870852) (lf 499741) (lf 499741)) (node (lf 7986815079) (lf 8560081973902582349860) (lf 7986815079) (lf 7986815079)) (lf 10939170832)) (node (node (lf 117658348609682) (lf 1144037459110920244) (lf 117658348609682) (lf 117658348609682)) (node (lf 48933703852101) (lf 8707610875103090622472) (lf 48933703852101) (lf 48933703852101)) (node (lf 16443662547) (lf 140753058463832) (lf 16443662547) (lf 16443662547)) (lf 900815587817930787)) (node (node (lf 11208532105) (lf 936833944040112140) (lf 11208532105) (lf 11208532105)) (node (lf 134705007206597) (lf 9076734911060837531662) (lf 134705007206597) (lf 134705007206597)) (lf 3416479) (lf 94560952975376))) (node (node (node (lf 1105927) (lf 123151745204248) (lf 1105927) (lf 1105927)) (node (lf 3288702993) (lf 1130512369127571492) (lf 3288702993) (lf 3288702993)) (node (lf 1585320401457348688) (lf 130853695766576) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3408225)) (node (node (lf 26939175854093) (lf 1008893184392478750) (lf 26939175854093) (lf 26939175854093)) (node (lf 17114325151) (lf 140750777180230) (lf 17114325151) (lf 17114325151)) (node (lf 16577781959) (lf 1062940778773020710) (lf 16577781959) (lf 16577781959)) (lf 109962102112280)) (node (node (lf 1269899) (lf 116561655005256) (lf 1269899) (lf 1269899)) (node (lf 128107132035269) (lf 1153035862943596552) (lf 128107132035269) (lf 128107132035269)) (lf 69826975031351) (lf 139646432993332)) (node (node (lf 1908873) (lf 1130511268139532302) (lf 1908873) (lf 1908873)) (node (lf 118211661586583) (lf 134150351650836) (lf 118211661586583) (lf 118211661586583)) (lf 3490065) (lf 774706000279355408))) (node (node (node (lf 13355835527) (lf 1008923970718318616) (lf 13355835527) (lf 13355835527)) (node (lf 11437512784544503578662) (lf 1107976778201088038) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1892581) (lf 130855172161606) (lf 1892581) (lf 1892581)) (lf 3408241)) (node (node (lf 12013723795) (lf 1144008871808253996) (lf 12013723795) (lf 12013723795)) (node (lf 11953940559313576148996) (lf 1099005862830047336) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1941613) (lf 1153051258790969392) (lf 1941613) (lf 1941613)) (lf 900827138327379996)) (node (node (lf 999886538786652302) (lf 16845438984) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 15906513093) (lf 129751768203276) (lf 15906513093) (lf 15906513093)) (lf 2105589) (lf 117658683621440)) (node (node (lf 97318390292645) (lf 936833944576983060) (lf 97318390292645) (lf 97318390292645)) (node (lf 53332287234073) (lf 10067050518) (lf 53332287234073) (lf 53332287234073)) (lf 3227941) (lf 900815587817930768)))) (node (node (node (node (lf 1335431) (lf 15033171984) (lf 1335431) (lf 1335431)) (node (lf 61026049810471) (lf 16845766704) (lf 61026049810471) (lf 61026049810471)) (node (lf 9224371956932425629850) (lf 140747555405846) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3473723)) (node (node (lf 13624254603) (lf 85766202376220) (lf 13624254603) (lf 13624254603)) (node (lf 2056347) (lf 140754334122032) (lf 2056347) (lf 2056347)) (node (lf 7852564517) (lf 17181802604) (lf 7852564517) (lf 7852564517)) (lf 3408255)) (node (node (lf 17044108140563) (lf 8265096203806836424750) (lf 17044108140563) (lf 17044108140563)) (node (lf 1035945575395639430) (lf 1153003977105915912) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449976881) (lf 1044949469739286608) (lf 7449976881) (lf 7449976881)) (lf 963859941058854942)) (node (node (lf 56628540203047) (lf 698136016963354636) (lf 56628540203047) (lf 56628540203047)) (node (lf 16309215443) (lf 9530179598) (lf 16309215443) (lf 16309215443)) (lf 9445881521099733975230) (lf 15033983072))) (node (node (node (lf 4630814725) (lf 954857684640038936) (lf 4630814725) (lf 4630814725)) (node (lf 8781505959783715651726) (lf 16846274670) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6510338079) (lf 114360350015526) (lf 6510338079) (lf 6510338079)) (lf 3227975)) (node (node (lf 81604190059559036492267526) (lf 8265105201110486532124) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 4362592311) (lf 936857584546742342) (lf 4362592311) (lf 4362592311)) (node (lf 7449927751) (lf 1153018272636338212) (lf 7449927751) (lf 7449927751)) (lf 1335312)) (node (node (lf 13745439023113) (lf 15033172022) (lf 13745439023113) (lf 13745439023113)) (node (lf 48933166948361) (lf 8560172030501967134728) (lf 48933166948361) (lf 48933166948361)) (node (lf 9224480056519836713138) (lf 140753863868504) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 11677491246)) (node (node (lf 15637815463) (lf 1130534357749841932) (lf 15637815463) (lf 15637815463)) (node (lf 990909030104334484) (lf 82473304375316) (lf 990909030104334484) (lf 990909030104334484)) (lf 3178761) (lf 4295163920))) (node (node (node (lf 4764803079) (lf 116553870213144) (lf 4764803079) (lf 4764803079)) (node (lf 3691421747) (lf 1130537657895387172) (lf 3691421747) (lf 3691421747)) (node (lf 141302345474257) (lf 108864805060676) (lf 141302345474257) (lf 141302345474257)) (lf 3539297)) (node (node (lf 44533509398543) (lf 116558836432926) (lf 44533509398543) (lf 44533509398543)) (node (lf 1441187619047702576) (lf 1071971070926241872) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1908841) (lf 7305793455477668479024) (lf 1908841) (lf 1908841)) (lf 548888)) (node (node (lf 10478164998020038606860) (lf 117661971955796) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 936859236700815496) (lf 140746615881736) (lf 936859236700815496) (lf 936859236700815496)) (lf 16577880279) (lf 548918)) (node (node (lf 7181033515) (lf 85221681332238) (lf 7181033515) (lf 7181033515)) (node (lf 999917328870719638) (lf 6493992585651732906004) (lf 999917328870719638) (lf 999917328870719638)) (lf 3424537) (lf 900806791724777488))) (node (node (node (lf 7305658333200028598407) (lf 711654507326717980) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 516147) (lf 1130511270421233712) (lf 516147) (lf 516147)) (node (lf 1925351) (lf 127557308317776) (lf 1925351) (lf 1925351)) (lf 3162487)) (node (node (lf 1220629) (lf 116559775957036) (lf 1220629) (lf 1220629)) (node (lf 117111478853765) (lf 1130537662727225452) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906726061) (lf 8560226106682844512324) (lf 15906726061) (lf 15906726061)) (lf 954852741669879836)) (node (node (lf 303139) (lf 882790748243132424) (lf 303139) (lf 303139)) (node (lf 15906414733) (lf 1153030365653811212) (lf 15906414733) (lf 15906414733)) (lf 2089211) (lf 123151745310784)) (node (node (lf 103915728511117) (lf 792718756635082774) (lf 103915728511117) (lf 103915728511117)) (node (lf 778323) (lf 17181098006) (lf 778323) (lf 778323)) (lf 3162407) (lf 3624304656))))) (node (node (node (node (node (lf 90119) (lf 442384) (lf 90119) (lf 90119)) (node (lf 130304812884109) (lf 137998776336406) (lf 130304812884109) (lf 130304812884109)) (node (lf 2056413) (lf 7305703369191469744150) (lf 2056413) (lf 2056413)) (lf 3326247)) (node (node (lf 40133852274697) (lf 774704901304713244) (lf 40133852274697) (lf 40133852274697)) (node (lf 1564861) (lf 96767425839152) (lf 1564861) (lf 1564861)) (node (lf 1925315) (lf 15570108504) (lf 1925315) (lf 1925315)) (lf 3449251)) (node (node (lf 46732801187861) (lf 9371900847131911159852) (lf 46732801187861) (lf 46732801187861)) (node (lf 12027736550504451858498) (lf 78074452492296) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 8523735087) (lf 8560226107782356140102) (lf 8523735087) (lf 8523735087)) (lf 878296495940796446)) (node (node (lf 1368227) (lf 85221278679048) (lf 1368227) (lf 1368227)) (node (lf 1712209) (lf 140746884317196) (lf 1712209) (lf 1712209)) (lf 208914457788476) (lf 13423370312))) (node (node (node (lf 7158066364012550996100) (lf 85766202163224) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 91277957943850287122137102) (lf 13288824902) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6241820701) (lf 108862657576996) (lf 6241820701) (lf 6241820701)) (lf 3440961)) (node (node (lf 15944059559941) (lf 10469507100) (lf 15944059559941) (lf 15944059559941)) (node (lf 4362575901) (lf 138001863344196) (lf 4362575901) (lf 4362575901)) (node (lf 15906676901) (lf 17181868148) (lf 15906676901) (lf 15906676901)) (lf 107212852920336)) (node (node (lf 30238650327059) (lf 123151745286196) (lf 30238650327059) (lf 30238650327059)) (node (lf 40136939708425) (lf 9127526408) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315726385) (lf 140751447720016) (lf 7315726385) (lf 7315726385)) (lf 94568939257900)) (node (node (lf 88859811120685952352403462) (lf 747682759690207244) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933972254741) (lf 6125057700878335901710) (lf 48933972254741) (lf 48933972254741)) (lf 3162371) (lf 1008922877850550356))) (node (node (node (lf 10000375941) (lf 1008901980485435416) (lf 10000375941) (lf 10000375941)) (node (lf 26941189365777) (lf 2097307) (lf 26941189365777) (lf 26941189365777)) (node (lf 17114603743) (lf 17181229094) (lf 17114603743) (lf 17114603743)) (lf 3277145)) (node (node (lf 783713206178758790) (lf 7822194193255813709854) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 4228309023) (lf 1062958374113345606) (lf 4228309023) (lf 4228309023)) (node (lf 16040927463) (lf 1153030367264423972) (lf 16040927463) (lf 16040927463)) (lf 89620666875928)) (node (node (lf 1261056275853262868) (lf 14227767360) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 57730333745161) (lf 8560181037701221892104) (lf 57730333745161) (lf 57730333745161)) (node (lf 13724904574675183108148) (lf 1153055660595642472) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 109955995164724)) (node (node (lf 11879620745) (lf 698139315632504846) (lf 11879620745) (lf 11879620745)) (node (lf 1761367) (lf 96766955749396) (lf 1761367) (lf 1761367)) (lf 3244301) (lf 139646432641040))) (node (node (node (lf 4765048839) (lf 1144024264971190296) (lf 4765048839) (lf 4765048839)) (node (lf 64325524299813) (lf 891803996086911014) (lf 64325524299813) (lf 64325524299813)) (node (lf 140752589668560) (lf 134153572876356) (lf 140752589668560) (lf 140752589668560)) (lf 3342691)) (node (node (lf 10035389090457605750796) (lf 783720896652492844) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 614467) (lf 138005084799064) (lf 614467) (lf 614467)) (node (lf 1908965) (lf 9076689893756261417008) (lf 1908965) (lf 1908965)) (lf 123151745310744)) (node (node (lf 990895282651873420) (lf 139653010145376) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1925323) (lf 1153051256106614792) (lf 1925323) (lf 1925323)) (lf 17249001717) (lf 109962102112320)) (node (node (lf 1417261) (lf 1130534357884059662) (lf 1417261) (lf 1417261)) (node (lf 53332287348821) (lf 140747421188116) (lf 53332287348821) (lf 53332287348821)) (lf 3522845) (lf 94562295316496)))) (node (node (node (node (lf 1106053) (lf 116553870213136) (lf 1106053) (lf 1106053)) (node (lf 8707709976289488486540) (lf 1130538756467507222) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 2056415) (lf 8560181045397803286550) (lf 2056415) (lf 2056415)) (lf 3391797)) (node (node (lf 9740205143287027277830) (lf 7822203199355556839452) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 2056381) (lf 1062946279485440048) (lf 2056381) (lf 2056381)) (node (lf 1876069) (lf 16509747288) (lf 1876069) (lf 1876069)) (lf 3391869)) (node (node (lf 85771907383428) (lf 11677466670) (lf 85771907383428) (lf 85771907383428)) (node (lf 127008023060679) (lf 8559955857719852957704) (lf 127008023060679) (lf 127008023060679)) (node (lf 1144045712696983726) (lf 140750776631366) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 89620801306654)) (node (node (lf 10773348923200854310916) (lf 1130533257969762312) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 6510223377) (lf 6051207674188580175886) (lf 6510223377) (lf 6510223377)) (lf 1720444884026638398) (lf 14228414548))) (node (node (node (lf 2483101701) (lf 1144000075715018776) (lf 2483101701) (lf 2483101701)) (node (lf 131403519221903) (lf 2056280) (lf 131403519221903) (lf 131403519221903)) (node (lf 15101304989) (lf 129753378816036) (lf 15101304989) (lf 15101304989)) (lf 3547567)) (node (node (lf 11610988683) (lf 7822320292945868685340) (lf 11610988683) (lf 11610988683)) (node (lf 499765) (lf 1071964473856475204) (lf 499765) (lf 499765)) (node (lf 9003074085041038983332) (lf 7231916400593078714404) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 107213926793232)) (node (node (lf 118208171532423) (lf 14362001460) (lf 118208171532423) (lf 118208171532423)) (node (lf 57730333745223) (lf 134149546344456) (lf 57730333745223) (lf 57730333745223)) (node (lf 1657385142991847472) (lf 1062977062656868440) (lf 1657385142991847472) (lf 1657385142991847472)) (lf 963864884029186092)) (node (node (lf 1035923583015338118) (lf 1130511268005314572) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 102762974726248130400632852) (lf 8560027918612425900046) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3293443) (lf 1144031961552699459))) (node (node (node (lf 13221666949) (lf 4295409688) (lf 13221666949) (lf 13221666949)) (node (lf 3288719377) (lf 792723704772952100) (lf 3288719377) (lf 3288719377)) (node (lf 17114587295) (lf 11811881008) (lf 17114587295) (lf 17114587295)) (lf 3539291)) (node (node (lf 95668115988614) (lf 8264925058224903012382) (lf 95668115988614) (lf 95668115988614)) (node (lf 8523341855) (lf 1098987171132375110) (lf 8523341855) (lf 8523341855)) (node (lf 16577847527) (lf 9076843009546522525732) (lf 16577847527) (lf 16577847527)) (lf 4496719896)) (node (node (lf 1286299) (lf 1008922871206674496) (lf 1286299) (lf 1286299)) (node (lf 128107132035271) (lf 8707800026287440527368) (lf 128107132035271) (lf 128107132035271)) (lf 2023543) (lf 117658683621428)) (node (node (lf 1450121) (lf 747682759824424974) (lf 1450121) (lf 1450121)) (node (lf 65426781003799) (lf 127553281785876) (lf 65426781003799) (lf 65426781003799)) (lf 3244303) (lf 10469212176))) (node (node (node (lf 13355786375) (lf 17046683672) (lf 13355786375) (lf 13355786375)) (node (lf 65425170161703) (lf 1044926383417786406) (lf 65425170161703) (lf 65425170161703)) (node (lf 843843) (lf 13288276038) (lf 843843) (lf 843843)) (lf 3309929)) (node (node (lf 10134659219) (lf 1008900880973856812) (lf 10134659219) (lf 10134659219)) (node (lf 1663171) (lf 1062977065811017832) (lf 1663171) (lf 1663171)) (node (lf 16040943819) (lf 1071953475720118320) (lf 16040943819) (lf 16040943819)) (lf 89620667072540)) (node (node (lf 10551960982613777399822) (lf 698139315229851656) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 14027415693) (lf 78074720927756) (lf 14027415693) (lf 14027415693)) (lf 2105591) (lf 1597504)) (node (node (lf 59926672416781) (lf 747682760227078164) (lf 59926672416781) (lf 59926672416781)) (node (lf 53332287332425) (lf 96767089967126) (lf 53332287332425) (lf 53332287332425)) (lf 3522847) (lf 1144008871808172048)))) (node (node (node (node (lf 1597573) (lf 1144024264971190288) (lf 1597573) (lf 1597573)) (node (lf 26941189316623) (lf 11141341222) (lf 26941189316623) (lf 26941189316623)) (node (lf 1728667) (lf 9076734915458884042774) (lf 1728667) (lf 1728667)) (lf 3424567)) (node (node (lf 1006739467) (lf 10469408796) (lf 1006739467) (lf 1006739467)) (node (lf 1466523) (lf 1130537658700693552) (lf 1466523) (lf 1466523)) (node (lf 7047258149) (lf 135255500439656) (lf 7047258149) (lf 7047258149)) (lf 3539325)) (node (node (lf 954848892909928580) (lf 117659421818926) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 963880284776317062) (lf 7674521149379438624776) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1144045712696983726) (lf 1153052359779008582) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 10940039198)) (node (node (lf 1026915284114751620) (lf 1107970729612066824) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14430150867) (lf 107761669537806) (lf 14430150867) (lf 14430150867)) (lf 141304358887615) (lf 14362894422))) (node (node (node (lf 4630618117) (lf 94561624227864) (lf 4630618117) (lf 4630618117)) (node (lf 7010555477762724118670) (lf 15838576667) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1826911) (lf 96768163708966) (lf 1826911) (lf 1826911)) (lf 3342661)) (node (node (lf 774704907278172292) (lf 139648446742556) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12684992669) (lf 1107993270875504708) (lf 12684992669) (lf 12684992669)) (node (lf 7047274567) (lf 8707655926492527198244) (lf 7047274567) (lf 7047274567)) (lf 10939187216)) (node (node (lf 117657878806662) (lf 123151745286198) (lf 117657878806662) (lf 117657878806662)) (node (lf 57729796874309) (lf 1153012773199069192) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443662515) (lf 1071986461069115480) (lf 16443662515) (lf 16443662515)) (lf 900815593925050414)) (node (node (lf 15637733541) (lf 1044920335097200652) (lf 15637733541) (lf 15637733541)) (node (lf 121510330671253) (lf 1062927584633487374) (lf 121510330671253) (lf 121510330671253)) (lf 3482023) (lf 95660598820880))) (node (node (node (lf 1006706695) (lf 139646432886808) (lf 1006706695) (lf 1006706695)) (node (lf 4362477585) (lf 1044925283906158628) (lf 4362477585) (lf 4362477585)) (node (lf 1585320401457315920) (lf 134152230699056) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3440993)) (node (node (lf 44531361898509) (lf 10603724830) (lf 44531361898509) (lf 44531361898509)) (node (lf 1441187619047702576) (lf 114359611883600) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16577781927) (lf 140748629147686) (lf 16577781927) (lf 16577781927)) (lf 109955995164696)) (node (node (lf 1286173) (lf 117661166649416) (lf 1286173) (lf 1286173)) (node (lf 114912455598217) (lf 1044909887320686600) (lf 114912455598217) (lf 114912455598217)) (lf 13798732086116386390102) (lf 10939269174)) (node (node (lf 1044931881714614408) (lf 891797947900542990) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 135804653068487) (lf 135249863294996) (lf 135804653068487) (lf 135804653068487)) (lf 3277077) (lf 783713199668314128))) (node (node (node (lf 11208417415) (lf 1144031961552699416) (lf 11208417415) (lf 11208417415)) (node (lf 11437512784544503578646) (lf 1130538757541249062) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1925349) (lf 135253218738246) (lf 1925349) (lf 1925349)) (lf 3457393)) (node (node (lf 14161207443) (lf 11543248940) (lf 14161207443) (lf 14161207443)) (node (lf 97926681115941660810297348) (lf 1108013062084804712) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 893035) (lf 1153052358302613552) (lf 893035) (lf 893035)) (lf 10940022812)) (node (node (lf 999903581552459926) (lf 738675560167014408) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 14027366541) (lf 135249326424076) (lf 14027366541) (lf 14027366541)) (lf 2007273) (lf 117653516083264)) (node (node (lf 97318390292621) (lf 1098963531162615828) (lf 97318390292621) (lf 97318390292621)) (node (lf 12691760790363645214744) (lf 127553416003606) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3260709) (lf 11677319184)))) (node (node (node (node (lf 1597575) (lf 17046683664) (lf 1597575) (lf 1597575)) (node (lf 61026049777679) (lf 13153894427) (lf 61026049777679) (lf 61026049777679)) (node (lf 6510321749) (lf 8707908120375079010326) (lf 6510321749) (lf 6510321749)) (lf 3506491)) (node (node (lf 11476787339) (lf 954848888547098652) (lf 11476787339) (lf 11476787339)) (node (lf 9224227824150015983770) (lf 891820488761327684) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6778560549) (lf 134156391448686) (lf 6778560549) (lf 6778560549)) (lf 3441023)) (node (node (lf 30238247673875) (lf 8265105211006091182126) (lf 30238247673875) (lf 30238247673875)) (node (lf 1646665) (lf 90169080578056) (lf 1646665) (lf 1646665)) (node (lf 7449944145) (lf 1062963868517204048) (lf 7449944145) (lf 7449944145)) (lf 963857187447791646)) (node (node (lf 10846928735012479320070) (lf 698139315498287116) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14430134419) (lf 127552879132686) (lf 14430134419) (lf 14430134419)) (lf 9445881521099197104318) (lf 17046986878))) (node (node (node (lf 9463472261) (lf 1144008871808172056) (lf 9463472261) (lf 9463472261)) (node (lf 8781505959783715618958) (lf 16509747227) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8523604055) (lf 127554489745446) (lf 8523604055) (lf 8523604055)) (lf 3293511)) (node (node (lf 9961448974183116652550) (lf 9371909845535072895004) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 4362592303) (lf 1130517868967493702) (lf 4362592303) (lf 4362592303)) (node (lf 7449927719) (lf 8560172045895129923620) (lf 7449927719) (lf 7449927719)) (lf 548880)) (node (node (lf 48929945346069) (lf 1144031961552699446) (lf 48929945346069) (lf 48929945346069)) (node (lf 57729259970569) (lf 8707745983091911983112) (lf 57729259970569) (lf 57729259970569)) (node (lf 2007157) (lf 140753998102616) (lf 2007157) (lf 2007157)) (lf 963865988708352046)) (node (node (lf 1368201) (lf 1130537656284774412) (lf 1368201) (lf 1368201)) (node (lf 1098999269653364884) (lf 7674521155976508391444) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3211529) (lf 109955994812432))) (node (node (node (lf 2617368583) (lf 123151745286168) (lf 2617368583) (lf 2617368583)) (node (lf 16308920467) (lf 1130538757407031332) (lf 16308920467) (lf 16308920467)) (node (lf 1153045214564942032) (lf 114362363281476) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3162467)) (node (node (lf 26939175837705) (lf 117658348077086) (lf 26939175837705) (lf 26939175837705)) (node (lf 175926223028272) (lf 1130534362313244752) (lf 175926223028272) (lf 175926223028272)) (node (lf 7047274569) (lf 882802289893998640) (lf 7047274569) (lf 7047274569)) (lf 116559171977240)) (node (node (lf 103914386137229) (lf 123159530176596) (lf 103914386137229) (lf 103914386137229)) (node (lf 1044945627757707400) (lf 8707908112678497615880) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 17114783975) (lf 116559171977270)) (node (node (lf 11745468587) (lf 137998239465486) (lf 11745468587) (lf 11745468587)) (node (lf 1108007568553951382) (lf 1153030366190682132) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3375389) (lf 10603446288))) (node (node (node (lf 1122313) (lf 86871887822876) (lf 1122313) (lf 1122313)) (node (lf 516139) (lf 891809493645049904) (lf 516139) (lf 516139)) (node (lf 1990887) (lf 129756331606096) (lf 1990887) (lf 1990887)) (lf 3211639)) (node (node (lf 29139004465171) (lf 117659287601196) (lf 29139004465171) (lf 29139004465171)) (node (lf 15369674949) (lf 1130537662861443182) (lf 15369674949) (lf 15369674949)) (node (lf 15906676909) (lf 1044942872669519940) (lf 15906676909) (lf 15906676909)) (lf 1008892084880695324)) (node (node (lf 319523) (lf 1130511267736879112) (lf 319523) (lf 319523)) (node (lf 1062970472298791108) (lf 936825694213242892) (lf 1062970472298791108) (lf 1062970472298791108)) (lf 2056435) (lf 123158389325888)) (node (node (lf 130304812916909) (lf 1130511268676403222) (lf 130304812916909) (lf 130304812916909)) (node (lf 12765570287955020955674) (lf 6125057705276382412822) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3211559) (lf 4295393296))))))
set_option maxRecDepth 524288 in
private def p19547 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x390610385009c7f03b40954e3d8902120c0134e3b842a032a70fc2e504e2383c7158e1f0c7d0f4e1e9841c9c7312f418446858ab6123233ec05d098102463108684811f1a2433e4001811e00040484e3785c600c417b4e358b8618843208de29c6713b42884e31898e14426ecc5d50bd5078e0f1829e8c6737643194e2f80621a3a716c17f098609c40d24e2b82fe13140d24e29842e068a713c21501a1130617284c107920c2a712c2d5089e0462711c66f09c107de0fe81f7053d38866cc863a9c3f19443024e1d881a0dfa248c49109c1386e2e186210c820c2270ccdd10cd1385e10c81a28d1f0b8c24d83a505ed0f8e176834d0d1d0f861f0840b07c5385603d8db49c270e5c1ef44a98a6612a42464e11874e0bda32fc2eb0cbd38361388e0c9c1f13041e8830a8b8319442e04e0d82fe3812705c0bd1c1318042e7c6810b9d381e009800f0261381625c806303490c5617683149c0704ac700c6030bb319cc2ec4ca780ea0c6233fc42b0cc31114230413988e6155c330868b0cfd04d609c801b02692cbe6538c3504d22f6258fcb0b165e09a458f4dff81de043a6fec021015a359a6fdc4b709c137e625681969bef0ecc20e4179851a0a1c22481789beb03bc0994d219a42347428c8d1e9be715f428946718c4219c26f8c4e11bdf19a434486390611063e0be803503e2063a6f6c0ef022911a604d80ca81ef054407b841c88cf11a420084668d3f09dc34f86178d0e185a0b3c14f02cd37ae22484609bd30e6429e4de7813603226f2c5910a19375602e8dd49bc71314184c2e50611378617280670615377e0c384d30919377628a85bc9bb7022c2f9c5f31bb31a2c2df4dd78a2a19a26eac2e50612022c6e9c6390d1216f2322c6870c891a3e02283028a7312342bf8539083916d634785b50caa114a17ac2e305e90c1e17283069ba31a2431c4dcf8812106c1c04dcd82fa063a6e5c2370a2136f615785829b3b15fc6ce4db785c6125419b82f49b67171c2fa4d9d8a6a10726cdc495067613826c8c0ef0221167e22782d50b3d16b62d68452988310c417c8380987f0534163812102d90c5e15f8316987b0aa42108439187711542d6c2dd02ef196432d862a823305440bb41138226004c08c45ab801a16b42d5431d80f20c7261cc45517db163c5cdc6990ca5177634385dc863b0bb41ec84d506392e661698080876b125c0c743b187620ed420e4b8d801600046de45a185da0d3c265831a899b013c08a431785520b720dec6890cd106be0f3825a819f03bc09b40818afa1682004c0df00b2016c02b80550012033c5c68bed17de08a46ce400981be0384040805b00ba015c02a8009000231b45cc8c4b187608a40c381af0962134c26681b118ea31c461384971b3613846d9866b0b5a17cc0c781f106ea31ca067c0e10102016c02b805505da06f461e8a171726286461f80cf019605c40508b9b18720d2418b83d506e6107261fc1bd00b601540708c3d00ae2e4c6e08c3f01be30dc040822f18862e6c6db83750a3231025cdc0551b8230fc1768d91063a13545cd4d9180aa370461f83d91737364462241bd81be038402b80551b3a06f46268229173506f602a8d9d09b2037c02d8057037a36dc1a48db8837b01546ce808100ae372c1158229037a2e846cd8b9e9b97136417680df010201546e0831d18a20f646c88c589b930bac0c28051004d371e1cb841c9b8b0d2c6df49e793ce279420e46358ca218d26e1c68b0be537061a78dbf899636e22fdc04d022916ce2d985fa9b7b12542708d8d05ed191e33986469b770bb418b4db985da0c626dac2ed1b6936a60c980268bd336a42f44d91896a36426dbcb97189208a461c44d78afa06bc26984d70b4136d626c83189b6731746ce8c389b63061c0d74daf81de04c26d6c39108c1179621785e49b57077c12c823c9b531a6c3294da7821a042c0134da588620ef26d1c4d51b430bb418e4d959b2a11526cfc2ed09b20c726cec18709b206ba2e3c6810b8d366e2598d908baf19cc2eb4d998d1618ca6cbc5d50ca9182634886089b2b357432a4d938c6a19442fc4d51886a35426c8c00b0002125417a8d8f89c23636319868b0cd5362e0a881550191362627685009b0f184434386929b0b077c11c4d8383be13fc0ca820a890b11fc242850c9b0311d423b850c9aff174434a4677814613d46bd45b78b6e19da6b6c2b11ad935f60c4818b053d35ee0ef820e8bfb17f434486309af30da420e4d65857a35926bbcd6905b5178631285d58d22178216ccd6905b116e62dc85d49aeb03140bc40f781ee05da307c6910c1d35ce17782f1083935c612b82dc9adf03f429f83be9adb10a427d85869ad7052c214815a9ad335743124d67822a058a6b2c25d04ed358e21485848cbf12a4181462d8be2145634485fc8a27144c23e8514819b033400c80ce8b7716ec31645a98b52197c239460d8cf21832305c69b0c15358607780269abf05440bc4675872e0efa296c52d0b0e19d46aec6910d1d356e0a6825705820b740b78d598c46355e34d85e88bdb196c2f646998d361a626aac2dd1aa71a6434d86229aa3053c05a85e5856e059a2e8c5b90bc90b860a580a902ba039c2f086910ba105960a7816485bf0b8413c82de9a9f052c21182a702b511660a6843d058205b222bc45907f2115a6a6c2bd05bd) (ReplayFast.packedGroup 6 0x79627881e4996b00c40464cb3866637ea658c02b00ae394a657c051060532b61b5841c821304240c84229845211a2655c5c11c451a6e027869a985b12fc70b4c2b80f63712613c4bf0cb1308e03c8dbe975f132c5d74bff897e00ac0698bfe980b127c17a45d7897a00ac0708dd489e70d9c27941098bae0422600c4bf00b6036c5ffc21f17bb022c6ee81a2975f0d3c6534bad86421a425d5c06901361a025d4c03503d637325d3c40107bd2e3e01e8497171e0bdc31885150492068a5c7c33b171d2e46021820c971f127c6e68d9305ed2e2e40a87bf02461f722fbc06f0789175e2eb85f68c2b10d40b242778b4e185413b480980b63942347c6810d17008409b4607898a019c10c86068d03131403385151c76068a339c23509a636c22e7c0651c9d000e0018b908b63114c30e86548ab3018471c821b0b9d03ae1e68558800730ac00180eb038630b2075cc290ce601842d8831f096e0c246e88669000606ec331880901d62e2a339cc27000601b46cf40eb8792206a060c4d11b41000e2d884e90b6230a40e780eb063e2ebc6568cb50d22330c1a68cbf199219cc60280030986333c2b78cd08007037402f863d01821a042ff80031b321a3c666868b0ad6333a345c2710d1519ce0498e4d175e32b465a80c102d204d2075c1cf0b6230a4075831f17562e9c5c7852b196219445d4867297570c7c1a68c230a5632bc24a8e2119762ea62b78cbc81d7073c2d880eb185119ce02f8cc50ce632ea5c5c52b197632e42b38cbc81d7024c18f8b8b01d62e9e2958ba881d72ffc0758b8f8a5632aa075c4b90a5632c46f180eb1ba219a42708491092a32dc1be8cae9717024c1a68bdd171e2e9c5d68bab0972084c0678b8a97bb308c2958cb3195e12e46cd82130cd214546608c01019e2f72726c4b11b41387e6e88de29c1f0b54704c44f1abd380624a84e09b0719a46fd44a989da12a26bac49309c1300e092830a90130374612468b8f76048c4044681842e1a02060c0dd018116c6344868b0b612ffe5ff805f180619cc600468b8d121a2c6144d67886a058a5f5c3bd08260e024abc40d08c116c62d88beb184e255c6154b7b889205d234dc3b90cbd1a260378dba8ccf113c0bd464194a6295420e45b183aa16c403581cf037e36ec34d45b180d6199c61440eb81d6033c34440eb9c020b945d48cab16f605fc6f18097006619042d880eb026d330602f8e4c97b712e40d140c180be085c0d18e090181199e6dd86668d372e446138c23184a1a4603086728c0f181c6f1468b98560ca461346899c022f745c5867317b51a1e2248d5e8d0710bc0b14681817e38240d146678cce33041958cc88cf3102c1df46739bc6131410b86078c82181c0d1466786820ca4661431b89b20c6a332c14f1acd0b8615882e089af061c26b4663865e379232dc0571c99196602d863c89530bac254465180ce387a1dac2e51c1d05f60be83b482b7052c0ad416b829a05aa0b7c14d02dd06460be819082bb052c0ae4159829605620b6c14d02d9069e0bf81a6833f05fc0cf430b85ca0c2a0d1c17f034506860bf81a08c9f0b446ba462f84b2360a186c2e5061900ee19d803a8bdf18bc2f745e78c5e179a30fc65b0c3d188632d86588b6318842d845af8ca216ba31fc6510c7d172632885c88ba719e42e946118d0e184230ec6910c39169e34885a68c871a6c32146138d36184a326c6730d050d9634083648b8b1a2c2e2400d8d120032239c66708e5192e33284728c93198c23943ff8c9e0ffa321c64907fd187e32683fe8c3b192c1ff43658c860d92142c61f0509186e30e82848b4f186c142400d8b4e00322d7c5af001916c62d8800c9c8b053c7224e5d89a20c5271cc0611c7138162178dea8cfb0cc433e4ca785da329a6fcc1851bf137a62bf8de8831f12640c74de380ce378a2f2c14f0bc903ee0a980fa8a7b15fc29e41e5831207922cdc57d0b3516762be859c82c3053c0b04163829e058a0cbc185032d13ce2c084f286370bb418d4261831609821d0c2f1074105d60a8817482f705440bd417382a205ca6b1c2b51ac50f6626a83d88b3f15f42cf4e0180c2019c5d3428b872e0f6a109c33b1cb9069625c817f1bae0692106c20d0516084a095c06302fe04ac7008e049c230cec7084e67812e02fa01dc03b1c2139960378e6389a236e2710c4b51bae383231cce21061106f625b8639037a37ea730c0f5026d181e31086068c730b9431c830b078e04da72fc02101952e662258b989cbb00ec6cd8d8d1c2130e621d8c389baf375c2704df1892a12dc6f84dfd886a37f2708c2e3092a384272dc05b09c2170c7284e598bc20b5a727c2e51c9d37de079841c876f0edc6fb49578796255a17bc2e305ed395e0bf81a49cab12dc1844e5381a6022a728c02d02860232727c3cb0615385e0bf8e169c9b12e431e4e4b813a1072724c0751b41391e06f808a9bcb124c6fd467189da37922e1c6710b8504ae076813f02550f5e6ee808887a70f5c1e943d985da01e41ec831a9c5710c41df4e2989960c66176806f0631172e34485ca9c07017409e80ed04e20f447018e2a8c331a6c30c82848c7b05fc71443c585da132c1a9831881231564048860687830f0420183c486070bac18145cf817e173c31e4e458866058a23bc4770a21390e209840d07b538d602e8e350119)) (q (ReplayFast.packedGroup 6 0xee18484ed007627a44d049f3805e00ac4d249e9894214024d0c00714651d260268e7e8077001c01d8a328a7b0bb46d4403b898e0c24276828d053208244d08411052615c401d8417098e05540a9828d053208246e48309094e06142768409052e15cc1dd853d091a005c2b98153029e045c274878b0e9227dc37a49a182aa054c6e4831f1cc625bc4c0897d130f0c8c4c3496f92de0c9c19e8ac092df2a7c1988aa4800f0c24003896f13420dd418f8e6313d227be1a3833f154927a64c0832512f926864b78007063e286c0a98155134237244f4896b12ee26140f5803519720cac2fa89810b8e333c577896c93d3001c4eec347068a2b5a4d0c9a1067e0d1455149a1930a0cdc4be496f800e0c7c50d89dd13d20ccc4d084dd12dd27a64f48a1a93bb001c50d89dd13d314844c849dd82aa054c6e48a1b067e148455749c58c6a2682003c0071459270602b89dc93431484565499f8b8219bc70049978a42286a4b7cdb503ad19ce0158635896e37522acc0e501be26d2258c0df13450c7606c80df1339084e04b80d50ab1014e26786708077167428640079436054c0aa803b000e25ac4be8dc912ee32e42908dc3132219ac0aa81531b9225dc24b8dfb0a5626040298984800f288450d830902a6053c0aa8dc9000e269401782130cde170470b8141028626844cf82f3809e37fa109c15502a637244d284970a4237ec29589bb136226d4029c3491cc5001e003815502a6372429583751851001e06f802b03d632e430d85f5000e171c055403b94360c2401d85bf0b82366433789971b3500ee1098031092a00ec6cc866b0a42366c71e8dfb096212e402989b11596299c6588d9f13ad014e0298a75160227043398cb113d1014e18e80530ce226ec74c8a0a80a7284474c89c4807700c424a82f300760bdc1d1863501be022c029805b029e044c4f740538c6a037c045805d02a605540c381b312de27cc0298e9c92df053c0894635829e044c4cf421392d6084c25c897b036625dc65c85f90c6a265a109c037092a054c0a784e1042619ac4b78d991b860bdc71083a312ee013408b4e9d85da009a4cbc4b5096612c424a8e9d1322265c338899a9d3b00c417a4e9b89da377a74cc141001138fe24a849714f601445274e3d896a138251dc15302aa38f24f1c55b13c614f2239c5b308e523b651d818e8613286c51c830908361024476804507092bbe04b80d5015523b6476897294c3289c1928a3291db268c4768527146528ee2fc85c1001123b620d84090706298424c8ba90bf2170451d8309005205540a88dc111da36c4658805d00b62b3e4eb8aef14cd23b62bb88ed066215e457548ed851a07bc14c820f159e102420b8ac1067a2a7c02789f3077e09a41d488ec95572aac55e834315812aae196833115ad298620d8153081205545558a6093ef151408389f694c315e4530463385ea18cc0454e2782aa0544577c23501a12b1e02d8c2c951f016409e8e3e9477147451d49b99372086c10b8a729373106c2088409082e273c10c89e68e5705540a880d086130a3414c820f0836054c204815506122a3c4d5872b149e07c44dc83848e57106c0a9840902aa2aaa184c3090836054c20481550e5607b40f789a5155737241c24a719bba022a395c28d0532083c3954a5985820b6a395c15302aa1ca4395802693730bac394802686130a3414c820f02a605544dc8309004e061452c81eb0e51278e2b9859c931b0d341a581d686133a6453889b902aa054417582ed15562b1c01b84c500ce0c2452c81eb093e37344f185f0861329c41768ac700ce13141758aab006e05540a8830915de07344c680df064e022c2de89e38a2a18f44f1430994e20bb45638067098a0bac55583251c4e18fc1844e2780ce13140aa81510c0a33044f1c1a31c4e278a74cc41b02a610240aa8187004e0bac1c24e97937614844d54e1782aa054470b80c913393a562108d770b0d3a4e15e827305b6185e30b862689df1604277841c9d2306240c382369d1f10cc050809b083a0a3c0b34e8d884639a2745c12d025e009a744c43b0296108c30e4e87872e0ef2742c2eb05de0dfa6cbc4230562365c2294e8388460ac46cb8454881b104c20683de9d0317a422942b1856202a40ae4e7f8956065a11fc5610896167211dc23f052208ea737ce6f0b0d354e6a9858c8d2710b473b43af875e1a4a73ec2cf0886163a73dc0771b5d39e62158e4c9cef111c2d18462875f19141d7464b8b5e192a73ac2c30b1939ce15785450b0939c6283858e9cdf187c34a4d879ad2161a2dbc2af1b0e1612297c5b70a5d39b61cb83dc92af255c1c14e6b89aa0c52734c10102b5361e6c3826c9ca70e5c1dd4e4f8aaa1632726c44508c5176e2158462828b05142ea85da9c7710bc0b34e2380f236ea6e9c05b066213140468dd30615388624f8ba89c2f015c06c80889ac301c46b04e11898a068a6d8cba901be376a6cfc0730ce5183624b802f0b7e16f46e1851502fa06445ed82ab03b6183230dc02f01be376c65c4009811a0024000460d8972016c5ed8e5704ba0b14112860d0c35333e03a8e62999b00b472886331c21332625c84e0998b12e46cd4cc3812e067c05e81270b5532be2568cae997f127413480890be6064265ec53704c132ee06c8dd49973125c5d44cb78c4a0b6a278c02b1ba9) (q (ReplayFast.packedGroup 6 0x134c51c898713ee126c278802b1d2d13c625c800700aa00ec04585bd0a2a2f6c27882191baa29fa278c4b900763754565449b800e015401d8a8b136e29bc579802b0935134e4c38a3913ee01f451c84ed000e01c4039898700aa00ec26984f11362299c500802b011616f428a8bdb1c1a08544c88ad089e300ec0038055130e01f40398071147213b426986731345134e56289b714de282401584c50ca2022c57b85bd1316264205fc215034501f64c3800700aa00ec51c807d158a29fc4eb89b1012e27bc65885bd0a2a172c6608a67017e085410d8acb09a638ca03ec00700aa00ec03e8333096e13c425b8333133a386c4e544a9892a0bd203ec00700aa00ec54589b713c200ac4da808b0b7a145403e8a0900ee29bc109c4c50cb101f651c8a8b13c226dc00389b504262bcc276803b00aa00ac04585bd1ba212a42538987003e01fc08d83b500fa2bdc2698ddf0c6a08542ad85168c6b26d402a802b011616f42e58e668953261c0038055007628e44f989f7011616fc6e184a9158a29fc320817d14a512a601d89f31472261c4fb8635000e01fc0eb81ad00ee00ec02a89f31472261c4fb808b0b7a37442df8dc3003a2a2c52b89b713c228247108db104260ed4554849d15e62bdc2548af493ef26d456289ef868a0cfc55e8375153d26d6199833115c125ae4e68e3914b512ce4b58a7f15162a4c2598dd4935712fc61681a3043e27424c3c293000e01d414c807b046e015451c898713ba0dd44da8a9314f6298c4e88a8b13560cfc5ff49b5936a27bc4f2852113c127be4e585bd0a2a27a432d8c2715e527a6537852114e5277627684d10a2126d651c837513de26b6554833d15c1261e003803b135a261c4ee8adb06862b824c3c07500f201ec02a89b5136e28244f08a6f0b8a261a4dac05500f601e403a852b001b276c50189b514d6272c0158097042e00324e5ccb1134526b6149800700ea0a6403d823700f228e453189d1151626ac4fe8a8300560d146008cb1152616f427684d10a2a383454c850f0b222a6a4d3cd950b0d2696535821713b514f629e8a628457134c1158e329343104414c82930482105c1ee8a05139227ec5008a0b141a0f2410f8916932b054c0aa84870912009a1f2c4110236105c1f28293053208dc4e88a7f14c62a4c54c821f07a2245a4c8c4cf0a21262e10a898a821312741348108931714540d14987805632c404b800d801a16f2316c62d1b9926160a98155030e01ec013419f893e00f4093cddb1b9900360bf85cb0a2a068c0cf80bd08de049c0064981888605ba4beca8315ba30b4535497788520ad42c3496d9ab20b6a4b5ca8b066629fa3f2c9b90fed17d61f6812314090c262b083da808705041e58dd28077001c50d89a301aa037c4e5806912e5001e003828d053200ec0e4820880770c24003803b094e010c0cb403b861200ec1ba8a211436268c01b8a1303d638842fa85c715de362c4e5431d94c2288201dc41b0812001c01d8187063a0e02320c41b0822102420b89b103d619022e2c9e1042e29ba2acca4b042e2732258c4ed1c610c760a9815505d60114013403b9456286c14c82931b1608dc01d89a7133a037410b87f68077106c01d8a2b000e286c204838101c6054c0aa80450d7a009a17dc29905261f9201dc41b08120bac1c0400794360a64149831d05f626142ac803b15ba001c11c8a6b04321fda003c31d0962286c00381c10b89175e14c828d0bae06dc10447f3898a375217dc31d0836054c204815505f625ac3f9897692d70bec50d896b0a4626424b5c28d053206341048a1b0612001c18e84b10b8a175e2508d8885f70c2450d8007063a12c42e284a10532054c146815505f60cb419c8a9f1b9208242918d8915950bee50d831d0ab2001c25885c505f626c402e815302aa175c4d28dc90ae626b43f4c08b0b7e36644b645d78612128450d8299051a063410485231b1226ea17dc31d083610241c0896b0bae0bac1468299031a082450d831d0ab2054c0aa82fb0d56009a17dc28d053206341048a1b063a156417d87e88baf286c18e800709621714184841b05320a342088409082e25f410486410942175c4c0497d863a25f24b5ca1b03d6079c18e8309000e12c42e284a112d6175c4be89819b12296a4bec41b02a610240aa87f292db1f9c17a496b83d6106c0a9840902aa1fcc52945c58836054c2048155136e17140f5896a8b8b26dc4c58adb158a15642e2496b94ae1fce6e483808b8b0174196802b011616fc2e28aef1b1627823f3c46b1ba912c600384b114651cae3958aa506722b5a395c33d06862a8a258c4e91b7d126e0458ddd18590f5e02d83d718590c760038a330076286c14c8153051a0a4c0aa849b0412372418e896b132225f42588981036e08e44c382130e5625b229ec9a714e6299c10989ce896306140a981550a790c7614682990936082401d8a1b096206dc4dc831d052608f40c2815302aa064c359c6b3004d1f9611c872a8ae700ac01889ac89630a3414c849b041200ec0aa82990526054406881b70471126e1848a1b06ea126c258803b05320a4c2b981c1047115ce50d82498ae6093412487e68ae71f9412987f28937286c01d896b093615cc4cd497b9b6602aa24dc1c112fa265424d899105320a4c4bd82390e5625b402f81cb12f625dc5d4862d1859) (ReplayFast.packedGroup 6 0x28e4250837d03aa007c04a430b947205540a780b703ce106c18e807d0616295c5548029893e00a200fc4a1147205540a780b709fa079c20d837900aa01bc0368069063a007c00b807c8943003c01f80068837053c0aa8205016d0c3654f8a650d22274a185c14f02aa02dc0f382fb092a00a42958c2885f714ac5514029807a00a203eca4f14f600f403e42f5934a2a0a00bc2f51472053c0aa80b7040a005a17ac41b0822102420b8a73155e2b745658bad13cd005e4dc8299052608e43fb8133033e005c2f88515185a25f406e89ce833f2a8c06e89d2826730a406e89cc802f00f424f8dcc801b29fc0338a9302a201a403589d1135627f410f8605119a18fc18681231089000651c800d000225bc1ba8aaa8003286c00b800114720a6414982ed130a067c003803b00ea08dc09987e4833f003451c837d06161caa006ca1b002e28e4000829902a60a4c0aa800d05ea067c1768985069e2ebc11b89dd13721cdc013805500f20de41498299046e26e439a87390076022c2df85bd0a2a172c17d89ab0af229e217dc41b0822102420b89bb14e6279c6618a0a801b00340cfc19f144d007e14c82931b95003617d8d8b05da005c4c2800d00b6015c4e7400d85260bb400b8985053208dc50d815502a60bec0138185132a00340008a3906fa132c288801e85f700340008a3906fa0bb400b898514360a64149805500ea08dc09981cb003d04ce2658e32803f13c400f8523154625f40188a70803f296c557802f0b4100360cf8a1b002e001c01d813300aa007c55e898500f201d40064133800e007400f803b1436005c51c800109420a6414982fb0966132c4c28075046e1fd44dc84ed0a1e04cc24644b3800e067c50d800114720a5c25942fb9b9e001c02a803b033e286c0008a39069626c4015808b0b7a145425984c705f601cc0388a6714022b543388e2d15a112ce2918aca833f00040cf84b3039627ca259ca3909a6067a17ac37506f215ca0cfca3905ea0de40cf82f500ba286c00b8001096606dc29984f1011616f46e8896b00ba022c2df8d991472375425e837d180a2aba299c187060a01fc0a9815500e6009c175835d0f0d12ce14c829302a208e406683d709e237520cfc2f5143628e400084a109da14041bc837d03ce08142998a3906f2131c2768511042a067c11a84b309e3039431a419f94720df41bc805d033e039453584f11c2217f4602419f80ba022c0cf85bd14ca1454708453380ba30a452880e50fd112ce02e808b0b7e370c3f38dcc85eb001c51c800105ea0bec0388073003a1284263801f09da123402e803b011616f46e885150a22143410a8e1113f60ed42ad8a7485f7131c27682990526175c6e542f580ba00ec04585bd1ba2145450d800105ea0bec6ea846b097a26ec6d881b712d50bd601d800700e60bd21ebc4bd098a29ca17dc3050a7a26e470842f58fe6375425e8a72852f007400f84a109da131c246850d026710441498297082e278a03eca39029e055405b81e7040a293c24f802985ea364c6e64017943600040e0807d002e003c0038a39000212841eb800f000e012c5328a67064e00a453982fb097a32ec4e7407d801e001c025801712de28e400084a107ae0664014800f05f601f44eb860713c901f602d80d9011616f428a8dd1185a378c5654017801e001c00084b30266016c2658049008e012c0148015001e005c51c84a10e5601f429989ed13ea03942d0c08b0b7e3664602453380961cac02d80290b4216fc2de8d990a2a30b417a80491472127c2998a5a8b43022c72880e515ad14ce25083d789da02cc280407d8e56016c51c89f114a22a8c552807d01ca39441eb8cbf0b7a2abc559851509da12342998ab7098619646c589d2896700040e08a168937126c3dc81030f95126e08381050f6104ce00781530822105c0a885a10ae204c41ef407d82862a92000ca3900fa00040998345067e13c2099c00100fa28e41be89ac800328cc03e8a390936000401884f08003126c099807d14720004259805500ea0de4541863714d512ce00081330b6612ca31bc9db01b229c432d45b394720a6414989dd1b1608da259c001093601f4259830b150512ce2d989b90966015c31b863981b2022a31bc5bd0a2a2f6c4f445b3817212ce29084b28003126c099807d0002286c31b807b01b216ca31bc07b1c4e0c2c541863581b2276a185c3791471000603e813305da2614023849b147200041bc89f4800304cc03e849b147200042df8d990615000603d808b0002015c0a189c11c4e16ce4cb84b38836104420484171b16279a24dc52b143504ce03e8a390966126c09984d380620df451041339472053c0aa81330a560de405b830b03ce081431b85b318510c2e25484f0826728e4007804702663664254852b09e104ce269815302a216fc31d808b011a036451384b706160f1c6c58133138e04f44e444d382aa054402e805b00ae2b3a24dca7f00ba28e424d8a39029e05542698379016e0df454181e7040a29ec6db8a4f0c6e16ce2d9817c89a7012c53d8e3f096e18e417a44b380fa28e425984d31526147c1bc8a8289a728e4072852106f22b72259c07d0966134c4e244f186f20df455144d3947200c4290837d155d12ce03e8a390966126e018837d14f501f6003807d00e6134c24d89e914c5126e003807d00e6)))) (q (q (ReplayFast.packedGroup 6 0x143c43c41dd8b4a077213ac105117107764a589410496270412582df0c4627b40f388b5054e24c452281cf037207140e88b33188e30d464c817f00b612e401784971b9a17c46e185150cd6395c270825d04ea021c30c85530dce0772527ca091afe12ca525c44d1c2517862f0850e84ff049413f4a3b820235aa519c2651ac528b62f885150979056646c8927126e217c14181010bd617540ac4a278b3e08bc7074a1b8996123250bc101020e21c24a0c941121a0b2449049cb8a7e19d234fc9cb0bc50e66117825a84630e6c1cc8260813f08c404f427f8592155434f830c844f04040a24223844e09fc1114a1393ca104c6204a118ada159c0cb84af85fe12ba30bc6171ac928363bf877b129e065c17f854b13e5199e2a585490ccd185e30b82d6941709a46b14a09855a109c083815a8ab7156c0cb826105fe03c41e04677856a10a42ea8d5d0ced17f616385fc8cef067c33b8586940b099405184f50c3207641074a038a961232500c2f105d60eea4fec8d910be048449b46678a12199a4fdcbb116fe034c5a549f7846e08f44db8dde93eb110c167816c93030b3c4c049f388620e1420983c293e30e344ac49ef85b635641414997932e21b24f6c9010b8a22d24f4c5fd12c523e612b825511f1279e1cb89e585f236924f1c189030e08e24f0c0c91d21276e0d5823a83c716040f149d7872e10c417c83ba93a711f428049d18862371a0f2c00f0195027e04f81e491ab046c46a49cf873e10724e6c2a505b9272e2ee81469393053c21a8d72938f01e409b464b85860b720cdc19d0336192a4e2c071026109d616286990c2609d430c49c18b4a316a4a0c2c5059a25022f0c5e105b51ce60ef87389373109c4dc49bb884e0a9c4dcc10302b526de24084870a1926d615a8d6a9363167c2b780809343028c4d049ad827e2c4a4d5c11900e2357a4d2cc37172a087c62a49a3807e02520a2c2b5028a35aa4d0c5d1033d26766778ceb0a3233b20eec1dd0b51265e0438958932b02d4104498b82360462141c443187d09ce15e82da8443184c3058d5f023202e408d8221050609ca26bc44f05aa135a2c5c2a90b0909d613a858a815302a45b9450583ba14141124291852208424c3ca491af9012e02583bc930b100c209838492fb189416e45b99afe067a0f0c58103c20a7a074c5b901d118f631e889092e702d40b0496f910a02ec448463d910a18f445e496b87f210a40b7888491db10a42c342758506087413a47b988520ad4476815a818b03143dc463d81760b2c31e48ed9afe358a46ac0b90265233e10e8618919b357c04d86849013189416f47fb9ab205ba3fac2bf0582233a3f4c41d06d21a1226bc4d700e63822348c2570d2111de23a84768fcf028c0cf47e59946326428c8c9c8f73030c01340f7823203dc09b47b18ac22e6239cc25904151cde12c825718b517d621882f90bea0eea2dcc5b90c551cd616082bd11a91ace15f86b28e57178416f46b3857a2432348c0cd172a246405d88e08d0b04646af8071019519ce6ac82d68ce310d4642837902cd020622782d50101199e285848c8cb7092c18b437188660dc232cc1e109e5193e29f85ca8c830af46bb463f8b760b6a31ec44102dd18ee15b80b5041d18de05d812102d518d612c8c5a8bfb04a4220816c8beb104c1bf45d788520ac22e5c2f9078117166b684291afe0ac22d9c14f1d1d16861548e948b3b00d44764573867633322afc3251be115660088dfc8a7b0b347384533892638f2287c2ad1cd10026015800889e30d1c40444d380be18f21b2c2e706c90dee12c837a863b110c18e430d85920c320cfc2b5033d08a60398228899300f460244bd80ce3842259c4251ce5128619e8e2e876b01ac6fa406580ca0ed220dc2d91b790f960a8864e8093129c024431b80f60c6a1ebc0511bf10dee169850b035636121b8c16502ce026c6d3431d859e1632186c43f1c9d0c2e21d845285f710e4211845285eb1104091816c85c30fac22b429784aa0b82149c45317361632102c44f05aa16720cfc42902b9065e2af868482670b543334049809208140cb409386e20dec20e407d80b62f6a036c3591c5100ee03580ce803f13b400bc4d10a19003617c8362800701c409d40018002000c4b94007944228b41918a268007128451c815302aa0034003837906fa000c0c3802705da070c1854003801a001c0a88de7001a001c2508a390836000c18f837d00fa05540a780b703ce0de414c8153052608dc00b801f0ab21ac4359401f80060c7c51c84a1001a001c1bc841b06fa05540a780b703ce01f4186802906a60bec5544017833e00a4099400d8126000e51c829908220a4c20b8003000e00ec037806d00d201ac11b83dd001a005c14b8a8b14fe27f4543801f0796205214bc003000e00ec149806d053201a411b8017001a01bc208841700d60f7451c81510b8a007c5c589fb042e272200fc31d06ea0bd419583411581005e0378411082e01ac1ee81510fea1fec3eb85f50f6d0036001800714720a5c00b829300da0a64034823700de29fc53183d70019005e0038069052601b414c823700761f92001c4a11472053c208841702aa0de405b841b06fa079c00f8a3b00aa01bc036806900d60f74001830d063a131c264801707ca2682186c155029e02dc0f38a39083601f4014830c803f) (ReplayFast.packedGroup 6 0x8400d80c6833b289c12d419b856e25ca0ccc4b312bd0656080827483270a8c1364173929605cc12b89c082e705cc0dc8215039e07140e88b33186a326462384b9092e01f428a866909c20c7c4cb41739296095c4e0816b8142052e6a8825a828b0aa42c3413389aa14e2059c51309b502be30485a704c607ca052c72b0a1d028649880a5014227b412c80af12960aa412b8c4f0e6a0b743118d57127a21b416981df016608dc05c896b0bc222d2059c199037e05cc0a08b20814b24c405780a113da02944d880b3116a383c11a82d3089e04644d585910a060aa412c85890852095c61b817f0af215d416f8c510c4a17546ae850f118223b43738525026502ce49388a9149e253c3bd877f06f609640ef8e0f136214242c88667028a12346f4828904be03140c980b2828b065427384ff095d04ce157852d18b2313462b8c3709ee13e426183930a8204e417c83c7019e0f0207fc023003a2782052c9ed01421cdc4a540a1815e029444c889111520afc050888512de196c31186251aae357431e816b02360762050c0a513da02bc09980ff11322244454865b0c4a357425988b90c46182c22782bf04961c0437f82a1050e162470781190172046c28280a109ae228c61b8617033a15e42ba882d18a2313c62b85430a8216a409c866907da38f2050ce0f089e0a1c0fe81ff0d0a02840ee40ff840a153c22788a911220afc125889905420a1c451898b0c2d029649880a502660a8407f87f504ae0b7c31186251aae17546ae88c110aa10a421885e10aa620d42fe887481ff244446c842901760782052c0a51261029e5058d6a814b04cc0528257049e2442052c287015e113c08c811b1c1e02e44f682a103ce051435982df0c4a17546ae8855033e05cc05280a702fe10a46b588ed1ac6178407f84f909ee150442386e70335051608c811b0296244449b885f08520974162850f0bbe051430c821d04410776218838503ba0e0a0ecc44b096607e2099c8b512960764099869083b324c44a582a7026627b435981d9121a07d413941d9929602bc09982a70d66092c16e86250baa076431141f58c4a35742ea86230296067c6b58d63140a23b20ecc60b09ae052c42a88c1186e097446781f48267090c057813303b22264454888512de1fd415482dd1ab6188c31284370882355c6ae88bd02d612cc08d81f99172078e2b08e1283b304cc12182b503b22344485892712460b2c16e86231aae18dc42641e191b224dc16389fd10be05ac6ec850e83b30ad40a5813313da090c4a587f505ba188c31285d51aba067c6b588ed1ac6028c27a82650c3207640e28210826727b412180af03c61c0c44c889111520aa415f82dd0c46189430586131aba12cc45c88a302660784040850303eb10c422782d502a215f470780b9044a076414f82310fd1078e0f1893083c30b542be81511afa113c2b38223053e07840fc81f51421088e218857d0462156c1b3841c826710c4162844f05aa05442be859f040a140c2a78d65023604cc05c822503b20a7c11884ef1321078e21482ad029602bc22782d502a2090c2be89ed03ce383c4d581190172046c14280810a06051442a850f1182097442381e308620b1431186250c3235740ec85531cc20a7a0a2c2ad0bbe178c2ea85e70c161844312869703c6089c4768d630202353412e85430a82051413589110ef21df4017822309ee37340ce8472850b046c156814b05aa0544121857d0a9e158409b80f5053e07840fb81d903f20a1452782ad029635ac07e8a0d0d660b7431186250c32357451942858bbe17542e886130c4a089c12e8d65050a0b144884227921a0c5c49b41e3908e0c5c42f41dd85f20e4a0d5c4f5041902ce0598208815f02bc4b341598a760e7c13040af93da077405782591382056412b88a882b306ac12b82ad02b2037c0f14207859e27ba0f1c85f13fa089a0d5c257124d06a61a8809482e7097474940af83ba27b412c80af0b4a05cc0d581c9035106ae4f681dd015e09640b9820d0b4a0b4410a81ab1b0a13b400f850d09ca316c6238b79186a326463c8a2d197106ae4f68259037e06a662d8b7901be2cca0b9c2070b4a096450b84e9072627c464240f188521782057c9ed03ba09640b980af13da07740ef82591af60b440788dab046e13b40d5850c81e327b40ee81df04b208246bd81df02a20b440c28193018a24d42d2819504b213cc27e8d851282123407a80f1139505ce38187530efe0ab41618677196d02be0ee82d102a227b412c85a502e602bc381877f0cee095c40441739afa1dec12b8a9c815f0774168815113da09640ef862f016602bc3288dab046e12140d489f7004e078c07a81728ca307744f681df04b202cc31785a505a20544062893509e636144a080f50e7213b400f837d0a1a13942678c991952311c5fe8c7918d60c94328473983ba27b412c85a50e72072c50bcc9918b6149c64e49cb899e13440e48c4718f232a45998bd91c062ff24a0c2d102a2292414f44f383be06ac11a848d09fa13ca49ac57f04be0a7a490c4830912143248fc545084a04142db48c1855a285c6b54855855a28ec42a41dd92820774448890b1242243448882a705b6188c31286990baa35741868a09123e247443cc4310aa735ac6b180fd139507764a081dd118224d44a982a704960b5c31285d50852)) (q (ReplayFast.packedGroup 6 0x19542ea8d5d033e25dc05184f507091b9e32285810f390c2617682f1087210ec3cb83090f451606373858105d6116c22e8a23144235ca373c2eb18bd0e061c883808c8b1b9c3c343ad8bc619141d646ff85860b6a373c38705d60bb4274835a870310b41c046918baa35744da83ab1ac51a2e29f80fd0f7119462be84471ae518f61758c6087030bbc1758e85070213d42dcc0a30b7225da2c0c2eb18d5028624c80a08aff33c41e88c088113034c04445178a2a37446018e56824f0174017812689e30acc27d84210b0d129e2538c8718f60cac63743a7874e2fc41e68c76874f0f2c1e48bfa874b0e9c5e483a517a90e9e1d483a718cd12ae24c863c894f129c63e832f18d9129e1a0832918e10bde01e82f689430ad46bb897689230d34344429388c21692107c21500f906c606f805b17b904ce283895a816704cc0c280b3041e129c26c81b1036e0a4c5468a910b0215f428c850d15290a4e0c280b3041e129c26c85810afa1f1429385210a1a2bea099c1331451083e2c0857f05da0a4a099c1c912ea1f1405981b10b0215fc25b833302660bac2568ddf041e124425084ab0a421a42255ca9106ea2a12250c52b0a3e2a52107c333096e01746f7413380ba157c0998ab5095602cc0d88a7d0afe15f42938aad0a422ac44db8e9a82670ccc25b805d0ef902ce50c80b3039225d2059c7c5016617fc6cc820f0a2e1f1410786510f8a02cc28a8669196604ca107c7c502660ccc05985150cd218142e081c5041e12846f28a9689431f1405986050b82145433481330666083c02d86090a4e128433189bf00922bf2250c7c51bf6124c573420f895a15fc2a683b90aea13c457641338166145433485ff1b321f140e2820f02661282278c4f113f104ce09986e6841f083c250c5170d1629f454484a1152d1a2e3288cc9068e0cfc29087788a2f15fc255854d074615d455d829d892a0cfc71b420f86ea083a14dc5271591083e14d828f06ee083c1eb4133826614ac3804133950a2afc268872a8167016c3e281c501660d1c19f8333151230b43bc40b38f8a02cc14e8575157600c4099429d8f8a02cc14e868b00b607143e280b3143a19bc2e086090cd230b4660807d042a2ac44ea89af01361bfc70689ff00e2145c3408aa08a2f16042be85168dff2ac42c0857d0dfe2ae2345c7c501660a74267c0310cd610666cc84a8853b19446644133892a15fc255854d07460bdc6c68cc88167071450e805b0f8a30b4059868b053a1f12059c7c500b630b4059866f0b821824099829d80fa08546f9413386ee26f2059c05b185a1b9c25682eb0f8a072c2c08419053a103c20381850166133c0998acd15ca198c2b58afe8167149c02d8c2d0dce1f6c26880b28fb70dd457d40b38dce01f410a857d01651f160e58a348eff16042bf82ed14351df66f78d74802f16042be80168ef32b0c5538ae509a21b9a39cc32f13111cd619f8cb48e57148456f47038e060c941978aa68e072b0c19d8aa08a2f134428b47018a3e2a042688a948dff133c28b46e78b0215fc0c282eb095a1232348cafb06ea2b7a347c4b7097229a2345c52b15bd19de571837515b1196e5368a891982277a328c49509262ad2325c391195d18f60f68dcc80c3018472a46378a0e30e20cec38f01760672317c2c1087a30ea30cc2b309f610d20cec43d0842067230bc43d086902860f680a08c03185c30c8b488b8f134c57785c70c01186667c833d1a1d185e30b8b5d064e340230bc32306622d02309c069012918260158e468be700bc04545e9898a37822d4ce591a9d156e161843f1aa608c22acc42d1c9915262168462880b104c20283ba8a87111473645418816117a29cc4310775106e151825309f6106a0f9c121058e07ca27bc42b0ce909fe12e827e89e710ec15482c308aa13b631f865c89cf0aa412984fb1b0e2732272c4cb0629135e21187ce875f12cc2a283ae89ab0ab40ad4299829e1562146c2ad1d19000614c800109ea0a3410744af80ce386a0dec0670379121625c8b8e88e701c43474441855239ba21ac421134d0f661ec894507e221621ecc3f507de21721e0c2bd0b410e7e21d8bed08a50dfe59d833716ad0dee21d843d0fc50bd616082f48527136424641fd887a177c2ea8d570caa05bc06e845483b307640fe8b0701be2dba113c2270f7e0fac40a4285887630ea13ac413080a0efa132c45704bf05dc16f411181e60442105c1850415091e1618c38844f0fd41134237867e33ea105c189041508c6154864a844f0fa43e2422589460c0a111c43b0525088621a837e843b0aa452c421b81020b541ec81188423341468e8333169507f606c80d5160507ce21e8e8102d907860f081f283f3086c10b8c4283eb35a416f41f3918a232c12387da83cb0aa416c858a83c30784461824b0fa9078612282510fad06ae21e82c1033b11542f4816e81d303a416f401980321a2a0b9c01b001e045a0b5c5491405058615a85d51aba067c47680a30355008601082571295028604685f31b99008662d816b02e60b4c11f80a1127a252c154873505ba188c6ab89e911c1000e010800281eb00844e240a1814203d46a888f881eb316c0b982d5089e02842be819d1356046407a82d5047e04da07ac2b7029e03d407781f702c106760ce817283b32dcc59080d31729031e00881e48043) (q (ReplayFast.packedGroup 6 0x7bc61246318c62132232dc0c51c1d19162658e488c7f0e244094639871e1f0211ec23d13c60312319c96d02d918b6168868682bb0b04153869d0d421a8c2ea85ed0b7605744c080d505b918361c584568be70fac22943719abe26ac1b84565887213ca2b1c5650ac60eba2f4c3eb05f5170e1548d8705b916d621d841f0b6a12ca2a9c5d51aba154a179c3bf05e60eea078c2c3054603c22d6c5d51aba26d46b78584840700bc02d862d1cad07ee0fd8203053d169e018833900b618ca055c1ef0155166e04d8047000d059e6af828702cd15fe02b86388a8b01d46dd43b19b3a0ec42a6408980ae00ac04440db99062e8c06d8b3089e7107c229428b888a0a2a260c6790bb512d604685c30a65001e0038d6082d7001c0b5448d800e199a062c00701890dc60038370832f001c0cb4473800e3a6a207c0071d15101e0038da6875f001c2464027800e009a1cac05b0c1a005a1adc44b0ac2166a183c0db1ba90a6e210843b0c890a4e1ca8065884a0eba001c0030b59005e02d85f2800715141ad8003002e15fa01fc06f1345000e2a2829300061c0c1c3837505360cbc29386770e05000e2a2830706b6292434780b3081e0a5420a85750ade169c1ed84070cd619a46e185151ba200fc53b8a5f15d22b4c66084bd1972173c4f582151386283c4668002807f13cc20a840f07b602cc203866b0cd2370c28a806514aa29a465c8cc11366276401f861280cb374428a824300ca12d4536865b08e6281a25ac0b3079213042f48055149a268c65c89a8860f2924059856f037e385431f89791332260c24b84b50cc637ec4c4866907923744183463f9c2a18fc524856f016628545218a29145e125c33e8e191c79198e39c89828c7f0d1c1998ac28a8b287452482930a8a18fc33186730db2073c36246d9868e0ccc19f8ac3154e005c572851906ea2b8a362c989065e0cec4c1897f002e264c28c8375131d19ce25c84e10cd619a46e185150ce6073c4ba4673805e01f40be8215035d198e0dc8a188c7f15d42d345ad86b628d22d3c0b3092e124c52e44079992138425a8a768527292420784070afa0a4a2bfca3d0a4228d22a2c0b3142913ce12180b303ad0d6e2bc8a48861725942838916826704cc48942f7807a36646e182f70a8a0642184ce190cc507f616082a7084605742ea81fd12f90bc612b838f18750bbe48383f1107d0bb61e88c6e85d709444e64007800e0c24178876f05da1bd417782eb0e090bb62d3857f0ede0c2c17786d90c7e0bae21084e905da0bac1ad838709e5169e29f82ef0ede10842c586950d2e18842dd84870b4e10ec3b245a78b4e1152132c38f04ae0992185c76f06160bbc362842104ae097c339430b8586108415485ad06160e7c32a8d5d0a3a161a2d6c421058610ec2d6417788460c2c0bb86a88db31bac1f887aa8d830a8c16d46af888e166a354c2a70dfd07e605c81f88d4f10ec29e4691859a18da0fcc1f9134918fe178863e8ce7114c21d87a28ca3357427846458b6a161a003c0070f3918fe3c583f10db10bd633982f48c7b31b463d83cb17e515fe2198a0085df0bbc2bf844f0afa27222d6c2a90b5918be17a8d5914b115fe2d3857f0edd169e1c786c08aff15fc21e85a7061218643538d510d5d16de21182a70c5d169e2bf82570b031084154862e8aff1aa41c785810afe18646a887068b030c24376423f85aa08fa2bfc43d0e350f0e21883c28a1b16dc34b827d0c7d129e1d28bcc85b30abc16c84b2890f0aa413944818caa357425944798196383a21bcd510a0110461d38bf4881315fc6714381888a0f72178c2f108120cbc1c082eb086e318a204c2eb07020bb462e438185e20c8c19d82ed086e31c2178c2f103aa0e021dac5670b3d0e0664382eb07020c94630438185da31ba1aec44b08390bc617582f106ba0c8c1988b2286bb0bb459282f105d60bb419e8c5c85e30bb41758c6118de0c9c59342ef86121bea003c309000e10bc37d400787020c24233800705de0bc43288409090e120417682eb08c237ac1ad850d088a15b41ae841119421e8c3cb85230ab61dba1aec4870902143417682eb06ba31bc63a848708f20bb437d87970a36148c1d38c7318960ed428081ff02c9104617682eb06ba121c23c86fb0f2e0f241e88c8b17ea146c1da8c8902c639040b2440985da0bac63d8c6d08c20d6c222856d19060f243cb438187220bc6003878685df053c37a839108221024230400785da0bac1c082f1000e0bba178c2ed14520c9421b8a3485df160417782ed086e129a177c2ef05e2116c22e841c8b030e041768c79064632421c0c58105da0bac1c043098b4e0bac1768c5d061210dc631832f18c1169e18484370b4e0c8c1928c868b4f0c24176843718e20cec637443785da10dc2bc8c78886f10dc1918579192110de175857918d50e0662e832918c1060e12b82de830306040c185a6833b0b2c0ce4317849a0c5a184c3090f3a0e043c343098c8a10a4184863d05d619542ea8d5d0d2226d40cf8d6312ee03f4051853f09ea27cc3c9430988aa10dc184463d8c7a1b9c32285810f0e10a417887011ac61a542e88621136a03f44f287a706121152380c63d0a7e1e4c2188a008c7b1b9c32285810852293c3a9830908aa19542ea8d5d136a358c1d4863c8dcf191421482ef05d6100421b86e708aa) (ReplayFast.packedGroup 6 0x19e01a8c77069e132c2518dc1001e15e41c983151cf20c0a01ac09b006a31a41918c8e806b026c01a8c830652323a01ac09b063e13140338243031a0dd41bb8c9b16ee07b40c780350b8e17c45d18515185a068c6508215019a144c1c985a30409026e109809b03aa2cc204dc213098a019c01784af1906026c5bb820b01be06c424c849d042a326c2588ca0895f00bc10984c500ce181c0728ca1002e131c2df85bd1b86145425581a319360854719409b86ee31a431884c500ce145461681a309a6328410a8ba30a26026c066868100e23892109cc97095e084c65c8e1f0be112be2578c968427325c10984af865e323a109cb77098a019c2c98b31005e165428a821300fa2e8c10a809b019601c45fd8517095e02322cac02f092e16f42f8808b04aa37322c9c4971b0614545d58cc1174513ce2958c968943039424ec0171bba2b1a22cc14302822f5c2cd8bfa86b7004c007813683eb0acc12981f50b0d07ee300828c82b70a9c31186251aae175422c813f02b502ce05981fa85d70a8c317403f86a200fa155c05b0c1108e621584f280c30cac030422d89fa196210dc3511cc902be15580ae81ef26ac07b420b806a36c2104c44f043505a616082ea82af188c36040ff89da114a00ec01d0ed6093431b86b0803b1dac23081690486007414382bb041613d4250401d82d2055c1218429003a13d44bb86950ba20b6c287849c803b06240c3823902ae05e400a801d004a061410680a3021e14cc16d819f0862179c34b8d630a7e2cbc2d286750b2a03fc09b811882d306240c282430dee0adc4ca413b85a60a7a068c13b02d2061c62382150912120c00e80230a220344651821f174904ee10a84890906144465185070e2e167c3cf4029830e311c1168ca9005209c41ad40298052140c09d8bfd041200a400e80250b520b44098420984121cea116c0290a0604ec244847b0ae208b464c87e50b52148431a850086b71d5c3988209841232a4116c0290a060aec143857119321f9428f85190ce2128437b420985a2061c623801d004a1d6c138813117f904ee16982d506b61cc4384801d004a04ec39f812917f900a60148ca30052061c621801d004a079c16982d50b263284104822d04e204c45fc422d80521d5c398824d02963152104c0290aea327c0c28c31002a009416d8269021e2f4a0f3c1790b4900a60148597124100a61168185186a0a1c0c4828b03ce0824105837d06f231ac6428029066a3242116c489090608b42884219806a25ec6e641f983f226945d082191725035e15382c1087a16dc16e80d70ff511e600e802308f118de12b824f0e65179620f8454850b0b0c14245a98e66141c3c0454d871e18da2a4c2b5084216a413481e485b715343a140a7854e152416d86250baa353c07e86251aba1754053801d004a061409885e5186a0e5c2a9856f174d18062ea86550bd1179621186250c561754310828d033e1b8c051843905f611541f4838714261b522a6c53302f21bdc3a88423054e1d0415e85e503ca0b742d4853f0c4a18ac07e85d51aba188443c874f05f60fa42e587448a671bdc299854d0e95179612b86b48a9b293c21186df0bc20af43af453382f21bdc3a88a4f0f49127612b86a48917005401180b70de21adc054872485ef199c0f68b748517061c00a801d004a0614145846118b630dc62b8c250ade15e424e8c5903ae314404a831f0a6619ac33482f70a2a3124706898d17de06f462541ed8cc62dc40f68b72890b097448f428b88f6122c2a685750ad615dc145831f07460be40c38185186a32a46238c9918b6324463584c3171a12122edc4210b15159e5ae8c1d027a2f9a2a4c2c1057a1c3a279c44508bd13061f884f288cb10840f2446188c2095c12986aa88c31aec12a872686df0acc27d838908690a2e0c38015003a06142bb868683b311242a441798d7a0dbc224815103b2120c00e842d08c2130400184651b7205e41cb8cad051505e60ec85a306de112421684610982248400a801d012a0e1c36d847b0312009424581850046153408a86790cca0594051828702f21a1411e80b90486039c3a585d3163e18a404382df0ecd11961b7801d004a1192260c3a106dd119609b8449003a008c5bd811905a2032a1d0c42d089236b2145ce530ace0a2a1b7c76b03b2168c36d8483002a0074012868f06de10b433083911b721b1c08a867902ca0a8412b86d905b90dbe36286a283b3061c0c4801d004613041b784470892032449083a10bca38ec143824104b619cc00a801d012a07621d0c4c106de1124223842f1c9a119c33983770ed6005400e8095090636843a586010d8a1b521b7c42f1c9a053c00a80250916176c23281150cca0e840b2828f06de1072260c69308ce19e42ed89210856009400a810f08160ef4260857706ea1f9233cc025002a043c23d848b0a9a19f4366867907220c0a366c7710d9a1d3233cc679094d19f633e86de8dcf10b44ab46d98c4a35743c784b30e951b3637e80f10f511b1e222801d004a04c473646c585461b1438e87ad040e1d8a362c2a30c5e1c8413f870e8d471d0c385874f055218ba347c2c105861c82343c09503ad19de1618677096519f63668a4f0d8d19e608181050ddd178615685e08cef1a5c2dd86c083c7112c0f146738722119a333c663185e07ac629466383e2))))) (q (q (q (ReplayFast.packedGroup 6 0x33c008817107aa04542d98dfe806f00c462c802b166200b464b822908d2083c6224035802e31a4016899f192d00ce647802d192e005c634802b16621254019829d074632ac0158b31005a325c00b8c6900ae15cc5eb8cb10e6a2ddc0a080471bda2fea019c02d192e005c63484951b1d00c60168c970a423284034802d002e00ac019835f006a31146348b310062325c4ee8235174615fc20c85be806b005c634802d192e1254664802b1662005c634802d192e323c01a8c33030a016c334866f0a2a1704660873505562e8c22c8b76806700cc0168c97002e31a401584cf166100ce00b8c69005a325c24a8dfb09c231dc0168c97097203b2015c02b037e3112017c02d192e005c2af8c68805700bc64d802d192e005c634802b1866071c62c803319060de45bb8037095236643358cc5191d00ce01684f2805f00ac619802d192e149c072402b805a325c015866b002e31a424a8cc8805b06c4019402b9b32005c2648c68802f005c598802b192e00b40e18c44805b00ac64b80171662074c0e68c59006a30ca015c02d1866005c598805906ae320c0158c77005e19a46e880611746017c62281bb015500be0168c33092e016418f802b1bf631da016c02d005e32941dc87491aa2044a017c059063e00ac63b84b7191e00bc5fd83090b9d00be00b8b31005e06d4622402f802e2cc402c802d01de00bc652849300d60c7c01581bd18ed00be1dc85fa8057005c598806d069a016464b4017802e325c0198017192e00ac63b8c2b01363112015c02b188a005c0e08c96805700b400b8c97191e0cc401784a3009e2904521804317f600ac641837706aa0dd41b58b770606326c1db8499031e07c42f881270a2a034c25e8ba3042a05c407a402b805e131403980d91745005e0158c83002e31140dc80aa8057016418f802d06ee0dd46478b77193600ac61980670b3900ae00b802b1889005e02c82f9002e16f428a807d042a00b4027803d186607141eb8c591aa2330408b81731cbe2e8a01ec0170b7a145403e82150b7e370c01a802f02fa06bc62c401780b6016418f807f005a00f4619802f002e02340248c8f00cf05045fd80ef009e0be41bb83730cca3642024cc8300be036a01ec059063e071462c82ab16ee012464d81c50a4e3162015c1b918b200f463b805d096e016418f802d1482290c25685211942019c5bb802b01be149c0458c9b0b8211cc3378d75194a1d2429b8535012602cc2cc82330a25019e03f805909ba0ddc1b0403d80b20d246418067007902ae2958c5880cf01641a48c830a5631641158066814301ec7314059805a1a6c652849300b230cc0c28caf074607140e481b3191e31645988c45068e332429086690cda19bc65085150c8e170466082ab17462ddc667859b08b20e9c1fb405981ba31140df8b31005e06e462c80ab005a323c0848bfb00b2050430d80a103d904260c3804f01de39ec03b8137004e113408483b31c2a0f6a084c04f0532364206ec0ab005a1a6c6528493147e12e401a8c59039e2cc4017805b191e33240d2866b0cd219bc6e185150b8205f40c881a3011a098c13382c503b6050413b40ab8156311401a8c59039e2cc41a38c8e815706fc5988333015500f628f8ca0805b037462c8109005a325c06e8c59036e323c01e8b31068e2f5c24b81cb1cb631120e5c0dd037231620dbc4b903723112084c1c5186500f606e803c81db385462240e5838e316206ec02d192e01a41ba82168157385463b40698a4e326a016c1d118b200b463b8c2b188a00d4019c1cb186500b60e88c5900d22e8c5eb802d19060ddc5bb803301ba31141bb8b77012e03541ba8c9b015617242fc81b7031e30ca06ec37716ee13141ba8c9b03de171a016c1d118b200b40e18c45006a0734619402d97ae074462c80691746037401681d1166231645eb80e5191d00b618f8359166200b43f9810880e70cb4183406997ae07ac038806900ea01cc5fd8b3118ee311401680ec83d7323c6e28c77036230cc0e68b31036e31145eb8143005a0cc471a41b1813604260e08c4481cb03941a181430f7d03b60218c8e81c303b408440d980be325c04dc03503a2316202fc05f16ee0df4033c5251935017e05c8035147e017c598834501c2147c1ca405f806a00f60e78c58806b00d463b8067166200f4634806d192e085c0338b31006a31dc01e8c6900da017a01ec03d0136320a01ec03d1746019c598803518ee148c6508ccf06a613ca04dc03d1746019c598803518ee2ebc02fc21b192e1484650403d80ce2cc401e803518ee01bc02f8c830a560f1464b405f80ce2cc404d8b7700be00d463b821b194230b42ff8dc309560de464d409b893e07ac06a80970431019e0338c690136081464b806718d2127c017805b006a31dc1058b7701b22e8c5d78c8301ca169a06cc0d9036108160338c69006a31dc29382050a42326c10a89dd1941019e02d803518ee019c64b8213185a33046508ba3199e0d2410bc52b1905084e01785ff1b8632e425581ed96ee0df464d4067805e016c01a8c770696019c0f68ba3042e15fc2df85bd1b86145425581a3193611ac1be8ba916ed07b601a8c77175e333c64184a11941019e647834300ce320a0d8c49f036212ac0f68c9a840b016c19f807d0a2a16520f6c3790b4e320a0d8c5f90b8215fc04dc33d191d) (ReplayFast.packedGroup 6 0x1612047c1fd01ae035407181aa80ff168c62d407780ee04da030c2b500fa0a1428e8246803b0184091400580fe1e84002876d090e1d72002c6dd000a03d431586210bd21e54237847101ea001431586210bd201fc236801d074618942ea84230a1e35746b185470cf6023c2ab85610011007631285d5000a0ad400e877313721b4a00ec791003a1b7204ec11b03c501fe3b680f5000a0ba41738e890c4a1aa200ec0f5000a0fc40674005803a1e6c00286f8804f02b4058802680bb10cc0978043007a0342002c117000a017403f86d30dc21b4415e8d510d961b3c12982d880ff10841f887730ec20af42738d510e59017621082e905ce01fc05386e90da6113c16a809d00ba1b9415b84390d96139c27d82810881029e21083f507d6029c22782d500ba0adc04e87770e5e02ae27d81f4813b113c04e8561072e02a607583da814f1e3404e87ae80ff108417482e700fe1c8c3c18755029a10f4160864302ad01fe053842105d20b9c055814d087a190c03f86230bd602a437285fd0da102ae36483eb0e3d02a61f5821d0eed029e0f1811b08421db438c82c1087a02aa005c2a9084214342ed4005822e029c3ca83eb0da61e541f583e707d2354417180a9143e001417c86d6800b0b8c50f82e5144a0b0c00580050d861e24396825106960d342ad8465146212d44b840a9858610ec21080a882570aa4161843b024f108417840a7822e1b741fa83f10f2210ec21082e905ce029c0a686430ca6049c22a40a78876108417482e7014e09e414082c90c861a342c2853f0256275c38a412b813a1d62053c397086610ec21082e905ce029c31186250d32190c6ae858d04f616142a7853f077e043438c8397089a292c0af85b30085029e095809d0e8e1b043b4409d889a0e5c219814f014e19d40b283bd02c6152c143828f05fa0ec408c809d0085029e2268397021604340af85b30086009c18880a682bf11341cb8433029e05d46af816700860a54725412b8e1a1b043894127871e1afa091c0431495045e37c876d003a045c3cd8d510d5a1ae427d83c0822f03d4154838f08ae19742dd825705ba0af43ae4059825e134402c8369002d042601e8e448207169401040f58f36007600e876c81db09c409540eb9c1e333c10440e5888a384a070c3cd06390376001841c803b1afc00e80e104ae03942c487850dba021c06e80e9017218b439e85130a0e2cb40e78c5481bb095c06e8719006a1d72072c6930f4103861c6878481bf01e46dc40dd88861c6206dc04500de025206cc2a71cb2143a00ec3a10039034617e8e86819f0b8c174842702060eb44dd40cb8baa1f9a00ec01d0e3101ce17c80730a7e17d420284f50b72310205bc53f0b0e13d42fa401d8722007423340ab829a0ba417383ff0bde05b200ec5a301561b742d180b70df21db415480c5024600743ca40c5858218ca00ec391003902de0a682e905ce10a415a86430c3a177c311868d0bd626d44dc858501fa14fc05b812314b21dcc27b8776816f27d40b682c10f0502ce2168dac8157110c3d040a985d20b9c1ff861f088216ec35082310a3a163a053c44d1cd9026e1388202811b01240bd408b86d637dc266407f85ce0ba430e407d856a10d2039c4310f72358c07e869513422faa032c3f10966019434a83fd0c421302036c2a90c82162a034c5a30d5d019e1c78e8280c7018c0338829020e2192033c101020a22ba031c8951092040c495402b8a6203aa00ac0150055005e00a801680c300542b1405f802a196a02ec01506e1001e00a800680b700543bf4059802a05aa02bc0150919012600a80c4808f00540cb4043802a103a01ec015080d00e600a83ae804f0054013403780c638b2014c3a900720382012c2a30509008e2b08080802b00540148d51051500762178660802b1bdc3b58015054e00a40c2801d05ba18940b08029051500560128029002a0af424582570d6d0056014801500461c9c379803708c202dc05440378052122423d8015030a008c3558461016e14043338b72804b00dc3ab8029057600540c48025058a0b1c16487330e221e0411e8029030e007462d8c370b2209bc004403780521bdc0c2801d02c2202201acc3f1ab23532019c6510c4900c627d852c805f0b34210854c805b0e3c30c40298052079c0168259005e1dac37b817908f20b6c29980a70f3100be6a8802c805300b435e802f02f200841c7802904b21ccc0ce87110062328c2cf85a88063122424185108053061461a8a49148e061c623824303161bdc06880291afa07dc0ff8b7905b632740c785490be20af428a82df034218a425c84bf0a5d00be016814f056e03440148986805b00bc23d84890a0200b464e402f805e053c12d847b0912140435e824302f216942be82d31afa0a8401887270ef613ec210838f0a5a140c3d8877508721862018c72900620af43ad403189f615f40a782d31afa090c1508185185e28dc16e85c30c4a10846ae87510b0602bc13481e917a2057c5ba402f8d7a1bdc2e28728805b13ec394402b82d6005e21984070ce90026004801718d200b464b833b191d00260158b31001231dc02e802e801300c462c802d192e06dc00b8c69005a325c24a8dd7191e00b464b802b166200c462c8033174601d401a803716ee00240a0814317f62f5c0dc80ef188a01f410a80cb019a)) (q (ReplayFast.packedGroup 6 0x13c443d4205871e1f7a101c38f1031067e29d8260819700b4443403380662492051c80d11ee0e3c14b407d88420e3c03e845509ea1954065898480ef067c4bb80a300ed08062e2883c83ff203401688f683fb0c3442741f787d60f9c43941f587d60fa40398866803b0c0417f801c83df029c44641ed887622da0f5c4e711f907a62838ca2837b10ec481419188460a9c178403383d21f040f481bd108200cc0d282bf071e30f2019c83b006606420f4c1e90fe2108415f831709ce18ac310818b034a1faa0f4c1e9036e06920f4c1e901d6239a0f4c257071e03ac15f8c3d034a23aa0dac439057a0aa421081b483cf0fd430641df85820bd200ac44b0f621584285806d0029036621480d8828f051c054c1df015207120efc33506820d0c59e41db979a2ef40a08b0a83a72d34108832f1685051e1bf8b4a8213003c08740c387920f440a3404b872e10ac22483e50c5a030c024803d009604220e8c8510aaa21aa0e6c2b50b59072e12982570f69071e2918c94838b33f468e833d169907060e088448387134470a823a8383141c43741bd837a210c12b87b6837b093412787bc8377141c422413b829e0adc09d41b98a1e040434f418b887217ca086c18b0491023607e810d0216051c08d808c836706cc16f827304a223d20dbc3eb04c906d61f580fe83670a9415188f082b70a9c211843d0582056c07f41b1887a00b20d7c43b1299056e153815b14b106b643783f512b5056e211815a8317095c0c541ab871e18fa07bc2ad01ed06a61f38564834b018c01a40db869a036a0d1c2b50aa5061e2108186834310f446b41978842139a0c8c2bf048a27320c5c25511ed04be0978e62831315bc1f04187855203fa0c2c56f07bd026e261809a82fb15f41ae417b880238720bcc521190105ce1cb817902e602520bcc04500820ef20b9c06b00de39b20b8c377041905b661183da82b3105c0ac416b894e32341d58c6082cf211405d883282cb2f845a5813d1825056620a8159053d03de12e810104d902a61a3833b1671023e0b28c9880db0e5c1ed80791c25018e6a8806d0f9e018c0938d5100da20043e78a4f103101b6047806d00c6354409388a6811f3544036808f128e293c453408f924a01b61c780631aa202a403680f70846023c52788dd024f275c34589e681ef21fc21e82a30582049a036c0a900c603dc211816704ae029442889d70a7e01b20b3c423149e095c052886881ef02a40318d5108420a8c07b88b708760b0c17840f7889a05442b0808102ce22c41cb89d708620f6c07b8057061e14420b3c065105502a60318d51112e060c21186250c5617546ae86211a9e115c2c5853f0752275c496406380c620346a8806310021f3c26b8807057a17843e04063871e018c22880a9072e000c1c98c8514561694225856103c60f6c611807918fa398c64085190a4231fc62682010862024c6d78bea80ff095c03f40639aa205ac0314165864a31e2031cd5108a20e4c08981651796018c0b3825704bd05ae1c588ad1252293c4aa416788ae0fd41f7886882cb0f640b240a9871e11441c9844d02ce02a46424167871e11441c9816707b231ea0b3c38f08a20e4c6a881670b4a32120b3c5611c1e020405c8ccf071e044c6368bcb00c631ec19880e984ae03a20b0c161104105960898bcd18f60e2c03140a9872e16942b080a882c31f4c527880482a7054c4e7415f89361f443e18101100504ee2be81df0275057605d8914828b2e0c5a980d31769048e5a68b510a322d3a01cc4ff09fa00e208bc2c30d8104562598872811b0b440464105873a0f7a032c10500c903de277822c81cf0c4c0d684da81c70a8c13940d780de06a2024c44d05a2357c08c812d0091034600d800f022902de43b83f112d101fe06b81fc80ef13d44c2403590d601dc4a4881b00fe23fc12884fb006901fe071807700fe252440d80d111fe039c05b86250baa175c45940b784a208c405b40e788920f9431680b90186094416f86290ba618946ae80e70146042427d895d084a0512073c0e7070e3812068c81b11fe094406840779036038c4a4807f02c2354415480770a0603dc0af84290246121c469893f02ba39f207bc9491036095c4a480e300fe05840b282a905ba18942ea82d11aa222cc4dd816505520b743128d5d1ac614fc2ea89b501fa1124216895d022e000c13a80f680ef2524071807f02c2059440d82a900ee35c4091c1230c45057e45f815f110501de4a4881b04ae038c03f894902c201dc0b2c2c3057a24fa03bc0e300fe25246a881df05520b743128d5d0baa0b4422488b3033e26ec4da8d6312ee03f429f80a312ba13d44f983011c560e6c024817b00ee0902091cd570246237a056c1df04b218ea01ac0ad0b860fe446f80351275058640d85a30e6d057e10388a0815b0b0405640d18b46289c62d407f922e03444a4825b1036038c125807f0a260c2c62a407f9036092c12d807e81a325246a888b308520342002c0050c91055e00285ae827300142d54137800a04e2091c965050624ea08bc39100e503d60a08bfc81c7038c4b140af85520afc16b862509ce13ec0ed841b07f602ba071c94901c603ae21080aa81c7038c6a888fe81c721ac210881b1166252412b80a5125d034648b892f057e1782067c38700e502de2e288be815b0af446940a7816e) (q (ReplayFast.packedGroup 6 0x9404680630016011c07582ee80bb09cc02e408d806600940058099008f0194023405d801606cc405404780160994410403d8016082a019c047004a10ec01983eb034a07fa019c04708760014157829b09ea02b40ff40258f82017421d8d51005a20ea002c0a3013a00cc002808d0876029415182c3022e189431585d51aba188414684c1111e10840c3845507ea0e1c0f74005811a029c005809d000a054422881a5006a043412d87f7089a0e3c01283970b4a2a7467489d1072627941b489d7007a15ac0364025813a0e3c0198915083e009448740a78146027421c83eb011a243c1618186814b027448740a3813a2112046c09d0119019e0338240813b002c289803108a216940f44031801600c40d2894d01d6240a018c09d0061027e0058960813b01741f58265008d024e005893280bb002c437404780162532017c00b0846107c45d4005808e001404981a500ba10ec017802d1185024e023800500ba024c484883104fe2322049c38f0d4e1a84310845707d620ca02ec0050016238a023c0050fb2002c1bd80050fae1f8c29e869d1aba011c0d284f10fa9011e005837b000a1f5c3f1853d0d42188434e8d5d03521f8421082af0d220e1c1c480a70fb9001602e8047000a06940d888e8800b011c1c7809300ba242421e8421055e185c22a84f90ca60384002409380ba0236005891a80bb06740234059801622da023c7f700620b2c21e853d0d4217b40b781670506201a018c81f0017002c0188047001600c40d2805907d606d413287fc80b3002c425404781d623aa00ac7b10a12053c2be89d106d20052018c925001700c4005804700b20b547128e0f0236017421181fb02020a342f080a5037200d40d285e304fa0fc401182b9013e18440c9824d02b214fc049405d801600c402c8e0f1c4a0b540a880470afa017401a81a5004604b415c809f02b20a7c65e808d012710c4179408d88420194055888a80bb002c018804707d606d40a64059808e00c402c842302b607ec05281a504ae031202cc03100ba011c0058059006a1ec40468431072e078c02b82f2811b01640d280650126220202ec04700620174211815b03f602940d281e080bb00c4023800b00b2069408682df0c4a3574104843d013a024a02cc2eb07d6092a023c031008e383c05c842100ba07ec0d280a2808f00c402e81fb034a0682018c059008e18e470780b90842216c3e08297006210e40d2883a80ff0af40cf405f819e06aa02ec00b114d0166005882a808f216c02381a5039602c4419404790b6002c21c804700621eca023c439054604a4412807f0f7500c6210838f04ae097c22a400b9aa201742278047029e15f402f803100ca01640db800a80b303ac47e403180ba113c0a7857d006210cc04680350ac20e5c4e881e3004613bc02c83da811b10e46a8804700be1084151802d05e20af441b403180ba354402381cb00be023401a80230a0620ec210838f0061023621c823d005a20f202fcd5100ba113c023814f0afa030c02f800b806a0e5c4e883690015017e0238d5100ba1f040618421089e0a8c22883eb0316195432b865d1aba17742dd85850b0e0b7c29f84f5021a023402f85cb03220f5c1c982331851030e21080ab010102d6210843905460fac0c5819b016a061c32a865d01fa09f43078d5d0b7609ac2c382df031a13d4121820c80bb017402382a31aa2108406180c51066081412b82df0c4a18ac6ae86210b0a079c170853f11b6275c01a40c581561f52061c047087a02740e580b18c72160204ec2a305d6031404e803480bb017403180470842024c41980650156231a049c421054610f416082f10842139c040c7b500ca1fb202ec035008e08f46a8805d01d6231a02ec2eb0582065a023c14f0afa093c22780470ac2008c04089d103c60da4721805d025d02064a3806510b5011e12880350872093c023822d010207fa02fc22d048e02c4049810b00bd024e1e185cb08260e4c1104081889e053c2be813b01f202b40498538808f00d421c81ff049e00d421c825108a2066c05a80fd101a0e3c21082af08aa10d432a865709ea35742ee81dd0b0a0d9c29f824705fe0dac02380810a22134442d83eb1a4a030c6824251806a08f44a3424f9aa20682126c25704a61fb2125c2650f91007641c8d97104d002e0a8844b0afa274400e84051b4a03f429f800a84930ac45048906848f10140ee424587d620aa0cfc2ad09d903e607c819e81170dcc04540618846018205bc24d015d01de1c384550caa17546ae807680fb115403e80b680ef01dc0e6406780ce22c2065c0cb0f95085e0838216834306840ff4241871e179447e423d890206a211ac4b3113d03866ab869901c227d2119cbe104d2348a116c22d00ae0202116c057076908ae1c788008453305c69283cb1a1107ae21082c303d5088e016888a843b22ac186889c8437226c1868892842f0f9c1494031856600c20c8c5cb0355060621d82c30321053613287cc825304a406240b7839a195204cc1f7016d00160a684530ca6355c32a82cf073e088c4c089f5030213ac25d8551079e00142d8809906c908561968d0c83fb07f4430421398260f44682417d933a05f428e85211a5d05f669b85271a6100761cb8151086205f41b3801c841f382c0d3420b871e207a0b3c1670f81065e0cb883c8413) (ReplayFast.packedGroup 6 0x139402c401580360422002c1170896158400e800b007a384c1cb8257004210c400a82f30a7e001401e8397086215842258e13002a0bcc02b87b0800b001409740158042002c00e803d04ae112c00a80248043007401e844b0ac20e5c1ed802100da008c731857513ad00f601e823f0046383c7128071008600f400580231c1e367c05c801d04ae08fc2b083c70b12044c03e800905be2f145e3862302fe130c2bc8575045e182c5e78bd50186029c24985310a0a04da021c12d1b3e0a646a8802700860e646b38041009a15e40eb403d8016007403b8d510079009600e80cd004a052c5ca407780ee007412b809f058204cc16e409f8146027c05541338c4a357402e412f80c610a40f2412b9c260e5c0b641178b46156208ac3f3009104162ae8104821710241e583c9181504060808c1907a234ca02fc05f0821041e6038409079a339a065c42d041a192c1c140a9981e34341e68d10810f021c024407b89b201ec2228da0809702a4065804a81eb059407a813f02862c5a07acbe1177e0504586405980b20d8c02440cb8a5605e2056c0ad18a631fc2958c92815b02b42928527189902b6628852918f902a662881c718f902961b589d0811f01240478c6a81270d84085804880cf024c05280ad00cd012602489428097313428f8c548093012c4ad86930091012e02588ad125203c4431404b902624e412b82310c461a64154830d006a012c46d820710c5012e02480a90096255433b89288153354412b858904b603d204cc4030a8102360a08bc080fb032c0468099020e02a2038ce2500e2383a03bc07d01260a9c03b407d85460ab403e4025804a00b2065c0cb006502b613f80ac821b070c18c410b821604540868117168904a65b3851916d1038e58c813f161d02ee4d18b908163293c04684850161029e05d80e3014d049e27482f906bd045e08a832b16ad0456085810d06820ca45a3410d868a0d0c10a410b83a608441a383311a0d040e6458b2d02822fe2080c3c90796308207fc287052103f60ed80fd027a050c5fa40fd964e04fc58a4069862a39ac268806881f310b433040f58a2604cc62a40eb88ea274a071c0b5090a2422070c0210039027e527809e819f321c1e58c70800b00143fa40cb800a0652062c0050205030e00286b28177001442340b5800a2432058c005114502b600289368157001447240a9800a21c2053c00512390296002895081470014442409f800a234204ec00511dd0266002884c81270014493408d800a20b2040c00511e501fe002890480fb00144544077800a2262039c00510d9019e002895280cb2ccc07a8c9080c7001445a406180ea030202fc3a705da0022010c005004100f6016803d00bb00140cc893080b3051c0548059038a0ce467f4059868a08da024c00512b1011e1618d551ce900f600286970b7605a44804033800a24c2018c00512bd00be002893c805b00144704025800a02ec48c401d800a2072005c94b000b002c0188005045600740c08924803b002c018843b000a01843ff400b884200c421d8005004a002c3e580cb071e069422a86530d32086a002c00500660074016802f006a0694211843b007a10c40d1865500be115201eca4f08760094100828d0baa1954033402f949e10ec1f583e910d2218c2188423005d00b600e80050066293c21d802d034a00d45278423007a0a342ea85e70caa1a5c22a897700be13ec040403d8f861ed4093836f0f7d00b621183c707d6089c3e1807308620be403b401d806610ec00282af003a00f40d28035004a011c1f8804900b20fd4016888880b310844eb853f071e36542c24049804a088a023c025005a208a01ec025048900ce002800b0066293c01e8047006a027c09381ac808f108c005843907d60fa40fb81f510ce10c41c382f900f900f60028033004a002c0b087c707d60fd401a8127102d00be17c807700e5007601287ce800b011c002843b0846114c32a85d5051a19742dd86530d320094005803d02ee00740fe81a4800b011c017843b004a001400582af0842114c32986550cba1a646ae85bb0b0a14fc37f889d043a209c0f9803510fa0e5c02483010a71011e01782af00b2108c03181a5006a011c1cb8431039a189402e4063801607ec17d885700fe218202cc025055e002c455842100c500f63de80e30f7500ce0128058805f1084017843b08a6194c32a86990baa00cc046828d14120c344294033804a1084017843b08a619546ae86530d3208d418681a50b6a088c3e8402f80ca002c01e802f0bce1a5c019800b02290196012800b11760194417408d834a009421184530caa175414684d51412057c6cb883c80c7009400588a5057a07b407f403d801607ec01e4047804a002c455881111f6365c00581ae805f0694012802f00160a3412487c6807b085c4394025807a011c09580250125011e0128924807b0094400403380ca2582012c0470066009408b862b0c4218946ae843b058610842d0858b08aa13d429f83870bea06aa012c025006600f4031800b011a0b7c3158621084203ac0de8454804b00cc01a8099004a09fc1f58265100d026601283eb0066002c1328421016a02ac3f7408d84ae094c3f7404780660094023843b022e18ac31084c1011a018c0f5408d804a011c21d8033022e18ac31084c1006a080c17040478066)))) (q (q (ReplayFast.packedGroup 6 0xd42b883e080532ff401880df01e22d2403e8141009e01445ef8cc701e600d40588b49028200a2079cbfd07c200a62b480291a3103c6018800f1b81037e018800f1b82343a018c031044a037c07c80ed817a00d206fc22509ca02bc2b8812a806300c403e40dd87a20f2460e408b829e0ddc6b381790115034e01a8135017900f60848034805b090c016886e8033006401e40c7879a047205ecc9118f20f2c5fe40b1831a343a052cc4b01563142011c12d0045021e04387d0812311fc06f8104811b06040a1808c810f203c41080f11005016e0b5814513f603741e680d3162d01360ba811905a2031a024c15d11b900ae644802b165602e46394033809e03cc3328110805700ac0198149165500ce2bc8031816e1392015c031009200cc632804d1c2a336401d8a391a5e045c694836b0106326c0158e23006a0f3460f402b898628e41e380af083a0f5460f8271006e180c2ec864d151e00ac5f4869b1a8101366328031009228e42728dbf001e089407b836b016101265788aad0946016a019c031167e2d7c251898f147213946df800f060603dc1b58032806328e40188b3f131e2d640218b4f009a2d9434d8b1100760dac0418e1519362cd402483c7015e10741ea80ed163501365ac8043169e263c51c804d1936020e01d836b031501365ac8043169e263c51c803b06d6385459a8049078e02bc20e83d5023a2c6a024c0351c460f3458d403198ca015c0188087010601240268d1f014a385466a80af078e015c0268d1f15c628e401d836b083a0f4c1ea8c9b1836024409e853117ca1a6c69c40a58636335425c8e230a8a397460d8377176e34dc5c2821f012e02f2018c04d00ae347c018831b19aa388c73585451836326c1bb8bb7006e05945c2403180ae013468f8ae3147202bc0528e1519aa0ddc5c280af078e2b8c51c803b06d610741e983d51936306c13880370c0618142ec85c1151e02245f28bb7009e00c465340e381c634ac02b8b5281c7010c08b8b608153010c08b80e2813f02a408f8b49013e2d5208fc1170172342a054cd2716ba02a4687411d8a62024205ec0bd023a047c10740bd82fe055c09c86050b9a069c09080bc826f051c09b813a828f04dc6a1413b9a96148467a4137826e14642938cf6826f351428e8cf2826705a40c88d35026e3402011cb29190e02e4638401381ae268c009802280ef01dc0998057026e3182099cc870276318a096c12d00ae0404637412f992a322c02b8b2c814f02bc0538172824f2e5c5ce8133173d02de01d80b6824b348428f851b1a5d046e01d81551af103765d980571611001e06e80068217051c00340f98a86001a04cc099000d03de0ac800681df0764003407b80f6001a011c023000d032e0658006804b009400340e981f2001a072c0e5000d02ce059800681c31b9c00340d98ce6001a062c62d000d030e3258006816f393400340b59cee001a058c67f000d02be2228006814f10ac003409d888e001a040c449000d01fe1c8800680e7119c003406788c6001a031c45f000d017622d8006807710b40034033800e111411c856d025500c623a8302805f159c01789ad163900be0a18141178500b62ad885a803b01bc06040198a5605b2003c0070039002e037806b0311001e039800b000e03840858035030618946ae80190b4a00b402e822d0b96060c31385dd010e04bc05888d501d10066070810b006a060c31385dd003202c401986250c1e095c003802f006200ec05385750b9500c603180310c9e03da01dc0e1033615d42e580af00fd00be0618257016a036405b819b010100660858035024a00ba003c007005a0312003c0071c4a0312003c10b006a046c01d835b1bda03bc4e3800700ce060c31385dd024e02c2003c10b06b600640038e0e80ff0274242807e805b00740ad807300160aa4002802c832709644ed419180ae04ec681416982d22d720c6cc11079a346a06cc06301b200ca023c43f008d042e00280c4820f15bc08581068123130c048418b87a639aa06ec45d01b9061e026818197c604f460c41659bba022203ecb3318d601f463c4149826e04ec697412d964e02ac59240a39a6a0134693407796520594593406980ee028c631806918e1028e09680a318b902c60848087029100c601980b1006101de6368c5f00ee31f20b3c12f0f81033628980cd02ce06ec5d0417986d60eda09fc86f0d2601ca067c13f019e01dc0998ce282ef04d402f416f83961ef412a883882db08a410983cd079230320b5cb7f160a015c5c0416996c604cc5a0416582662c8a0b0cb5d16c602ac5a4415f9b020c0a0adc2570015056622289d0813302641c04091806e09c4048402d806a077c016414d874a05aa038c14d18e2321c0388c62829b0534055813318b90536637807718c1052e64383cd17ed051e22283dd0312100c231413f99c233940388cea819f337c0558cdc810b033c5fb4049810a012209dc33d009104de19f804882670cec024412f871a0122096c3370091020e0418048822f0d0c024410987da0122080c333009102e6198804881570cbc02440a9865a0122051c32b0091027e194804880fb0c9c0244077864a0122038c323009101a6190804880af0d1c024404d868a0122021c3410091010626f8048807b04040544025800a01a2011c42f0d06010433240218d12) (q (ReplayFast.packedGroup 5 0x400780351c4639742a28e6b002e0df40b38010802f059c690812301c60f3402b8c148023016c3e0400f806e004c02c8017094a000471183151cba36ec23e801b001e00d40088437021d0046084803701ea00440c3851f16b5005e00080350212004c01b8e231cba049408140138d12000600080e8802302a40468b56800f021c3e14001800a00dc05b856f0aea000c00b8041006600041b6840d00f201dc0e780bb01ad000601b8005016e15bc0018575002e004c0208033022638540578091007e007c01c837901ce01dc0e780d70002004400383d5009a032409381f9029a043402487f8807f00dc00280b70ade000c2ba8017008200cc01d8385007e01da019c03b015e036c1ba837706d6030c06580ff02a60964289804300f200ca027c1c1025d010e28980db015e36e423a830300221a140988033825e00cc0e04041816e15bc2ba8003002e00ec057804100f20f546dc84750086013c1b58303083a0544703404f806e01da021c037016e15bc2ba8003002e004c0218113039e036c0e4803f05ee053447e4041806e02dc2b785750006005c0098043022602bc020818480870dd4075831900ed010601580db007e2612015c0fd008200aa009c003015e00dc045801300de01da009c0b7000615bc2ba8017006e004c00180af011601da020c4fb1075005e01d80af072e0394036811b002e0bca019c0af07be039401980fc806f15e401b8579016d00de2b8803509ca03bc0bb402f80520d440394029806e00bc014803b00ce023c0578688806f07540144031891e00a40e780311712350c5dd8cd119e6025c0f880d5043100c6055804116fa334c6638d15031e14642f88d170a2a02fc23b402f8052036c01d8067015e03b2014c029013e00bc01880371a5a045c5b1403780ae010c5aa4031813e00bc0518b5c805f1394057803b00c500a60018bfd005204cc017803115d62d7469a81011a1e013c69f836b06ea0ddc70a802b170e335c01b85ff0c0a370c2e0818f0112332c5dc80c301ee1512027cb5d0202343c5758050806300a4018804f02c2015c05c8d12809f013c09980518006020a027c99b00ae2be2018c02902662ff402783cd006a02bc1f08e1301860dd41bb802b0062197c0078e151cc601440948b6280a3015c6688b8919b612640f8809a8063013c1e68030809f2db402b8d4880633854018805719b604746a3403196d6031c59b402f805204cc0018bfd005e1a6c018814102c2266c041857a806304cc0018aeb16ba34f469a81011a1e0dd401585191a76028472e8cd701060f1c08e8d3e805300a401880b7006a03742b88d3e806300a41828bfd0796) (ReplayFast.packedGroup 4 0x2bc01a809d0a9e15b401680ad00a6012a007c00500fe027443780af006a216c154800b000e003c0e88046801f01ec03f809d048608ec00f84e90159002e05780810269001e02f863d0a9e15b42ad852b0109001604e886f01020332001c56f00122fcc1e68c7a8003000c03980370002000c0498005006a01a4022809500d6073c2b78019020d001601b80010006024c0348045012a01ac00580988007000401b80130006073c00280070006004c0028109006a029c0df81c9000200dc022837506ee184c04a830300aa01ac0058030800b00dc0008013000607240e7800500e201141ba800f012a04dc0b7806b0016041c01a4005800a01c4007816f014900160028109006a029c003804502bd001e0848035014e045400280cf128e029c12682571aa2001a002c589000a00f409f4013800200dc01180370002004c00d8015008a0254035810b006a017c2b780d280370314309804500e10056000803700e1004e01d80370002000c0e7801300e20dd40be4013816a144a007c37502e1000e00080370045000601b80010026006c000800f006e036c0128e231cba36ec001802900ba022c00a80fd009d006e00d80db0002003c2a2800306ea388c18a8e5d1b7600a40c9805d01160054015401b800200dc009c68900ed003e01b801300b2))) (q (ReplayFast.packedGroup 3 0x1c00280af006a0204007801101a237d46d080c11b4636ec23a847d09c615ec21b805d02f60f8c00481030006147c0a54011800e0014200840b0c2a058c144800b01fa03ec0378026801f001c00280af0102044c09a80af01fa1a242fb801d06a2073c0254007801602bc01a8007001602bc01a80730ade017a003c05d01790016002807f00010016039809d10de02bc01a805d10b6002c00380050c8a003c2724005815e00d404e886f00ba020442d80050016001c00880751c9201846f3847508fa012c07082590a0100460578035013a21bc02e885b0016001c009800f004239740b3868900220df400b401380ba) (q (ReplayFast.packedGroup 1 0x14006805d00c900360068000801702bc200840b0922002c1dd8575005d00260018007015e100420584e5069615dc1dd4003800600042ba80d88007) (ReplayFast.packedGroup 0 0x202cc0578081026a001c00180090016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19547 : (runProg 6 (evenMask 217) (s19547,get4 s19547 0) p19547).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [12] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 51] [12] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h39 h56 h62 h64 h72 h80 h84 h92 h102 h103 h108 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u28 := (R u92 Z1413 92)
  have u91 := (R u124 (R u92 (R u84 Z1448 84) 92) 124)
  have u90 := (R u124 (R u92 (R u84 Z1454 84) 92) 124)
  have u96 := (R u124 (R u92 (R u84 Z1457 84) 92) 124)
  have u76 := (R u124 (R u92 (R u84 Z1459 84) 92) 124)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s19547 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R (R Z4830 u39 39) u72 72) u90 90) u103 103),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1137,Z6258,Z1137,Z1137⟩,⟨(R u109 Z2313 109),Z7308,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3501⟩,⟨⟨Z148,Z5066,Z148,Z148⟩,⟨(R u29 Z1475 29),Z6460,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u113 Z2513 113),(R (R Z7464 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3854⟩,⟨⟨Z471,(R (R Z5483 u39 39) u103 103),Z471,Z471⟩,⟨(R u102 Z1756 102),Z6694,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z7753 u64 64) u108 108),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩,Z4171⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5994,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u102 Z1972 102),Z7010,(R u102 Z1972 102),(R u102 Z1972 102)⟩,(R u109 (R u93 Z3151 93) 109),(R Z4550 u96 96)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4888 u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1169,(R (R Z6310 u16 16) u80 80),Z1169,Z1169⟩,⟨(R u62 (R u45 Z2332 45) 62),Z7386,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3613⟩,⟨⟨(R u65 Z233 65),(R Z5132 u91 91),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1500,Z6536,Z1500,Z1500⟩,⟨(R u113 Z2549 113),(R (R Z7484 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3885⟩,⟨⟨Z518,Z5580,Z518,Z518⟩,⟨Z1819,(R (R Z6781 u16 16) u80 80),Z1819,Z1819⟩,⟨(R u56 Z2847 56),(R Z7799 u108 108),(R u56 Z2847 56),(R u56 Z2847 56)⟩,Z4250⟩,⟨⟨(R Z958 u20 20),Z6038,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z2133,(R (R Z7078 u16 16) u80 80),Z2133,Z2133⟩,Z3263,(R (R Z4647 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4966 u76 76) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1200,(R (R Z6342 u16 16) u80 80),Z1200,Z1200⟩,⟨(R u45 Z2395 45),(R (R Z7418 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3651⟩,⟨⟨(R Z325 u39 39),Z5186,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u29 Z1556 29),(R Z6574 u108 108),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2589 49),(R Z7532 u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩,(R (R (R Z4020 u39 39) u72 72) u103 103)⟩,⟨⟨Z574,(R Z5701 u91 91),Z574,Z574⟩,⟨Z1835,(R Z6847 u64 64),Z1835,Z1835⟩,⟨(R u62 Z2953 62),Z7834,(R u62 Z2953 62),(R u62 Z2953 62)⟩,(R (R Z4422 u90 90) u91 91)⟩,⟨⟨(R u92 (R u84 Z1024 84) 92),Z6094,(R u92 (R u84 Z1024 84) 92),(R u92 (R u84 Z1024 84) 92)⟩,⟨(R Z2186 u108 108),Z7182,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3357,(R (R (R (R Z4743 u39 39) u72 72) u76 76) u103 103)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5011 u76 76) u96 96),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1304 u90 90) u91 91),(R Z6398 u64 64),(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R (R Z7446 u16 16) u80 80) u108 108),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3767⟩,⟨⟨Z366,(R (R Z5287 u39 39) u103 103),Z366,Z366⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z6630 u108 108),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R (R Z2652 u20 20) u60 60),Z7646,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,(R Z4095 u76 76)⟩,⟨⟨(R Z718 u80 80),(R (R Z5822 u39 39) u103 103),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1869 u108 108),Z6872,(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u124 Z3031 124),(R Z4487 u91 91)⟩,⟨⟨(R u93 Z1077 93),Z6146,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z2239 u108 108),(R Z7265 u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3452,(R Z4777 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4843 u72 72) u91 91),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1142,Z6270,Z1142,Z1142⟩,⟨(R u109 Z2317 109),(R Z7336 u108 108),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3528⟩,⟨⟨(R Z162 u20 20),Z5092,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u93 Z1485 93),(R Z6468 u108 108),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2517 113),(R (R (R Z7469 u16 16) u80 80) u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3866⟩,⟨⟨Z483,(R (R (R Z5513 u39 39) u90 90) u103 103),Z483,Z483⟩,⟨(R Z1788 u39 39),Z6740,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2828,Z7774,Z2828,Z2828⟩,Z4198⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6004 u108 108),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u56 Z2047 56),(R Z7026 u64 64),(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3211,Z4563⟩⟩,⟨⟨⟨Z35,(R Z4911 u76 76),Z35,Z35⟩,⟨Z1180,(R (R Z6316 u16 16) u80 80),Z1180,Z1180⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z7403 u16 16) u80 80),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3617⟩,⟨⟨Z261,(R Z5143 u96 96),Z261,Z261⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6546,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u113 Z2556 113),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,(R Z3984 u72 72)⟩,⟨⟨Z531,(R (R (R Z5609 u39 39) u90 90) u103 103),Z531,Z531⟩,⟨Z1823,(R (R Z6787 u16 16) u80 80),Z1823,Z1823⟩,⟨(R u56 Z2856 56),Z7803,(R u56 Z2856 56),(R u56 Z2856 56)⟩,(R (R Z4338 u39 39) u103 103)⟩,⟨⟨(R u84 Z968 84),Z6052,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z2152,Z7083,Z2152,Z2152⟩,Z3318,Z4670⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4981 u76 76) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u56 Z1205 56),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u109 Z2412 109),(R (R Z7424 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3733⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z5223 u91 91),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u29 Z1566 29),Z6584,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2603 113),(R Z7546 u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩,(R Z4055 u76 76)⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R (R Z5726 u39 39) u96 96) u103 103),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1845,(R Z6855 u64 64),Z1845,Z1845⟩,⟨(R u124 Z2975 124),(R Z7842 u64 64),(R u124 Z2975 124),(R u124 Z2975 124)⟩,(R Z4432 u90 90)⟩,⟨⟨(R u92 (R u84 Z1029 84) 92),Z6106,(R u92 (R u84 Z1029 84) 92),(R u92 (R u84 Z1029 84) 92)⟩,⟨Z2197,(R (R Z7192 u16 16) u80 80),Z2197,Z2197⟩,Z3378,(R Z4751 u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z5029 u39 39) u76 76) u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1327,Z6416,Z1327,Z1327⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z7451 u16 16) u80 80),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3793⟩,⟨⟨(R Z378 u16 16),(R (R Z5423 u39 39) u103 103),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6648 u108 108),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u124 (R u84 Z2674 84) 124),(R Z7666 u64 64),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩,(R Z4119 u76 76)⟩,⟨⟨Z724,Z5842,Z724,Z724⟩,⟨(R u109 (R u102 Z1906 102) 109),(R Z6880 u64 64),(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,(R u124 Z3080 124),(R Z4515 u96 96)⟩,⟨⟨Z1101,Z6162,Z1101,Z1101⟩,⟨Z2247,Z7278,Z2247,Z2247⟩,Z3460,(R Z4803 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4858 u72 72) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1146,(R Z6290 u64 64),Z1146,Z1146⟩,⟨(R u109 Z2321 109),(R Z7369 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3566⟩,⟨⟨(R Z167 u20 20),Z5110,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u93 Z1490 93),Z6476,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2523 49),(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3875⟩,⟨⟨(R Z507 u76 76),(R Z5537 u96 96),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1800,Z6759,Z1800,Z1800⟩,⟨(R (R Z2836 u103 103) u120 120),Z7785,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,(R Z4210 u96 96)⟩,⟨⟨(R Z907 u20 20),Z6014,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u102 Z2067 102),(R (R Z7068 u16 16) u80 80),(R u102 Z2067 102),(R u102 Z2067 102)⟩,Z3242,(R (R Z4623 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4923 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1190,(R (R Z6325 u16 16) u80 80),Z1190,Z1190⟩,⟨(R u109 (R u102 Z2360 102) 109),(R (R Z7407 u16 16) u80 80),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,Z3632⟩,⟨⟨(R u102 Z291 102),(R (R Z5165 u39 39) u103 103),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u29 Z1508 29),Z6556,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2575,Z7503,Z2575,Z2575⟩,(R Z3994 u72 72)⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R (R (R Z5627 u39 39) u90 90) u103 103),(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨Z1827,(R (R Z6791 u16 16) u80 80),Z1827,Z1827⟩,⟨(R u49 Z2895 49),(R Z7819 u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩,(R Z4374 u91 91)⟩,⟨⟨(R u84 Z1016 84),Z6066,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z2170,(R Z7145 u108 108),Z2170,Z2170⟩,Z3327,(R (R Z4733 u72 72) u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R (R Z4994 u39 39) u76 76) u91 91) u103 103),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1215,Z6362,Z1215,Z1215⟩,⟨Z2435,(R (R Z7428 u16 16) u80 80),Z2435,Z2435⟩,Z3756⟩,⟨⟨(R Z352 u103 103),(R Z5242 u90 90),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1593 93),Z6594,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2613 113),(R Z7556 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,(R (R Z4075 u76 76) u91 91)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5738 u96 96),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1851,Z6859,Z1851,Z1851⟩,Z3011,(R Z4450 u90 90)⟩,⟨⟨(R u92 (R u84 Z1033 84) 92),Z6122,(R u92 (R u84 Z1033 84) 92),(R u92 (R u84 Z1033 84) 92)⟩,⟨Z2209,(R (R Z7197 u16 16) u80 80),Z2209,Z2209⟩,Z3393,(R Z4761 u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5037 u76 76),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1380,Z6430,Z1380,Z1380⟩,⟨(R u49 Z2502 49),(R (R Z7455 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3800⟩,⟨⟨(R u65 Z440 65),(R Z5442 u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6656,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2720 113),(R Z7671 u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩,(R Z4142 u91 91)⟩,⟨⟨Z768,(R (R Z5969 u16 16) u80 80),Z768,Z768⟩,⟨(R u102 Z1956 102),(R (R Z6932 u16 16) u80 80),(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R u124 (R u92 Z3087 92) 124),(R Z4526 u96 96)⟩,⟨⟨Z1114,Z6194,Z1114,Z1114⟩,⟨Z2255,(R (R Z7298 u16 16) u80 80),Z2255,Z2255⟩,Z3488,(R (R Z4813 u72 72) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4876 u39 39) u72 72) u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1155,(R (R Z6300 u16 16) u80 80),Z1155,Z1155⟩,⟨(R u109 Z2325 109),(R Z7377 u108 108),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3589⟩,⟨⟨(R u1 Z207 1),(R Z5122 u90 90),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 Z1496 93),Z6486,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2529 49),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3880⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z5561 u39 39) u103 103),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R Z1814 u103 103),Z6773,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u56 Z2841 56),(R Z7795 u64 64),(R u56 Z2841 56),(R u56 Z2841 56)⟩,(R (R Z4223 u39 39) u103 103)⟩,⟨⟨Z936,Z6024,Z936,Z936⟩,⟨(R u109 Z2115 109),(R (R Z7073 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3257,(R (R Z4630 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4955 u76 76) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1196,(R (R Z6330 u16 16) u80 80),Z1196,Z1196⟩,⟨(R u45 Z2383 45),(R (R Z7413 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3642⟩,⟨⟨Z300,Z5173,Z300,Z300⟩,⟨(R (R (R Z1552 u90 90) u96 96) u126 126),Z6564,(R (R (R Z1552 u90 90) u96 96) u126 126),(R (R (R Z1552 u90 90) u96 96) u126 126)⟩,⟨(R u49 Z2579 49),Z7509,(R u49 Z2579 49),(R u49 Z2579 49)⟩,(R (R Z4003 u72 72) u91 91)⟩,⟨⟨(R (R Z563 u76 76) u91 91),(R (R (R Z5664 u39 39) u91 91) u103 103),(R (R Z563 u76 76) u91 91),(R (R Z563 u76 76) u91 91)⟩,⟨Z1831,Z6840,Z1831,Z1831⟩,⟨(R u113 Z2933 113),(R Z7824 u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4383⟩,⟨⟨(R u92 (R u84 Z1020 84) 92),Z6082,(R u92 (R u84 Z1020 84) 92),(R u92 (R u84 Z1020 84) 92)⟩,⟨Z2182,(R (R Z7157 u64 64) u108 108),Z2182,Z2182⟩,Z3337,(R (R (R Z4738 u72 72) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5002 u76 76) u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 Z1228 84),Z6382,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z7432 u16 16) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3762⟩,⟨⟨Z359,(R Z5263 u96 96),Z359,Z359⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z6604 u108 108),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u113 Z2617 113),Z7618,(R u113 Z2617 113),(R u113 Z2617 113)⟩,(R Z4084 u76 76)⟩,⟨⟨(R Z692 u16 16),(R (R Z5763 u39 39) u103 103),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1860,(R Z6864 u108 108),Z1860,Z1860⟩,(R Z3023 u60 60),(R Z4475 u91 91)⟩,⟨⟨Z1042,Z6136,Z1042,Z1042⟩,⟨Z2235,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2235,Z2235⟩,Z3427,(R (R Z4771 u72 72) u90 90)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5050 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1468 29),(R Z6446 u64 64),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2509 113),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3830⟩,⟨⟨(R u65 Z452 65),(R Z5459 u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u102 Z1749 102),(R Z6670 u64 64),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u62 (R u56 Z2745 56) 62),(R Z7740 u64 64),(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩,(R (R Z4159 u39 39) u103 103)⟩,⟨⟨(R Z774 u80 80),Z5976,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u102 Z1966 102),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u102 Z1966 102),(R u102 Z1966 102)⟩,(R u124 (R u92 Z3096 92) 124),(R Z4533 u96 96)⟩,⟨⟨Z1125,(R Z6232 u64 64),Z1125,Z1125⟩,⟨(R u45 Z2297 45),(R (R Z7303 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3495,(R Z4819 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4831 u72 72) u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1139,Z6262,Z1139,Z1139⟩,⟨(R u109 Z2314 109),Z7311,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3503⟩,⟨⟨Z150,Z5067,Z150,Z150⟩,⟨(R u29 Z1477 29),Z6462,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2514 113),(R (R Z7466 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3855⟩,⟨⟨Z472,(R (R Z5487 u39 39) u103 103),Z472,Z472⟩,⟨Z1762,(R (R Z6716 u16 16) u80 80),Z1762,Z1762⟩,⟨Z2787,(R Z7758 u64 64),Z2787,Z2787⟩,Z4172⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5996,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u102 Z1974 102),Z7014,(R u102 Z1974 102),(R u102 Z1974 102)⟩,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z4551 u96 96)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4906 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1171,(R (R Z6312 u16 16) u80 80),Z1171,Z1171⟩,⟨(R u45 Z2333 45),(R (R Z7398 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3614⟩,⟨⟨Z247,(R Z5133 u91 91),Z247,Z247⟩,⟨(R u29 Z1501 29),Z6538,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2551 113),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3886⟩,⟨⟨Z519,(R (R Z5593 u90 90) u91 91),Z519,Z519⟩,⟨Z1820,(R (R Z6783 u16 16) u80 80),Z1820,Z1820⟩,⟨(R u56 Z2850 56),(R Z7800 u108 108),(R u56 Z2850 56),(R u56 Z2850 56)⟩,Z4251⟩,⟨⟨(R Z959 u20 20),(R (R Z6042 u16 16) u80 80),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z2136,(R (R Z7080 u16 16) u80 80),Z2136,Z2136⟩,(R u124 Z3296 124),(R (R Z4648 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4968 u76 76) u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1201,(R (R Z6344 u16 16) u80 80),Z1201,Z1201⟩,⟨(R u45 Z2398 45),(R (R Z7419 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3665⟩,⟨⟨Z340,Z5208,Z340,Z340⟩,⟨(R u29 Z1557 29),(R Z6576 u108 108),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2590 49),Z7533,(R u49 Z2590 49),(R u49 Z2590 49)⟩,(R Z4023 u72 72)⟩,⟨⟨Z580,(R (R (R Z5709 u39 39) u96 96) u103 103),Z580,Z580⟩,⟨Z1836,Z6848,Z1836,Z1836⟩,⟨(R u62 Z2964 62),(R Z7836 u64 64),(R u62 Z2964 62),(R u62 Z2964 62)⟩,(R (R Z4426 u90 90) u96 96)⟩,⟨⟨(R u84 Z1025 84),Z6096,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z2187,(R Z7187 u64 64),Z2187,Z2187⟩,Z3359,(R (R Z4744 u72 72) u76 76)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z5013 u39 39) u76 76) u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1316,Z6402,Z1316,Z1316⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z7447 u16 16) u80 80),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3769⟩,⟨⟨Z369,(R (R Z5291 u39 39) u103 103),Z369,Z369⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6636 u108 108),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u124 Z2662 124),(R Z7653 u108 108),(R u124 Z2662 124),(R u124 Z2662 124)⟩,(R Z4098 u76 76)⟩,⟨⟨(R Z719 u80 80),(R (R Z5823 u39 39) u103 103),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1870 u108 108),(R Z6873 u64 64),(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z3037,(R Z4490 u91 91)⟩,⟨⟨(R u93 Z1083 93),Z6150,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z2240 u108 108),(R Z7272 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3454,(R Z4783 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4848 u72 72) u91 91),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1143,Z6278,Z1143,Z1143⟩,⟨(R u109 Z2318 109),Z7341,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3536⟩,⟨⟨(R Z164 u20 20),Z5095,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u93 Z1486 93),Z6470,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2519 113),(R (R (R Z7470 u16 16) u80 80) u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3868⟩,⟨⟨Z492,(R Z5516 u90 90),Z492,Z492⟩,⟨Z1789,(R (R Z6749 u16 16) u80 80),Z1789,Z1789⟩,⟨Z2831,(R Z7775 u64 64),Z2831,Z2831⟩,(R Z4202 u90 90)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6006,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2048,Z7039,Z2048,Z2048⟩,(R (R Z3233 u61 61) u64 64),Z4564⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4913 u39 39) u76 76) u103 103),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1181,(R (R Z6318 u16 16) u80 80),Z1181,Z1181⟩,⟨(R u109 Z2356 109),(R (R (R Z7404 u16 16) u80 80) u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3618⟩,⟨⟨(R Z270 u38 38),(R Z5147 u96 96),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u29 Z1505 29),Z6550,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2557 113),Z7489,(R u113 Z2557 113),(R u113 Z2557 113)⟩,(R Z3990 u72 72)⟩,⟨⟨Z536,(R Z5610 u90 90),Z536,Z536⟩,⟨Z1824,(R (R Z6788 u16 16) u80 80),Z1824,Z1824⟩,⟨(R u56 Z2859 56),Z7806,(R u56 Z2859 56),(R u56 Z2859 56)⟩,(R (R Z4340 u39 39) u103 103)⟩,⟨⟨(R u84 Z969 84),Z6054,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z2156,Z7085,Z2156,Z2156⟩,Z3319,Z4672⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R (R Z4983 u39 39) u76 76) u90 90) u103 103),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1209,Z6350,Z1209,Z1209⟩,⟨(R u109 Z2420 109),(R (R Z7425 u16 16) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3735⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z5224 u96 96),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u29 Z1567 29),Z6586,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2604 113),(R (R Z7551 u64 64) u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩,(R Z4063 u76 76)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z5727 u39 39) u96 96) u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1847,(R Z6856 u108 108),Z1847,Z1847⟩,⟨(R u124 Z2986 124),(R Z7845 u64 64),(R u124 Z2986 124),(R u124 Z2986 124)⟩,(R (R (R Z4438 u39 39) u90 90) u103 103)⟩,⟨⟨(R u92 (R u84 Z1030 84) 92),(R (R Z6110 u16 16) u80 80),(R u92 (R u84 Z1030 84) 92),(R u92 (R u84 Z1030 84) 92)⟩,⟨Z2198,(R (R Z7194 u16 16) u80 80),Z2198,Z2198⟩,Z3382,(R (R Z4755 u72 72) u90 90)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z5030 u39 39) u76 76) u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1328 u28 28),Z6418,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u49 Z2490 49),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3794⟩,⟨⟨Z406,(R (R (R Z5435 u39 39) u90 90) u103 103),Z406,Z406⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6650 u64 64) u108 108),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2682 49),(R Z7667 u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R Z4120 u76 76)⟩,⟨⟨(R Z745 u16 16),Z5954,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u102 Z1951 102),(R Z6882 u64 64),(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R u124 (R u92 Z3082 92) 124),(R (R (R Z4522 u39 39) u96 96) u103 103)⟩,⟨⟨Z1107,Z6164,Z1107,Z1107⟩,⟨Z2249,(R (R Z7293 u16 16) u80 80),Z2249,Z2249⟩,Z3462,(R (R (R Z4805 u39 39) u72 72) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4860 u39 39) u72 72) u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1147,(R (R Z6294 u16 16) u80 80),Z1147,Z1147⟩,⟨(R u109 Z2322 109),(R Z7370 u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3572⟩,⟨⟨(R u84 Z177 84),(R (R Z5115 u90 90) u91 91),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u93 Z1491 93),Z6478,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2524 49),(R (R Z7474 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3876⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z5543 u39 39) u103 103),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1811,(R Z6763 u64 64),Z1811,Z1811⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z7786 u64 64),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩,(R Z4211 u96 96)⟩,⟨⟨(R u84 Z921 84),Z6016,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R Z7069 u16 16) u80 80),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,Z3244,(R (R Z4624 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4929 u39 39) u76 76) u103 103),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1192,(R (R Z6326 u16 16) u80 80),Z1192,Z1192⟩,⟨(R u109 Z2362 109),(R (R Z7409 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3633⟩,⟨⟨(R u102 Z292 102),(R (R Z5166 u39 39) u103 103),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6558,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2576 49),(R Z7505 u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩,(R Z3996 u72 72)⟩,⟨⟨(R Z560 u76 76),(R (R (R Z5631 u39 39) u90 90) u103 103),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1828,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1828,Z1828⟩,⟨(R u113 Z2921 113),(R Z7821 u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R Z4378 u96 96)⟩,⟨⟨(R u92 (R u84 Z1017 84) 92),Z6068,(R u92 (R u84 Z1017 84) 92),(R u92 (R u84 Z1017 84) 92)⟩,⟨Z2171,Z7146,Z2171,Z2171⟩,Z3328,(R (R Z4734 u72 72) u76 76)⟩⟩,⟨⟨⟨Z87,(R (R Z4995 u76 76) u91 91),Z87,Z87⟩,⟨(R u56 Z1216 56),Z6366,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7429 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3758⟩,⟨⟨Z354,(R Z5252 u91 91),Z354,Z354⟩,⟨(R u93 Z1594 93),Z6596,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2614 113),(R Z7604 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,(R (R Z4079 u76 76) u96 96)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5746 u96 96),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1854,Z6861,Z1854,Z1854⟩,Z3012,(R Z4452 u90 90)⟩,⟨⟨(R u84 Z1034 84),Z6130,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z2229,(R (R Z7198 u16 16) u80 80),Z2229,Z2229⟩,Z3395,(R Z4767 u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5041 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1381 u28 28),Z6434,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u49 Z2505 49),(R (R Z7456 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3823⟩,⟨⟨(R u65 Z441 65),(R Z5449 u91 91),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1712,Z6658,Z1712,Z1712⟩,⟨Z2731,(R Z7677 u64 64),Z2731,Z2731⟩,(R Z4146 u96 96)⟩,⟨⟨(R Z771 u80 80),(R (R Z5970 u16 16) u80 80),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u102 Z1961 102),(R (R Z6934 u16 16) u80 80),(R u102 Z1961 102),(R u102 Z1961 102)⟩,(R u124 Z3089 124),(R Z4527 u96 96)⟩,⟨⟨Z1117,Z6198,Z1117,Z1117⟩,⟨Z2257,(R (R Z7299 u16 16) u80 80),Z2257,Z2257⟩,Z3489,(R (R Z4815 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4877 u39 39) u72 72) u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1158,(R (R Z6302 u16 16) u80 80),Z1158,Z1158⟩,⟨(R u109 Z2326 109),(R Z7378 u108 108),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3591⟩,⟨⟨(R u65 Z221 65),(R Z5126 u90 90),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1497 93),(R Z6490 u64 64),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2530 49),(R (R Z7481 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3881⟩,⟨⟨Z512,(R (R Z5565 u39 39) u103 103),Z512,Z512⟩,⟨Z1815,Z6774,Z1815,Z1815⟩,⟨(R u56 Z2843 56),(R Z7796 u64 64),(R u56 Z2843 56),(R u56 Z2843 56)⟩,(R (R Z4224 u39 39) u103 103)⟩,⟨⟨Z953,(R Z6026 u64 64),Z953,Z953⟩,⟨(R u109 Z2116 109),(R (R Z7074 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3258,(R (R Z4631 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4958 u39 39) u76 76) u103 103),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1197,(R (R Z6334 u16 16) u80 80),Z1197,Z1197⟩,⟨(R u45 Z2385 45),(R (R Z7414 u16 16) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3644⟩,⟨⟨Z308,Z5177,Z308,Z308⟩,⟨Z1553,(R Z6568 u64 64),Z1553,Z1553⟩,⟨(R u49 Z2586 49),Z7510,(R u49 Z2586 49),(R u49 Z2586 49)⟩,(R (R Z4006 u72 72) u96 96)⟩,⟨⟨(R Z564 u91 91),(R (R (R Z5681 u39 39) u91 91) u103 103),(R Z564 u91 91),(R Z564 u91 91)⟩,⟨Z1832,(R Z6841 u108 108),Z1832,Z1832⟩,⟨(R u113 Z2939 113),(R (R Z7829 u64 64) u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩,(R (R Z4390 u39 39) u103 103)⟩,⟨⟨(R u84 Z1021 84),Z6086,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z2183 u108 108),(R Z7162 u64 64),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3339,(R (R (R Z4739 u72 72) u76 76) u91 91)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R (R Z5004 u39 39) u76 76) u96 96) u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R Z1251 u72 72) u96 96) u120 120),Z6386,(R (R (R Z1251 u72 72) u96 96) u120 120),(R (R (R Z1251 u72 72) u96 96) u120 120)⟩,⟨Z2469,(R (R (R Z7433 u16 16) u64 64) u80 80),Z2469,Z2469⟩,Z3763⟩,⟨⟨Z360,(R (R Z5269 u39 39) u103 103),Z360,Z360⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z6606,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨Z2626,(R Z7622 u64 64),Z2626,Z2626⟩,(R (R (R Z4090 u39 39) u76 76) u103 103)⟩,⟨⟨(R Z694 u16 16),(R (R Z5767 u39 39) u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1865 u108 108),(R Z6865 u108 108),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u124 Z3026 124),(R (R (R Z4482 u39 39) u91 91) u103 103)⟩,⟨⟨(R u29 Z1044 29),Z6138,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z2236 u108 108),Z7202,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3433,(R (R Z4773 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5058,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1471 29),Z6454,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u113 Z2510 113),(R (R (R Z7461 u16 16) u80 80) u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3842⟩,⟨⟨Z455,(R Z5463 u96 96),Z455,Z455⟩,⟨(R u102 Z1751 102),Z6676,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u62 (R u56 Z2749 56) 62),(R Z7741 u108 108),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩,(R (R Z4160 u39 39) u103 103)⟩,⟨⟨Z776,Z5978,Z776,Z776⟩,⟨(R u102 Z1967 102),Z6947,(R u102 Z1967 102),(R u102 Z1967 102)⟩,(R u124 (R Z3099 u108 108) 124),(R Z4534 u96 96)⟩,⟨⟨Z1128,Z6242,Z1128,Z1128⟩,⟨(R u45 Z2301 45),(R (R Z7305 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3496,(R Z4820 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4837 u72 72) u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1140,(R Z6266 u108 108),Z1140,Z1140⟩,⟨(R u109 Z2315 109),Z7314,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3505⟩,⟨⟨Z156,Z5068,Z156,Z156⟩,⟨(R (R u29 Z1483 29) u61 61),Z6464,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u113 Z2515 113),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3857⟩,⟨⟨Z475,Z5489,Z475,Z475⟩,⟨Z1765,Z6723,Z1765,Z1765⟩,⟨(R u56 Z2791 56),(R Z7769 u108 108),(R u56 Z2791 56),(R u56 Z2791 56)⟩,Z4188⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5998,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u102 Z1975 102),(R Z7017 u108 108),(R u102 Z1975 102),(R u102 Z1975 102)⟩,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R Z4559 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4909 u76 76) u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1172,(R (R Z6313 u16 16) u80 80),Z1172,Z1172⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z7399 u16 16) u80 80),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3615⟩,⟨⟨Z249,(R Z5137 u91 91),Z249,Z249⟩,⟨(R u29 Z1502 29),(R Z6542 u108 108),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2554 113),(R (R Z7486 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,(R (R Z3974 u72 72) u76 76)⟩,⟨⟨Z522,(R (R (R (R Z5600 u39 39) u90 90) u96 96) u103 103),Z522,Z522⟩,⟨Z1821,(R (R Z6784 u16 16) u80 80),Z1821,Z1821⟩,⟨(R u56 Z2852 56),(R Z7801 u108 108),(R u56 Z2852 56),(R u56 Z2852 56)⟩,(R Z4322 u91 91)⟩,⟨⟨(R Z960 u20 20),Z6046,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z2150,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2150,Z2150⟩,(R (R (R Z3314 u96 96) u120 120) u126 126),Z4654⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4971 u39 39) u76 76) u103 103),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1203,(R (R (R Z6345 u16 16) u64 64) u80 80),Z1203,Z1203⟩,⟨(R u109 Z2409 109),(R (R Z7421 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3710⟩,⟨⟨Z343,(R Z5211 u96 96),Z343,Z343⟩,⟨(R u29 Z1564 29),Z6578,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2591 49),Z7537,(R u49 Z2591 49),(R u49 Z2591 49)⟩,(R Z4048 u72 72)⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z5710 u96 96),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1837,(R Z6849 u108 108),Z1837,Z1837⟩,⟨(R u62 Z2965 62),(R Z7839 u64 64),(R u62 Z2965 62),(R u62 Z2965 62)⟩,(R Z4430 u90 90)⟩,⟨⟨(R u92 (R u84 Z1026 84) 92),(R Z6098 u64 64),(R u92 (R u84 Z1026 84) 92),(R u92 (R u84 Z1026 84) 92)⟩,⟨(R Z2188 u108 108),(R (R Z7189 u16 16) u80 80),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3373,(R (R Z4745 u72 72) u76 76)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5014 u76 76),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1317,Z6410,Z1317,Z1317⟩,⟨(R Z2485 u80 80),(R (R Z7448 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3773⟩,⟨⟨Z372,Z5293,Z372,Z372⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6640 u108 108),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u124 (R u84 Z2663 84) 124),Z7654,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩,(R Z4099 u76 76)⟩,⟨⟨(R Z720 u80 80),(R (R Z5827 u39 39) u103 103),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R Z1894 u38 38) u39 39),Z6875,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,Z3042,(R Z4512 u91 91)⟩,⟨⟨Z1091,Z6154,Z1091,Z1091⟩,⟨Z2241,(R Z7273 u108 108),Z2241,Z2241⟩,Z3456,(R Z4799 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R (R Z4851 u39 39) u72 72) u96 96) u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1144,Z6286,Z1144,Z1144⟩,⟨(R u109 Z2319 109),Z7362,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3540⟩,⟨⟨(R Z165 u20 20),Z5105,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u93 Z1487 93),Z6472,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2521 113),(R (R (R Z7471 u16 16) u80 80) u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3873⟩,⟨⟨Z503,(R Z5527 u91 91),Z503,Z503⟩,⟨(R Z1791 u39 39),Z6756,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z7776 u108 108),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,(R Z4203 u90 90)⟩,⟨⟨Z883,Z6010,Z883,Z883⟩,⟨(R u56 Z2049 56),(R (R Z7053 u16 16) u80 80),(R u56 Z2049 56),(R u56 Z2049 56)⟩,(R (R Z3234 u61 61) u64 64),Z4587⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4916 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1183,(R (R (R Z6322 u16 16) u80 80) u108 108),Z1183,Z1183⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R Z7405 u16 16) u80 80),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,Z3619⟩,⟨⟨(R u102 Z282 102),(R (R Z5149 u39 39) u103 103),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u29 Z1506 29),Z6552,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2558 113),Z7495,(R u113 Z2558 113),(R u113 Z2558 113)⟩,(R Z3991 u72 72)⟩,⟨⟨Z551,(R (R (R Z5625 u39 39) u90 90) u103 103),Z551,Z551⟩,⟨Z1825,(R (R Z6789 u16 16) u80 80),Z1825,Z1825⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z7807 u64 64),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩,Z4343⟩,⟨⟨(R u84 Z972 84),Z6062,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z2158,(R Z7088 u108 108),Z2158,Z2158⟩,Z3320,Z4690⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4986 u76 76) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u56 Z1210 56),Z6352,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u109 Z2421 109),(R (R Z7426 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3739⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z5227 u39 39) u103 103),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u29 Z1568 29),Z6588,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2605 113),Z7554,(R u113 Z2605 113),(R u113 Z2605 113)⟩,(R (R Z4070 u76 76) u90 90)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z5731 u39 39) u96 96) u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1848,Z6857,Z1848,Z1848⟩,(R (R Z2997 u90 90) u126 126),(R Z4442 u90 90)⟩,⟨⟨(R u84 Z1031 84),Z6114,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z2199,(R (R (R Z7195 u16 16) u80 80) u108 108),Z2199,Z2199⟩,Z3384,(R (R Z4756 u72 72) u91 91)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z5031 u39 39) u76 76) u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1330 u28 28),(R Z6424 u108 108),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u49 Z2493 49),(R (R Z7453 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3797⟩,⟨⟨(R u1 Z408 1),(R Z5436 u90 90),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6652 u64 64) u108 108),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2708 113),(R Z7668 u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4124⟩,⟨⟨(R Z747 u16 16),Z5958,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u102 Z1953 102),(R Z6883 u64 64),(R u102 Z1953 102),(R u102 Z1953 102)⟩,(R u124 Z3083 124),(R (R (R Z4523 u39 39) u96 96) u103 103)⟩,⟨⟨Z1108,Z6178,Z1108,Z1108⟩,⟨Z2251,(R (R Z7294 u16 16) u80 80),Z2251,Z2251⟩,Z3465,(R Z4806 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4862 u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1148,(R (R Z6296 u16 16) u80 80),Z1148,Z1148⟩,⟨(R u109 Z2323 109),Z7371,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3574⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R Z5117 u90 90),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u93 Z1492 93),Z6480,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2525 49),(R (R Z7475 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3878⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z5559 u39 39) u103 103),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R Z1812 u103 103),(R (R Z6764 u16 16) u80 80),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z7790 u64 64),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩,Z4215⟩,⟨⟨(R u84 Z922 84),Z6018,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u45 Z2084 45),(R (R Z7070 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3245,(R (R Z4627 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4932 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1193,(R (R Z6328 u16 16) u80 80),Z1193,Z1193⟩,⟨(R u109 (R u102 Z2364 102) 109),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,Z3639⟩,⟨⟨(R u102 Z293 102),(R (R Z5167 u39 39) u103 103),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6560,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2577 49),Z7506,(R u49 Z2577 49),(R u49 Z2577 49)⟩,(R (R Z3998 u72 72) u90 90)⟩,⟨⟨(R (R Z561 u76 76) u91 91),(R Z5646 u90 90),(R (R Z561 u76 76) u91 91),(R (R Z561 u76 76) u91 91)⟩,⟨Z1829,Z6813,Z1829,Z1829⟩,⟨(R u113 Z2927 113),(R (R Z7822 u64 64) u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4381⟩,⟨⟨(R u84 Z1018 84),Z6070,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z2179,Z7150,Z2179,Z2179⟩,Z3331,(R (R Z4736 u72 72) u76 76)⟩⟩,⟨⟨⟨Z88,(R (R Z4997 u76 76) u91 91),Z88,Z88⟩,⟨(R u56 Z1217 56),Z6368,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7430 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3759⟩,⟨⟨Z356,(R Z5253 u91 91),Z356,Z356⟩,⟨(R u93 Z1595 93),(R Z6598 u64 64),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2615 113),(R Z7613 u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩,(R Z4082 u76 76)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5761 u39 39) u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1856,(R Z6862 u64 64),Z1856,Z1856⟩,Z3018,(R Z4467 u90 90)⟩,⟨⟨(R u92 (R u84 Z1035 84) 92),Z6132,(R u92 (R u84 Z1035 84) 92),(R u92 (R u84 Z1035 84) 92)⟩,⟨Z2230,(R (R Z7199 u16 16) u80 80),Z2230,Z2230⟩,Z3397,(R Z4769 u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5042 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1382 u28 28),Z6442,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u113 Z2506 113),(R (R Z7457 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3827⟩,⟨⟨(R u65 Z446 65),(R Z5453 u91 91),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1735 u38 38),Z6662,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2734,(R Z7681 u64 64),Z2734,Z2734⟩,Z4152⟩,⟨⟨(R Z772 u80 80),(R (R Z5972 u16 16) u80 80),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u102 Z1962 102),(R (R Z6941 u16 16) u80 80),(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R u124 (R u92 Z3091 92) 124),(R Z4530 u96 96)⟩,⟨⟨Z1122,Z6202,Z1122,Z1122⟩,⟨Z2260,(R (R (R Z7300 u16 16) u80 80) u108 108),Z2260,Z2260⟩,Z3491,(R Z4816 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4878 u39 39) u72 72) u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1161,(R (R Z6304 u16 16) u80 80),Z1161,Z1161⟩,⟨(R u109 Z2328 109),(R (R Z7382 u64 64) u108 108),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3594⟩,⟨⟨(R u65 Z227 65),(R (R Z5127 u91 91) u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1498 93),(R Z6492 u64 64),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2531 49),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3882⟩,⟨⟨Z513,Z5567,Z513,Z513⟩,⟨(R Z1817 u103 103),(R Z6778 u64 64),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u56 Z2844 56),(R Z7797 u108 108),(R u56 Z2844 56),(R u56 Z2844 56)⟩,Z4230⟩,⟨⟨Z954,Z6030,Z954,Z954⟩,⟨(R u109 Z2121 109),(R (R (R Z7075 u16 16) u80 80) u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3260,(R (R Z4632 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4959 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1198,(R (R Z6336 u16 16) u80 80),Z1198,Z1198⟩,⟨(R u45 Z2386 45),(R (R Z7415 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3645⟩,⟨⟨Z321,Z5178,Z321,Z321⟩,⟨(R u29 Z1554 29),Z6570,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2587 49),(R Z7511 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,(R (R (R Z4018 u39 39) u72 72) u103 103)⟩,⟨⟨Z567,(R (R (R Z5682 u39 39) u91 91) u103 103),Z567,Z567⟩,⟨Z1833,Z6842,Z1833,Z1833⟩,⟨Z2942,(R (R Z7831 u64 64) u108 108),Z2942,Z2942⟩,(R (R Z4391 u39 39) u103 103)⟩,⟨⟨(R u84 Z1022 84),Z6088,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z2184 u108 108),(R (R Z7173 u16 16) u80 80),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3351,(R (R (R Z4740 u72 72) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5005 u76 76) u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1255 29),Z6392,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2475,(R (R Z7444 u16 16) u80 80),Z2475,Z2475⟩,Z3764⟩,⟨⟨Z363,(R (R Z5285 u39 39) u103 103),Z363,Z363⟩,⟨(R (R Z1630 u16 16) u64 64),Z6614,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2628,Z7643,Z2628,Z2628⟩,(R (R (R Z4091 u39 39) u76 76) u103 103)⟩,⟨⟨(R Z695 u16 16),(R (R Z5817 u39 39) u103 103),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1866 u108 108),(R (R Z6868 u64 64) u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u124 Z3028 124),(R (R (R Z4483 u39 39) u91 91) u103 103)⟩,⟨⟨(R u29 Z1057 29),(R Z6142 u108 108),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z2237 u108 108),Z7203,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3434,(R Z4774 u72 72)⟩⟩,⟨⟨⟨Z139,(R Z5062 u96 96),Z139,Z139⟩,⟨(R u29 Z1473 29),Z6456,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2511 113),(R (R Z7462 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3850⟩,⟨⟨Z459,(R (R Z5481 u39 39) u103 103),Z459,Z459⟩,⟨Z1753,Z6680,Z1753,Z1753⟩,⟨(R u102 Z2770 102),Z7742,(R u102 Z2770 102),(R u102 Z2770 102)⟩,Z4162⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5990,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u102 Z1969 102),(R Z7008 u64 64),(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u109 (R u93 Z3147 93) 109),(R Z4535 u96 96)⟩,⟨⟨Z1135,Z6246,Z1135,Z1135⟩,⟨(R u45 Z2302 45),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3498,(R (R (R Z4826 u72 72) u90 90) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R (R Z4841 u39 39) u72 72) u91 91) u103 103),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1141,(R Z6268 u108 108),Z1141,Z1141⟩,⟨(R u109 Z2316 109),Z7334,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3506⟩,⟨⟨Z159,(R Z5089 u90 90),Z159,Z159⟩,⟨(R u93 Z1484 93),(R Z6466 u108 108),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2516 113),(R (R (R Z7468 u16 16) u80 80) u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3861⟩,⟨⟨Z478,Z5493,Z478,Z478⟩,⟨(R Z1786 u39 39),(R (R Z6733 u16 16) u80 80),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u56 Z2796 56),Z7770,(R u56 Z2796 56),(R u56 Z2796 56)⟩,Z4196⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6002 u108 108),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2030,(R (R Z7021 u64 64) u108 108),Z2030,Z2030⟩,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R Z4560 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4910 u76 76) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1173,(R (R Z6314 u16 16) u80 80),Z1173,Z1173⟩,⟨(R u45 Z2336 45),(R (R Z7402 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3616⟩,⟨⟨Z258,(R (R (R Z5140 u39 39) u96 96) u103 103),Z258,Z258⟩,⟨(R u29 Z1503 29),(R Z6544 u108 108),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2555 113),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,(R Z3980 u72 72)⟩,⟨⟨Z524,(R (R Z5603 u90 90) u96 96),Z524,Z524⟩,⟨Z1822,(R (R (R Z6786 u16 16) u80 80) u108 108),Z1822,Z1822⟩,⟨(R u56 Z2853 56),(R (R Z7802 u64 64) u108 108),(R u56 Z2853 56),(R u56 Z2853 56)⟩,(R Z4326 u96 96)⟩,⟨⟨Z962,Z6050,Z962,Z962⟩,⟨Z2151,Z7082,Z2151,Z2151⟩,Z3317,Z4656⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4974 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1204,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1204,Z1204⟩,⟨(R u109 Z2411 109),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3729⟩,⟨⟨(R Z347 u72 72),Z5215,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u29 Z1565 29),Z6582,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2602 113),(R Z7538 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,(R Z4050 u76 76)⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R (R Z5725 u39 39) u96 96) u103 103),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1838,Z6850,Z1838,Z1838⟩,⟨(R Z2970 u60 60),(R Z7841 u64 64),(R Z2970 u60 60),(R Z2970 u60 60)⟩,(R Z4431 u90 90)⟩,⟨⟨(R u84 Z1027 84),Z6102,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z2189,(R (R Z7190 u16 16) u80 80),Z2189,Z2189⟩,Z3375,(R (R Z4750 u72 72) u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5020 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1325,Z6414,Z1325,Z1325⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z7450 u16 16) u80 80),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3774⟩,⟨⟨(R Z377 u16 16),(R Z5418 u90 90),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6644 u108 108),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u124 (R u84 Z2669 84) 124),Z7658,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩,(R Z4103 u76 76)⟩,⟨⟨(R Z721 u80 80),(R (R Z5831 u39 39) u103 103),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u109 (R u102 Z1905 102) 109),(R Z6877 u64 64),(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,(R u124 Z3079 124),(R Z4514 u96 96)⟩,⟨⟨Z1095,Z6156,Z1095,Z1095⟩,⟨Z2243,(R (R Z7277 u64 64) u108 108),Z2243,Z2243⟩,Z3458,(R (R Z4802 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4852 u72 72) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1145,Z6288,Z1145,Z1145⟩,⟨(R u109 Z2320 109),Z7364,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3564⟩,⟨⟨(R Z166 u20 20),Z5108,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u93 Z1488 93),Z6474,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2522,(R (R (R Z7472 u16 16) u80 80) u108 108),Z2522,Z2522⟩,Z3874⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R (R Z5534 u39 39) u96 96) u103 103),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1799,Z6758,Z1799,Z1799⟩,⟨(R Z2835 u120 120),(R (R Z7781 u64 64) u108 108),(R Z2835 u120 120),(R Z2835 u120 120)⟩,(R Z4206 u91 91)⟩,⟨⟨(R Z906 u20 20),Z6012,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u56 Z2050 56),Z7054,(R u56 Z2050 56),(R u56 Z2050 56)⟩,(R (R Z3235 u61 61) u64 64),(R (R Z4622 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4920 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1184,(R (R (R Z6324 u16 16) u80 80) u108 108),Z1184,Z1184⟩,⟨(R u109 Z2359 109),(R (R Z7406 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3620⟩,⟨⟨(R u102 Z283 102),Z5150,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6554,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨Z2574,Z7502,Z2574,Z2574⟩,(R Z3992 u72 72)⟩,⟨⟨Z556,(R (R (R Z5626 u39 39) u90 90) u103 103),Z556,Z556⟩,⟨Z1826,(R (R Z6790 u16 16) u80 80),Z1826,Z1826⟩,⟨(R (R u56 Z2865 56) u64 64),(R Z7818 u108 108),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩,Z4347⟩,⟨⟨(R Z988 u91 91),Z6064,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z2159,Z7089,Z2159,Z2159⟩,Z3325,Z4691⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4991 u76 76) u91 91) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u56 Z1211 56),Z6354,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R u109 Z2424 109),(R (R (R Z7427 u16 16) u80 80) u108 108),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3741⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z5230,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u29 Z1569 29),Z6590,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2612 113),Z7555,(R u113 Z2612 113),(R u113 Z2612 113)⟩,(R (R Z4071 u76 76) u90 90)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5733 u96 96),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1850,Z6858,Z1850,Z1850⟩,Z2999,(R Z4446 u90 90)⟩,⟨⟨(R u92 (R u84 Z1032 84) 92),Z6118,(R u92 (R u84 Z1032 84) 92),(R u92 (R u84 Z1032 84) 92)⟩,⟨Z2205,(R (R Z7196 u16 16) u80 80),Z2205,Z2205⟩,Z3385,(R (R (R Z4760 u39 39) u72 72) u103 103)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z5035 u39 39) u76 76) u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1378,Z6426,Z1378,Z1378⟩,⟨(R u49 Z2497 49),(R (R (R Z7454 u16 16) u80 80) u108 108),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3799⟩,⟨⟨(R u65 Z434 65),(R Z5438 u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6654,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2719 113),(R Z7669 u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩,(R Z4138 u90 90)⟩,⟨⟨(R Z748 u16 16),Z5962,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u102 Z1954 102),(R (R Z6886 u16 16) u80 80),(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R u124 (R u92 Z3085 92) 124),(R (R (R Z4524 u39 39) u96 96) u103 103)⟩,⟨⟨Z1111,Z6182,Z1111,Z1111⟩,⟨Z2253,(R (R Z7295 u16 16) u80 80),Z2253,Z2253⟩,Z3467,(R Z4812 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4867 u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1154,(R (R Z6298 u16 16) u80 80),Z1154,Z1154⟩,⟨(R u109 Z2324 109),Z7375,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3575⟩,⟨⟨(R u1 Z195 1),(R (R (R Z5119 u39 39) u90 90) u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1494 93),Z6484,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2526 49),(R (R Z7477 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3879⟩,⟨⟨(R Z510 u90 90),(R (R Z5560 u39 39) u103 103),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R Z1813 u103 103),Z6771,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2839 u103 103),(R Z7793 u64 64),(R Z2839 u103 103),(R Z2839 u103 103)⟩,(R (R Z4222 u39 39) u103 103)⟩,⟨⟨(R Z934 u90 90),Z6022,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u109 Z2110 109),(R (R Z7072 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3246,(R (R Z4628 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4954 u76 76) u91 91),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1195,(R (R Z6329 u16 16) u80 80),Z1195,Z1195⟩,⟨Z2382,(R (R Z7411 u16 16) u80 80),Z2382,Z2382⟩,Z3641⟩,⟨⟨(R Z294 u72 72),(R (R Z5171 u39 39) u103 103),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u93 Z1534 93),Z6562,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2578 49),Z7507,(R u49 Z2578 49),(R u49 Z2578 49)⟩,(R (R Z4002 u72 72) u91 91)⟩,⟨⟨(R (R Z562 u76 76) u91 91),(R (R Z5658 u91 91) u96 96),(R (R Z562 u76 76) u91 91),(R (R Z562 u76 76) u91 91)⟩,⟨Z1830,(R Z6817 u64 64),Z1830,Z1830⟩,⟨(R u113 Z2928 113),(R Z7823 u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4382⟩,⟨⟨(R u84 Z1019 84),Z6078,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z2180,(R Z7153 u108 108),Z2180,Z2180⟩,Z3335,(R (R Z4737 u72 72) u76 76)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5001 u76 76) u91 91),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u56 Z1221 56),Z6378,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7431 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3760⟩,⟨⟨Z357,(R (R (R Z5260 u39 39) u96 96) u103 103),Z357,Z357⟩,⟨(R (R Z1627 u16 16) u28 28),(R Z6602 u108 108),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u113 Z2616 113),(R (R Z7617 u64 64) u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩,(R Z4083 u76 76)⟩,⟨⟨Z671,(R (R Z5762 u39 39) u103 103),Z671,Z671⟩,⟨Z1857,(R Z6863 u108 108),Z1857,Z1857⟩,(R Z3020 u60 60),(R (R Z4470 u91 91) u96 96)⟩,⟨⟨(R u84 Z1038 84),Z6134,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z2232,(R (R Z7200 u16 16) u80 80),Z2232,Z2232⟩,Z3417,(R Z4770 u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5046 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1383 u28 28),Z6444,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u113 Z2507 113),(R (R Z7459 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3829⟩,⟨⟨(R u65 Z447 65),(R (R (R Z5456 u39 39) u96 96) u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1736,Z6666,Z1736,Z1736⟩,⟨(R u62 (R u56 Z2736 56) 62),(R Z7684 u64 64),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩,(R (R Z4158 u39 39) u103 103)⟩,⟨⟨(R Z773 u80 80),Z5974,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u102 Z1963 102),(R (R Z6944 u16 16) u80 80),(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u124 (R u92 Z3093 92) 124),(R Z4531 u96 96)⟩,⟨⟨Z1124,Z6222,Z1124,Z1124⟩,⟨(R Z2266 u60 60),(R (R Z7301 u16 16) u80 80),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3493,(R (R (R Z4818 u39 39) u72 72) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4882 u39 39) u72 72) u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1167,(R (R Z6309 u16 16) u80 80),Z1167,Z1167⟩,⟨(R u45 Z2330 45),Z7383,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3595⟩,⟨⟨(R u65 Z232 65),(R Z5131 u91 91),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1499 93),Z6534,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2532 49),(R (R Z7483 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3883⟩,⟨⟨Z515,Z5572,Z515,Z515⟩,⟨Z1818,(R (R Z6779 u16 16) u80 80),Z1818,Z1818⟩,⟨(R u56 Z2846 56),(R Z7798 u108 108),(R u56 Z2846 56),(R u56 Z2846 56)⟩,Z4231⟩,⟨⟨(R Z957 u20 20),Z6034,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u109 Z2122 109),(R (R Z7076 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3261,(R (R Z4646 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4965 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1199,(R (R Z6341 u16 16) u80 80),Z1199,Z1199⟩,⟨(R u45 Z2394 45),(R (R Z7417 u16 16) u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3649⟩,⟨⟨(R Z323 u39 39),Z5182,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u29 Z1555 29),Z6572,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2588 49),Z7525,(R u49 Z2588 49),(R u49 Z2588 49)⟩,(R (R (R Z4019 u39 39) u72 72) u103 103)⟩,⟨⟨Z569,(R Z5697 u91 91),Z569,Z569⟩,⟨Z1834,Z6843,Z1834,Z1834⟩,⟨Z2946,(R (R Z7832 u64 64) u108 108),Z2946,Z2946⟩,Z4398⟩,⟨⟨(R u92 (R u84 Z1023 84) 92),Z6092,(R u92 (R u84 Z1023 84) 92),(R u92 (R u84 Z1023 84) 92)⟩,⟨(R Z2185 u108 108),Z7180,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3352,(R (R Z4741 u72 72) u76 76)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5007 u76 76) u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1299 93),Z6396,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2482 u108 108),(R (R Z7445 u16 16) u80 80),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3765⟩,⟨⟨Z365,(R (R Z5286 u39 39) u103 103),Z365,Z365⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z6616,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u56 Z2634 56),(R Z7645 u108 108),(R u56 Z2634 56),(R u56 Z2634 56)⟩,(R Z4094 u76 76)⟩,⟨⟨Z714,(R (R Z5818 u39 39) u103 103),Z714,Z714⟩,⟨(R Z1868 u108 108),Z6869,(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u124 Z3030 124),(R Z4486 u91 91)⟩,⟨⟨(R u93 Z1070 93),(R Z6144 u108 108),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z2238 u108 108),(R Z7264 u64 64),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3451,(R (R (R Z4776 u39 39) u72 72) u103 103)⟩⟩,⟨⟨⟨Z141,(R (R Z5065 u39 39) u103 103),Z141,Z141⟩,⟨(R u29 Z1474 29),Z6458,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2512 113),(R (R Z7463 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3852⟩,⟨⟨Z465,(R (R Z5482 u39 39) u103 103),Z465,Z465⟩,⟨(R u102 Z1755 102),Z6692,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u102 Z2779 102),(R Z7748 u108 108),(R u102 Z2779 102),(R u102 Z2779 102)⟩,Z4169⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5992,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u102 Z1971 102),(R Z7009 u108 108),(R u102 Z1971 102),(R u102 Z1971 102)⟩,(R u109 (R u93 Z3150 93) 109),(R Z4536 u96 96)⟩,⟨⟨Z1136,Z6256,Z1136,Z1136⟩,⟨(R (R u45 Z2312 45) u61 61),Z7307,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3500,(R (R (R Z4827 u72 72) u90 90) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19547 ok19547)
