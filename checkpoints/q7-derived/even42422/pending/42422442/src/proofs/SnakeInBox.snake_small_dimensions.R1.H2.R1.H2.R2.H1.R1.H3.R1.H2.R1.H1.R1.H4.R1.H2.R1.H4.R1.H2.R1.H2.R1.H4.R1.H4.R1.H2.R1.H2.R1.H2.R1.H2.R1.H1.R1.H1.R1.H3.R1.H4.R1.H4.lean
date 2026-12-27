import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s40933 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457297) (lf 127554355527716) (lf 57349)) (node (lf 7969822186296669536392) (lf 878307491057238046) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4362575901) (lf 8855355973274968883224) (lf 4362575901) (lf 4362575901)) (node (lf 1728715) (lf 85221681004558) (lf 1728715) (lf 1728715))) (node (node (lf 13745036271623) (lf 3473729) (lf 1153012775078117412) (lf 13745036271623)) (node (lf 11745419399) (lf 1008905283517022260) (lf 11745419399) (lf 11745419399)) (node (lf 14430052551) (lf 7379454321087469649950) (lf 14430052551) (lf 14430052551)) (node (lf 7047258181) (lf 1098969578946330662) (lf 7047258181) (lf 7047258181))) (node (node (lf 17043571204107) (lf 3309935) (lf 9002902928456405270596) (lf 17043571204107)) (node (lf 61026184060967) (lf 684626313834856464) (lf 61026184060967) (lf 61026184060967)) (node (lf 15906480325) (lf 918826688598081576) (lf 15906480325) (lf 15906480325)) (node (lf 62129722712141) (lf 6125057697579801018376) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 86321931657349) (lf 878287699444989976) (lf 86321931657349) (lf 86321931657349)) (node (lf 9002839869819446395028) (lf 963849490866536464) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441748167) (lf 918839882737614912) (lf 119311441748167) (lf 119311441748167)) (node (lf 64328208916533) (lf 9002983962463372509196) (lf 64328208916533) (lf 64328208916533)))) (node (node (node (lf 1597579) (lf 3391773) (lf 13288128560) (lf 1597579)) (node (lf 103914386137229) (lf 1080950779504255006) (lf 103914386137229) (lf 103914386137229)) (node (lf 516127) (lf 8855148809891132719132) (lf 516127) (lf 516127)) (node (lf 1810589) (lf 972862741596012564) (lf 1810589) (lf 1810589))) (node (node (lf 92919001325703) (lf 3457353) (lf 882796790993518630) (lf 92919001325703)) (node (lf 31338833158153) (lf 963877535526600768) (lf 31338833158153) (lf 31338833158153)) (node (lf 57730333745161) (lf 7527082316872943042590) (lf 57730333745161) (lf 57730333745161)) (node (lf 15369543845) (lf 972885277557686299) (lf 15369543845) (lf 15369543845))) (node (node (lf 96217938911371) (lf 3187075) (lf 1153049062452035672) (lf 96217938911371)) (node (lf 4362477615) (lf 6420178585559972954128) (lf 4362477615) (lf 4362477615)) (node (lf 16040648847) (lf 8855247898978539700270) (lf 16040648847) (lf 16040648847)) (node (lf 7584211047) (lf 1062924286098276360) (lf 7584211047) (lf 7584211047))) (node (node (lf 10256524826167014998022) (lf 89620398899224) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1107989974287270038) (lf 8855139800492854706200) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 9076798001593970114710) (lf 1080973869248577608) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986683961) (lf 882783596853985294) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 11074084997) (lf 3162407) (lf 108864805060676) (lf 11074084997)) (node (lf 303139) (lf 1008913530189774888) (lf 303139) (lf 303139)) (node (lf 1153027620231151800) (lf 8855220867485170778140) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1585320401457348696) (lf 393243) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 7379454317793767399556) (lf 3408215) (lf 1044942872669356080) (lf 7379454317793767399556)) (node (lf 101716168319113) (lf 1080973874818842696) (lf 101716168319113) (lf 101716168319113)) (node (lf 15638012101) (lf 918821191039942686) (lf 15638012101) (lf 15638012101)) (node (lf 16577847527) (lf 1099009161364930670) (lf 16577847527) (lf 16577847527))) (node (node (lf 1225005488064806920) (lf 734173610343907344) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 62125695639569) (lf 8264898028930557345808) (lf 62125695639569) (lf 62125695639569)) (node (lf 15101173905) (lf 963865983540953134) (lf 15101173905) (lf 15101173905)) (node (lf 62129856946225) (lf 1153030365385375752) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14429708439) (lf 878294296783290396) (lf 14429708439) (lf 14429708439)) (node (lf 12416622761) (lf 7895963151853741735960) (lf 12416622761) (lf 12416622761)) (node (lf 48933972287513) (lf 10402988040) (lf 48933972287513) (lf 48933972287513)) (node (lf 134156258083004) (lf 135249863294996) (lf 134156258083004) (lf 134156258083004)))) (node (node (node (lf 4764852231) (lf 3195187) (lf 134154915053656) (lf 4764852231)) (node (lf 810740302977712260) (lf 1008901980485607470) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 55531042086981) (lf 7896107269240841109532) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990885) (lf 90170355744804) (lf 1990885) (lf 1990885))) (node (node (lf 1946263557) (lf 3490145) (lf 140751984590896) (lf 1946263557)) (node (lf 15771984011) (lf 1008923970718318659) (lf 15771984011) (lf 15771984011)) (node (lf 13758980235) (lf 7084360464600666636328) (lf 13758980235) (lf 13758980235)) (node (lf 128108474212521) (lf 1153002877594271752) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 46730922074131) (lf 918813493921341456) (lf 46730922074131) (lf 46730922074131)) (node (lf 64325255864357) (lf 8855247882485865283600) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327135043605) (lf 8855337974269622157364) (lf 64327135043605) (lf 64327135043605)) (node (lf 17248952557) (lf 118756651761676) (lf 17248952557) (lf 17248952557))) (node (node (lf 10330573028832560988180) (lf 85767544659996) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 417835) (lf 8264952076524132401176) (lf 417835) (lf 417835)) (node (lf 123159866572952) (lf 747682759690207244) (lf 123159866572952) (lf 123159866572952)) (node (lf 3293443) (lf 108861718052886) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195157) (lf 17181212708) (lf 77978150488493595035746308)) (node (lf 253979) (lf 918821190502998046) (lf 253979) (lf 253979)) (node (lf 12953559221) (lf 8265105198911463276568) (lf 12953559221) (lf 12953559221)) (node (lf 1810525) (lf 972862741193359374) (lf 1810525) (lf 1810525))) (node (node (lf 40133852274697) (lf 3178821) (lf 1107975676205858852) (lf 40133852274697)) (node (lf 26940786663461) (lf 1080962874132160564) (lf 26940786663461) (lf 26940786663461)) (node (lf 14430036103) (lf 8264898036627138740254) (lf 14430036103) (lf 14430036103)) (node (lf 7852564549) (lf 107762541953072) (lf 7852564549) (lf 7852564549))) (node (node (lf 25840603766799) (lf 3457393) (lf 8781695121958818873412) (lf 25840603766799)) (node (lf 91277957943850287122169894) (lf 5829873768000938803216) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 121509793800333) (lf 963862685006069800) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584194637) (lf 8781388844198808289288) (lf 7584194637) (lf 7584194637))) (node (node (lf 6641530511650192507012) (lf 783715955561054232) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12416606359) (lf 8855401004873196158992) (lf 12416606359) (lf 12416606359)) (node (lf 135804250415303) (lf 963875879145603136) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023543) (lf 90169483231246) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1089541) (lf 3522845) (lf 15972810800) (lf 1089541)) (node (lf 990895282651873428) (lf 864783498371137576) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1564847) (lf 7527028272577902870556) (lf 1564847) (lf 1564847)) (node (lf 6510338079) (lf 738675561106538518) (lf 6510338079) (lf 6510338079))) (node (node (lf 92919001325701) (lf 3391821) (lf 7969876236634862157862) (lf 92919001325701)) (node (lf 57728186064937) (lf 1080969471201902627) (lf 57728186064937) (lf 57728186064937)) (node (lf 12101532535098123534344) (lf 8855247890182446678046) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 7047274567) (lf 1098986071620747332) (lf 7047274567) (lf 7047274567))) (node (node (lf 10671480967) (lf 3383707) (lf 1153056759033544792) (lf 10671480967)) (node (lf 62125695688745) (lf 7526983229984559317008) (lf 62125695688745) (lf 62125695688745)) (node (lf 1974477) (lf 7896071250339426730030) (lf 1974477) (lf 1974477)) (node (lf 7449927727) (lf 140746615554056) (lf 7449927727) (lf 7449927727))) (node (node (lf 10268893331) (lf 963877532842246168) (lf 10268893331) (lf 10268893331)) (node (lf 1515577) (lf 7084261376612771282968) (lf 1515577) (lf 1515577)) (node (lf 5973401685) (lf 1008918473160163404) (lf 5973401685) (lf 5973401685)) (node (lf 7047159865) (lf 1153030365788028942) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 13221601413) (lf 3309863) (lf 134153572876356) (lf 13221601413)) (node (lf 1351843) (lf 810743601377476654) (lf 1351843) (lf 1351843)) (node (lf 140750441906360) (lf 810733700471226396) (lf 140750441906360) (lf 140750441906360)) (node (lf 193520556802136) (lf 13154607172) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 11476770955) (lf 3211609) (lf 140750642249776) (lf 11476770955)) (node (lf 828755251310133384) (lf 963882476215304259) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 128106595131529) (lf 963857187447930910) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577781927) (lf 630578717843881992) (lf 16577781927) (lf 16577781927))) (node (node (lf 9731956873) (lf 878294295977984016) (lf 9731956873) (lf 9731956873)) (node (lf 11289920812058490978322) (lf 7379481334988652527632) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 16175079569) (lf 8855401021365870575662) (lf 16175079569) (lf 16175079569)) (node (lf 13577312605488510992432) (lf 1153049057083326472) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 13745439023113) (lf 864776894657355804) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416524441) (lf 7084333434206809341976) (lf 12416524441) (lf 12416524441)) (node (lf 6510288921) (lf 828747552714588168) (lf 6510288921) (lf 6510288921)) (node (lf 210014103650366) (lf 9002758786880050085908) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 9597689991) (lf 3391797) (lf 134155988795496) (lf 9597689991)) (node (lf 1026919682161262724) (lf 1080959575597277230) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 97926681115943859833552900) (lf 7896125283639350624284) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990887) (lf 972867689868099620) (lf 1990887) (lf 1990887))) (node (node (lf 86321394720907) (lf 3195235) (lf 1071986461069115440) (lf 86321394720907)) (node (lf 3288637453) (lf 1080981571400237142) (lf 3288637453) (lf 3288637453)) (node (lf 1679437) (lf 8855247895680004816936) (lf 1679437) (lf 1679437)) (node (lf 8855486620552901755048) (lf 90169080578056) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 29139004497941) (lf 79170474893328) (lf 29139004497941) (lf 29139004497941)) (node (lf 93091568025198314593337380) (lf 7896071233846752313360) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762974708232082422267924) (lf 8855355988668131672116) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 13651122103080490516530) (lf 135249326424076) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 101715094462613) (lf 1008895937198424092) (lf 101715094462613) (lf 101715094462613)) (node (lf 1548459) (lf 864774696976515096) (lf 1548459) (lf 1548459)) (node (lf 761883) (lf 891797947766325260) (lf 761883) (lf 761883)) (node (lf 3482023) (lf 135249997512726) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335429) (lf 3277079) (lf 118758396592166) (lf 1335429)) (node (lf 1269907) (lf 107212987596830) (lf 1269907) (lf 1269907)) (node (lf 1548469) (lf 6420178592157042720796) (lf 1548469) (lf 1548469)) (node (lf 6241820749) (lf 140747891392526) (lf 6241820749) (lf 6241820749))) (node (node (lf 79791760533807327459983364) (lf 3162439) (lf 1153029267752779812) (lf 79791760533807327459983364)) (node (lf 31339370061863) (lf 900827140743299136) (lf 31339370061863) (lf 31339370061863)) (node (lf 57729259987013) (lf 7379481342685233922078) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443580645) (lf 130852286480432) (lf 16443580645) (lf 16443580645))) (node (node (lf 87420906365067) (lf 3391859) (lf 8707836089169320017990) (lf 87420906365067)) (node (lf 131403384938639) (lf 7084252365015470014480) (lf 131403384938639) (lf 131403384938639)) (node (lf 1958091) (lf 8855401018067335692328) (lf 1958091) (lf 1958091)) (node (lf 15906726093) (lf 7305658325498614562824) (lf 15906726093) (lf 15906726093))) (node (node (lf 810733704834072708) (lf 864774695835664408) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12416508055) (lf 6420169582758764707864) (lf 12416508055) (lf 12416508055)) (node (lf 135804116164759) (lf 8855401031261475225664) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577880279) (lf 107761669537806) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 4630585349) (lf 3473695) (lf 107764488110136) (lf 4630585349)) (node (lf 10551816850382935736334) (lf 918826693899681832) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 11806208975238779568176) (lf 8855193845887406506012) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15101321431) (lf 882790749182656534) (lf 15101321431) (lf 15101321431))) (node (node (lf 110511187435657) (lf 3539277) (lf 8781713119864653971494) (lf 110511187435657)) (node (lf 89464347826477860678582280) (lf 918844288233209928) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 128106595147973) (lf 7896071241543333707806) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449927719) (lf 1071965573368102982) (lf 7449927719) (lf 7449927719))) (node (node (lf 1187857) (lf 3506559) (lf 1187857) (lf 1187857)) (node (lf 4362477609) (lf 8855148803294062952464) (lf 4362477609) (lf 4362477609)) (node (lf 1646737) (lf 900815588623450158) (lf 1646737) (lf 1646737)) (node (lf 16175194343) (lf 7305793433487435923464) (lf 16175194343) (lf 16175194343))) (node (node (lf 118208171548823) (lf 1080953530968047640) (lf 118208171548823) (lf 118208171548823)) (node (lf 31339638497305) (lf 7895918115857467949080) (lf 31339638497305) (lf 31339638497305)) (node (lf 53332287348761) (lf 8855446073854818779212) (lf 53332287348761) (lf 53332287348761)) (node (lf 1693418338057388088) (lf 90169885884436) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 7231862348606289805445) (lf 3375405) (lf 127556637229126) (lf 7231862348606289805445)) (node (lf 1351717) (lf 900815593925050414) (lf 1351717) (lf 1351717)) (node (lf 680003) (lf 7379562406379015110684) (lf 680003) (lf 680003)) (node (lf 17248821469) (lf 14496784472) (lf 17248821469) (lf 17248821469))) (node (node (lf 1155085) (lf 3473755) (lf 1098987168514752560) (lf 1155085)) (node (lf 1044936279962468488) (lf 1008918479804039244) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 128107668906121) (lf 8855401012569777553438) (lf 128107668906121) (lf 128107668906121)) (node (lf 7584161893) (lf 78074452492296) (lf 7584161893) (lf 7584161893))) (node (node (lf 1543675923) (lf 810737552788455440) (lf 1543675923) (lf 1543675923)) (node (lf 1466515) (lf 8264925050528321617936) (lf 1466515) (lf 1466515)) (node (lf 7718215763) (lf 864790090139303988) (lf 7718215763) (lf 7718215763)) (node (lf 132507192107241) (lf 666609713886167052) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 48929945346057) (lf 900809546141335580) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115288604825) (lf 7895990173451506008088) (lf 106115288604825) (lf 106115288604825)) (node (lf 123709622509721) (lf 1098963530357309448) (lf 123709622509721) (lf 123709622509721)) (node (lf 141303419248833) (lf 1098959680723877908) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 10134610055) (lf 3391803) (lf 17181802604) (lf 10134610055)) (node (lf 88859811084653856798556166) (lf 900818886352863267) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1026930679425286276) (lf 1008892084881096732) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1925315) (lf 140748495478820) (lf 1925315) (lf 1925315))) (node (node (lf 112710479093893) (lf 3178857) (lf 140753998102576) (lf 112710479093893)) (node (lf 11068316686594471133196) (lf 5756068777307456864272) (lf 11068316686594471133196) (lf 11068316686594471133196)) (node (lf 12249124496039062568972) (lf 7896071247040891846696) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1925227) (lf 107761266884616) (lf 1925227) (lf 1925227))) (node (node (lf 46731190509573) (lf 1008885487810928656) (lf 46731190509573) (lf 46731190509573)) (node (lf 101716973740181) (lf 900799095949033488) (lf 101716973740181) (lf 101716973740181)) (node (lf 65426915254343) (lf 8265105214304626065460) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577880275) (lf 828739301008605196) (lf 16577880275) (lf 16577880275))) (node (node (lf 119309428007063) (lf 1080949679992627228) (lf 119309428007063) (lf 119309428007063)) (node (lf 1564827) (lf 7527172385566955733016) (lf 1564827) (lf 1564827)) (node (lf 12765570287955020955674) (lf 1098963530625744908) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3211529) (lf 1153030366324899862) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335431) (lf 3424537) (lf 135251071254566) (lf 1335431)) (node (lf 10478164980977407000588) (lf 963877533244899358) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362592287) (lf 7526983236581629083676) (lf 4362592287) (lf 4362592287)) (node (lf 1843421) (lf 85222083657748) (lf 1843421) (lf 1843421))) (node (node (lf 79791760605869320014209028) (lf 3342663) (lf 9002902910864219226148) (lf 79791760605869320014209028)) (node (lf 57727112241161) (lf 105558753960000) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259986953) (lf 8264925058224903012382) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676933) (lf 1044936279022436408) (lf 15906676933) (lf 15906676933))) (node (node (lf 96216999387271) (lf 3424633) (lf 1153051260267364422) (lf 96216999387271)) (node (lf 1071961176664260750) (lf 7895909104260166680592) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1630351) (lf 7527082325669036064814) (lf 1630351) (lf 1630351)) (node (lf 1080994218402152652) (lf 882780298319101960) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 17044108140551) (lf 918817891967852568) (lf 17044108140551) (lf 17044108140551)) (node (lf 16577454247) (lf 7526974227183351070744) (lf 16577454247) (lf 16577454247)) (node (lf 8191327264458147414166) (lf 8265060189303468556360) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986913369) (lf 134149948997646) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 4630683653) (lf 3195173) (lf 129754720993336) (lf 4630683653)) (node (lf 999886538786652302) (lf 107213658685480) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1441187619047669808) (lf 7527055294175667142684) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 14967038111) (lf 1071941933532561430) (lf 14967038111) (lf 14967038111))) (node (node (lf 7379382255801213173892) (lf 3473749) (lf 1107986671322202160) (lf 7379382255801213173892)) (node (lf 128104447402149) (lf 963880284506996808) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107668906183) (lf 900806792530427934) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040927463) (lf 1044953871208480856) (lf 16040927463) (lf 16040927463))) (node (node (lf 26939175837705) (lf 878285499884830736) (lf 26939175837705) (lf 26939175837705)) (node (lf 7583834161) (lf 7379454313390888255504) (lf 7583834161) (lf 7583834161)) (node (lf 15101173961) (lf 918829987132964910) (lf 15101173961) (lf 15101173961)) (node (lf 16040911023) (lf 7969885227341442498568) (lf 16040911023) (lf 16040911023))) (node (node (lf 10671546515) (lf 711654507528044572) (lf 10671546515) (lf 10671546515)) (node (lf 4362543145) (lf 7084306412609045069848) (lf 4362543145) (lf 4362543145)) (node (lf 53332287332425) (lf 8855446079352376918102) (lf 53332287332425) (lf 53332287332425)) (node (lf 140753864851676) (lf 118757188632596) (lf 140753864851676) (lf 140753864851676)))) (node (node (node (lf 2617319431) (lf 3522861) (lf 17181491270) (lf 2617319431)) (node (lf 6778429477) (lf 963865983540641827) (lf 6778429477) (lf 6778429477)) (node (lf 1728707) (lf 8265006121918684200988) (lf 1728707) (lf 1728707)) (node (lf 876611) (lf 16375832692) (lf 876611) (lf 876611))) (node (node (lf 42332338626565) (lf 3375457) (lf 1062968266563715120) (lf 42332338626565)) (node (lf 352267) (lf 117660831105108) (lf 352267) (lf 352267)) (node (lf 5167996939) (lf 7379481348182792060968) (lf 5167996939) (lf 5167996939)) (node (lf 7047028777) (lf 81372987424776) (lf 7047028777) (lf 7047028777))) (node (node (lf 14161191059) (lf 878307490117713936) (lf 14161191059) (lf 14161191059)) (node (lf 31339638579221) (lf 7527082309176361648144) (lf 31339638579221) (lf 31339638579221)) (node (lf 1089988771729391762) (lf 7527172400960118521908) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16175194345) (lf 9395634188) (lf 16175194345) (lf 16175194345))) (node (node (lf 48932092846101) (lf 918820090991370268) (lf 48932092846101) (lf 48932092846101)) (node (lf 499755) (lf 7379508360984463310872) (lf 499755) (lf 499755)) (node (lf 1008925627905540248) (lf 698139315498287116) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3195139) (lf 1153040261795479572) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355901063) (lf 3350935) (lf 17181884534) (lf 13355901063)) (node (lf 96218610196615) (lf 918833290969448500) (lf 96218610196615) (lf 96218610196615)) (node (lf 12027664485213765386246) (lf 8855446047466539712540) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 8929278100447367282850) (lf 891803996086911014) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 918820095555379338) (lf 3195245) (lf 8560181064089500958776) (lf 918820095555379338)) (node (lf 11068532865973654683660) (lf 6641512492847125954576) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 13758980293) (lf 900812290088566824) (lf 13758980293) (lf 13758980293)) (node (lf 16040943787) (lf 129751499767816) (lf 16040943787) (lf 16040943787))) (node (node (lf 83418980840614172431630340) (lf 1080953530431176720) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702322458773) (lf 918813494458548240) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038939215151174) (lf 900825484228100160) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 64329148440629) (lf 1098955282677366796) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 119309428007049) (lf 810737553727979550) (lf 119309428007049) (lf 119309428007049)) (node (lf 855787295240175770) (lf 8855337958876459368472) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1810587) (lf 698140415144149006) (lf 1810587) (lf 1810587)) (node (lf 3211535) (lf 101166076067876) (lf 3211535) (lf 3211535)))))) (node (node (node (node (node (lf 548869) (lf 3490065) (lf 129753378816036) (lf 548869)) (node (lf 972878684850667656) (lf 900809546275553310) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 499765) (lf 963853888913047576) (lf 499765) (lf 499765)) (node (lf 1728667) (lf 828747553117241358) (lf 1728667) (lf 1728667))) (node (node (lf 13745036271621) (lf 3506497) (lf 828752495148138532) (lf 13745036271621)) (node (lf 15503581351) (lf 1008905279020490804) (lf 15503581351) (lf 15503581351)) (node (lf 127008023060679) (lf 7527028273677414498334) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047258149) (lf 140748629696550) (lf 7047258149) (lf 7047258149))) (node (node (lf 25839664226315) (lf 3342703) (lf 1153030369411907652) (lf 25839664226315)) (node (lf 61026184060943) (lf 7895891089861657165840) (lf 61026184060943) (lf 61026184060943)) (node (lf 13758931085) (lf 7896125290236420390952) (lf 13758931085) (lf 13758931085)) (node (lf 7584194667) (lf 738665108900970504) (lf 7584194667) (lf 7584194667))) (node (node (lf 99516339658901) (lf 711652308504789016) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002857884217955877012) (lf 1008885487811330064) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441748119) (lf 7896125303430559924288) (lf 119311441748119) (lf 119311441748119)) (node (lf 16443662517) (lf 1153040261258608652) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 1335443) (lf 3440925) (lf 14496235568) (lf 1335443)) (node (lf 121506572181645) (lf 1080971123556745246) (lf 121506572181645) (lf 121506572181645)) (node (lf 1581247) (lf 6641584557038233780252) (lf 1581247) (lf 1581247)) (node (lf 1826911) (lf 1044920335634071572) (lf 1826911) (lf 1826911))) (node (node (lf 110511187370119) (lf 3539273) (lf 972868784883105830) (lf 110511187370119)) (node (lf 57728185999397) (lf 1008911880586788928) (lf 57728185999397) (lf 57728185999397)) (node (lf 12101532535098123534404) (lf 810734799982854174) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 1892455) (lf 972885282054144068) (lf 1892455) (lf 1892455))) (node (node (lf 10671480971) (lf 3219847) (lf 8781713147352444665944) (lf 10671480971)) (node (lf 3288719377) (lf 6641539514444890226704) (lf 3288719377) (lf 3288719377)) (node (lf 1071978770662473870) (lf 7379562416274619760686) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 62129856897071) (lf 1071931485487235080) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10256777027746147745798) (lf 83568521404440) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1107986675349635222) (lf 6198817661073102192664) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1777753) (lf 8265105225299742343240) (lf 1777753) (lf 1777753)) (node (lf 7852597337) (lf 972855590743572494) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 13221568645) (lf 3211559) (lf 118760409858116) (lf 13221568645)) (node (lf 319523) (lf 1080956280485314600) (lf 319523) (lf 319523)) (node (lf 1153027620231151800) (lf 7084360458003596869660) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1585320401457348696) (lf 1269808) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 1138699) (lf 3424599) (lf 1062957271447273520) (lf 1138699)) (node (lf 128105521160357) (lf 112155823800387) (lf 128105521160357) (lf 128105521160357)) (node (lf 13490495625) (lf 7896125284738862252062) (lf 13490495625) (lf 13490495625)) (node (lf 16040911047) (lf 140753461534830) (lf 16040911047) (lf 16040911047))) (node (node (lf 1225005488064790536) (lf 711647910458277904) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 62126769446929) (lf 8855193839290336739344) (lf 62126769446929) (lf 62126769446929)) (node (lf 16174915729) (lf 1008901980485746734) (lf 16174915729) (lf 16174915729)) (node (lf 62129856913457) (lf 8560262102494514708488) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14429642887) (lf 783715955829489692) (lf 14429642887) (lf 14429642887)) (node (lf 12416622745) (lf 8264898033328603856920) (lf 12416622745) (lf 12416622745)) (node (lf 5973385241) (lf 738675560167014408) (lf 5973385241) (lf 5973385241)) (node (lf 210014640652382) (lf 17181081620) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 2617434119) (lf 3277107) (lf 135254426697816) (lf 2617434119)) (node (lf 1026919682362613922) (lf 1008913530592428078) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 46734412128261) (lf 8265042150715703230492) (lf 46734412128261) (lf 46734412128261)) (node (lf 1876163) (lf 828752501791981604) (lf 1876163) (lf 1876163))) (node (node (lf 42333143932933) (lf 3514795) (lf 1071984262045827120) (lf 42333143932933)) (node (lf 1053937981793255562) (lf 1008923977362178134) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1925323) (lf 7379508369780556333096) (lf 1925323) (lf 1925323)) (node (lf 132506789159081) (lf 82472499068936) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 29139004465171) (lf 918813493921603600) (lf 29139004465171) (lf 29139004465171)) (node (lf 64325255864341) (lf 7379562399781945344016) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974726248130400632900) (lf 918833285667848244) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17248952553) (lf 127552744914956) (lf 17248952553) (lf 17248952553))) (node (node (lf 10330573028832560988168) (lf 107212853379100) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 11584834534455200006170) (lf 8855247886883911794712) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 778333) (lf 85221546786828) (lf 778333) (lf 778333)) (node (lf 3326211) (lf 118757322850326) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1106053) (lf 3277077) (lf 11140464678) (lf 1106053)) (node (lf 221203) (lf 918841536971112478) (lf 221203) (lf 221203)) (node (lf 12953559197) (lf 8855401009271242670104) (lf 12953559197) (lf 12953559197)) (node (lf 6510321749) (lf 1044920335231418382) (lf 6510321749) (lf 6510321749))) (node (node (lf 40134926016521) (lf 3195205) (lf 140748494602276) (lf 40134926016521)) (node (lf 31338833174565) (lf 900825483422728227) (lf 31338833174565) (lf 31338833174565)) (node (lf 8486466154191170060422) (lf 8855193846986918133790) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852564517) (lf 108862053597232) (lf 7852564517) (lf 7852564517))) (node (node (lf 25840603750411) (lf 3482023) (lf 1153049061109858372) (lf 25840603750411)) (node (lf 91277957943850287122169870) (lf 6198808649475800924176) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130305886822541) (lf 1008898681950863400) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315693645) (lf 9002749773083725561864) (lf 7315693645) (lf 7315693645))) (node (node (lf 702645114753925252) (lf 810731499300347928) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 16577405107) (lf 8855446040869469945872) (lf 16577405107) (lf 16577405107)) (node (lf 119311441649815) (lf 1008911876090396736) (lf 119311441649815) (lf 119311441649815)) (node (lf 974963) (lf 91268994875406) (lf 974963) (lf 974963)))) (node (node (node (lf 872488965) (lf 3359007) (lf 16375513136) (lf 872488965)) (node (lf 990895282651873420) (lf 878307491728326696) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1564831) (lf 756690504942682140) (lf 1564831) (lf 1564831)) (node (lf 778327) (lf 747682760361295894) (lf 778327) (lf 778327))) (node (node (lf 110511187370117) (lf 3440973) (lf 8707755006783841157158) (lf 110511187370117)) (node (lf 57727649128457) (lf 1080969474624847936) (lf 57727649128457) (lf 57727649128457)) (node (lf 12101532535098123517960) (lf 7379562407478526738462) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 7047274535) (lf 140750642962500) (lf 7047274535) (lf 7047274535))) (node (node (lf 11745222791) (lf 3408255) (lf 1153055660595642472) (lf 11745222791)) (node (lf 35737416622097) (lf 711647911599128592) (lf 35737416622097) (lf 35737416622097)) (node (lf 1679505) (lf 8265006131814288850990) (lf 1679505) (lf 1679505)) (node (lf 13503521126143666995246) (lf 7231952413996934955016) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 118207768879251) (lf 1008895936929988632) (lf 118207768879251) (lf 118207768879251)) (node (lf 35737953542185) (lf 7379409281792660979736) (lf 35737953542185) (lf 35737953542185)) (node (lf 48934106603545) (lf 1080976068271833164) (lf 48934106603545) (lf 48934106603545)) (node (lf 1693418338862825560) (lf 82473304375316) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 11074183301) (lf 3326247) (lf 135253084520516) (lf 11074183301)) (node (lf 1368227) (lf 864786790262095907) (lf 1368227) (lf 1368227)) (node (lf 565315) (lf 7896017197248293535772) (lf 565315) (lf 565315)) (node (lf 15101321433) (lf 13288128539) (lf 15101321433) (lf 15101321433))) (node (node (lf 13624254603) (lf 3359067) (lf 972886377069330480) (lf 13624254603)) (node (lf 1044936279962468516) (lf 963882483530252364) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 15638143177) (lf 1008893184392724510) (lf 15638143177) (lf 15638143177)) (node (lf 15503777959) (lf 8707493781512778776584) (lf 15503777959) (lf 15503777959))) (node (node (lf 9731940489) (lf 783715955024183312) (lf 9731940489) (lf 9731940489)) (node (lf 1482931) (lf 7527055287578597376016) (lf 1482931) (lf 1482931)) (node (lf 1080987069563076752) (lf 8855446057362144362542) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 1657386792662171696) (lf 9003074032256896827400) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 31337759301653) (lf 864780749122306076) (lf 31337759301653) (lf 31337759301653)) (node (lf 106115288703145) (lf 7379481339386699038744) (lf 106115288703145) (lf 106115288703145)) (node (lf 5973286937) (lf 882790748243132424) (lf 5973286937) (lf 5973286937)) (node (lf 17248952545) (lf 972858889278455828) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 10134560903) (lf 3424565) (lf 135255500439656) (lf 10134560903)) (node (lf 1368103) (lf 1080971124630487086) (lf 1368103) (lf 1368103)) (node (lf 1026932878649893058) (lf 8265060165114212745244) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1892547) (lf 1044925283906158628) (lf 1892547) (lf 1892547))) (node (node (lf 112710479093899) (lf 3260771) (lf 140753326932016) (lf 112710479093899)) (node (lf 7315267621) (lf 1080987066810892384) (lf 7315267621) (lf 7315267621)) (node (lf 59928551661581) (lf 7379562412976084877352) (lf 59928551661581) (lf 59928551661581)) (node (lf 1049465172316979368) (lf 91268592222216) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 46731190542357) (lf 107212048072720) (lf 46731190542357) (lf 46731190542357)) (node (lf 93091568025198314593337364) (lf 8265006115321614434320) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726246480931749908) (lf 963869282075836468) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577896691) (lf 17181016076) (lf 16577896691) (lf 16577896691))) (node (node (lf 119307280507029) (lf 1008892084880957468) (lf 119307280507029) (lf 119307280507029)) (node (lf 1548443) (lf 7896071238244798824472) (lf 1548443) (lf 1548443)) (node (lf 778323) (lf 972862741059141644) (lf 778323) (lf 778323)) (node (lf 3514795) (lf 17181098006) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597573) (lf 3293463) (lf 127554489745446) (lf 1597573)) (node (lf 1269899) (lf 963857187447529502) (lf 1269899) (lf 1269899)) (node (lf 1548445) (lf 6641539521041959993372) (lf 1548445) (lf 1548445)) (node (lf 6241820701) (lf 698140415546802196) (lf 6241820701) (lf 6241820701))) (node (node (lf 79791760605864921497911300) (lf 3211591) (lf 7969885242734605287460) (lf 79791760605864921497911300)) (node (lf 26940786663433) (lf 918839888039215168) (lf 26940786663433) (lf 26940786663433)) (node (lf 40136939708425) (lf 7527055295275178770462) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241477) (lf 17181138992) (lf 15638241477) (lf 15638241477))) (node (node (lf 96216999387275) (lf 3252619) (lf 1153040265150922822) (lf 96216999387275)) (node (lf 855780147877691534) (lf 7379400270195359711248) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1663119) (lf 8855446054063609479208) (lf 1663119) (lf 1663119)) (node (lf 16175177957) (lf 7969741112153366380552) (lf 16175177957) (lf 16175177957))) (node (node (lf 810733705035423876) (lf 878307490654584856) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 16577405095) (lf 6641530511643681980440) (lf 16577405095) (lf 16577405095)) (node (lf 135804653068487) (lf 8855446067257749012544) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577781975) (lf 118756785979406) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1409392645) (lf 3490079) (lf 108863999754296) (lf 1409392645)) (node (lf 10551960982613777399830) (lf 918841537642201128) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11806208975238779568176) (lf 6641611578635998052380) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1843423) (lf 891797948437413910) (lf 1843423) (lf 1843423))) (node (node (lf 110512261177481) (lf 3375445) (lf 972878680487821360) (lf 110512261177481)) (node (lf 89464347826477860678565896) (lf 109956800512067) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 14564270279) (lf 8265006123018195828766) (lf 14564270279) (lf 14564270279)) (node (lf 7986798663) (lf 1098987171132375110) (lf 7986798663) (lf 7986798663))) (node (node (lf 9346855575561) (lf 3539327) (lf 9346855575561) (lf 9346855575561)) (node (lf 3288670225) (lf 6420223621556246741008) (lf 3288670225) (lf 3288670225)) (node (lf 1974497) (lf 7896107279136445759534) (lf 1974497) (lf 1974497)) (node (lf 132507192058031) (lf 7969876220142187741192) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10268893319) (lf 1080947480969371672) (lf 10268893319) (lf 10268893319)) (node (lf 3825639465) (lf 8264852997332330070040) (lf 3825639465) (lf 3825639465)) (node (lf 5973401673) (lf 1008923970718318676) (lf 5973401673) (lf 5973401673)) (node (lf 1693417238545760312) (lf 9932505108) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 1105927) (lf 3391789) (lf 129755660517446) (lf 1105927)) (node (lf 3557105701) (lf 918829992434565166) (lf 3557105701) (lf 3557105701)) (node (lf 1614019) (lf 7527136358968959959068) (lf 1614019) (lf 1614019)) (node (lf 17248821465) (lf 15570526312) (lf 17248821465) (lf 17248821465))) (node (node (lf 1140957195) (lf 3490139) (lf 1107994367903711280) (lf 1140957195)) (node (lf 1044936279962452104) (lf 1080976068271767619) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 8560262138234951729288) (lf 8855446048566051340318) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7584161865) (lf 6051171642093026263048) (lf 7584161865) (lf 7584161865))) (node (node (lf 3422740499) (lf 864770297587589136) (lf 3422740499) (lf 3422740499)) (node (lf 1990835) (lf 8855220860888101011472) (lf 1990835) (lf 1990835)) (node (lf 5704933395) (lf 7896071253637961613364) (lf 5704933395) (lf 5704933395)) (node (lf 141303419363565) (lf 82472767504396) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 48932092846103) (lf 900805692213452828) (lf 48932092846103) (lf 48932092846103)) (node (lf 864792845361676440) (lf 8264925054926368129048) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 119311441666201) (lf 1107970729612066824) (lf 119311441666201) (lf 119311441666201)) (node (lf 141303352131776) (lf 140747420860436) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 11208351879) (lf 3473723) (lf 135255903092846) (lf 11208351879)) (node (lf 10847144904496058220550) (lf 900818886352986164) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1026932878448541828) (lf 1080949679992766492) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1925283) (lf 91269867372582) (lf 1925283) (lf 1925283))) (node (node (lf 702640716170477700) (lf 3211625) (lf 7305793459875714990136) (lf 702640716170477700)) (node (lf 11068532865974057386020) (lf 5829855753602429288464) (lf 11068532865974057386020) (lf 11068532865974057386020)) (node (lf 12249124504285601153036) (lf 8265006128515753967656) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7449976939) (lf 108860778528776) (lf 7449976939) (lf 7449976939))) (node (node (lf 46732801187861) (lf 1008895936393117712) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716973625493) (lf 7896107262643771342864) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106488855) (lf 8855401024664405458996) (lf 48934106488855) (lf 48934106488855)) (node (lf 1108019665060905138) (lf 882782497342357516) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 101715094446217) (lf 1080971123422527516) (lf 101715094446217) (lf 101715094446217)) (node (lf 1466539) (lf 900803493995544600) (lf 1466539) (lf 1466539)) (node (lf 1827037) (lf 1107970729880502284) (lf 1827037) (lf 1827037)) (node (lf 3293449) (lf 1153040261929697302) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597575) (lf 3490073) (lf 17181229094) (lf 1597575)) (node (lf 10478164998020038606868) (lf 1008893184392585246) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 532543) (lf 711654508668895260) (lf 532543) (lf 532543)) (node (lf 15101304989) (lf 828747553519894548) (lf 15101304989) (lf 15101304989))) (node (node (lf 84122371432583) (lf 3375433) (lf 1153030367264423972) (lf 84122371432583)) (node (lf 31339370061861) (lf 107215269298240) (lf 31339370061861) (lf 31339370061861)) (node (lf 57730333745221) (lf 8855220868584682405918) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906676901) (lf 1071957876786708536) (lf 15906676901) (lf 15906676901))) (node (node (lf 96217938927759) (lf 3449251) (lf 1153056757825585222) (lf 96217938927759)) (node (lf 1071961176664227982) (lf 8264843985735028801552) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1958111) (lf 810743596075876398) (lf 1958111) (lf 1958111)) (node (lf 1957999) (lf 891787497708060680) (lf 1957999) (lf 1957999))) (node (node (lf 47830836387863) (lf 918823944382414872) (lf 47830836387863) (lf 47830836387863)) (node (lf 16577257623) (lf 702645110390882328) (lf 16577257623) (lf 16577257623)) (node (lf 9076798002144061571222) (lf 8855355999663247949896) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986913337) (lf 135249460641806) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 4630814725) (lf 3260709) (lf 134152767569976) (lf 4630814725)) (node (lf 999903581552459926) (lf 1008898681950502947) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1441187618913452080) (lf 783712102706954268) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1826975) (lf 1098963531296833558) (lf 1826975) (lf 1826975))) (node (node (lf 7379454313395251101828) (lf 3490133) (lf 140749836845104) (lf 7379454313395251101828)) (node (lf 101716168335497) (lf 1008916274136809539) (lf 101716168335497) (lf 101716168335497)) (node (lf 119310502125705) (lf 7896107270340352737310) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577798375) (lf 1071975468972752984) (lf 16577798375) (lf 16577798375))) (node (node (lf 10035244958226898321416) (lf 734172510832263184) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 7583703057) (lf 7527028265980833103888) (lf 7583703057) (lf 7583703057)) (node (lf 16174915785) (lf 7896125293534955274286) (lf 16174915785) (lf 16174915785)) (node (lf 1080995317913796782) (lf 8560181037701221892104) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 118208171532435) (lf 878288799225069596) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362543129) (lf 7379454317788934766616) (lf 4362543129) (lf 4362543129)) (node (lf 6510288981) (lf 698134917183275016) (lf 6510288981) (lf 6510288981)) (node (lf 140753864851644) (lf 127553281785876) (lf 140753864851644) (lf 140753864851644)))) (node (node (node (lf 4764803079) (lf 3359023) (lf 127557845188696) (lf 4764803079)) (node (lf 6778298373) (lf 963865988708352046) (lf 6778298373) (lf 6778298373)) (node (lf 1613893) (lf 8855301932278463594524) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 16510050422) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1946296333) (lf 3408225) (lf 1071975465952673840) (lf 1946296333)) (node (lf 876587) (lf 123151745450051) (lf 876587) (lf 876587)) (node (lf 12175328511995280900106) (lf 783718699776720936) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 108807456308923179341512744) (lf 6051198663690790535176) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 14161207443) (lf 900809545336029200) (lf 14161207443) (lf 14161207443)) (node (lf 29140480991253) (lf 810727103401459728) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327403610181) (lf 900818887158333492) (lf 64327403610181) (lf 64327403610181)) (node (lf 17248952559) (lf 101164465455116) (lf 17248952559) (lf 17248952559))) (node (node (lf 48932092846089) (lf 918841536836894748) (lf 48932092846089) (lf 48932092846089)) (node (lf 516147) (lf 7527082313574408159256) (lf 516147) (lf 516147)) (node (lf 123159866687640) (lf 698140415009931276) (lf 123159866687640) (lf 123159866687640)) (node (lf 3219847) (lf 10066722838) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13356032135) (lf 3375425) (lf 747687701318516772) (lf 13356032135)) (node (lf 127005338443943) (lf 98966985932852) (lf 127005338443943) (lf 127005338443943)) (node (lf 12027736542807803314182) (lf 6420223629252828135454) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1876069) (lf 972868789379727398) (lf 1876069) (lf 1876069))) (node (node (lf 918820095354028164) (lf 3162479) (lf 1153051259327840312) (lf 918820095354028164)) (node (lf 11068532865974057336844) (lf 7084234350616960499728) (lf 11068532865974057336844) (lf 11068532865974057336844)) (node (lf 13758980237) (lf 7896107275837910876200) (lf 13758980237) (lf 13758980237)) (node (lf 15772246187) (lf 134149546344456) (lf 15772246187) (lf 15772246187))) (node (node (lf 86321931657363) (lf 1080943082922860560) (lf 86321931657363) (lf 86321931657363)) (node (lf 6936804533563976614036) (lf 7896125277042280857616) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103366625961301253300994070) (lf 7896107289032050409536) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7852564565) (lf 140746883989516) (lf 7852564565) (lf 7852564565))) (node (node (lf 828746454143238280) (lf 810734798842003486) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548349) (lf 918817892505059352) (lf 1548349) (lf 1548349)) (node (lf 1827027) (lf 10403037198) (lf 1827027) (lf 1827027)) (node (lf 3244303) (lf 107763145932836) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 548871) (lf 3522833) (lf 134151425392676) (lf 548871)) (node (lf 972878684850651272) (lf 900806791725080606) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4094074909) (lf 1008889885857841176) (lf 4094074909) (lf 4094074909)) (node (lf 1663131) (lf 882790748645785614) (lf 1663131) (lf 1663131))) (node (node (lf 40133852209157) (lf 3522881) (lf 972867685371478052) (lf 40133852209157)) (node (lf 8486285992611741450374) (lf 1008913530995081268) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 118210990497927) (lf 756691604454309918) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315693637) (lf 101158828245019) (lf 7315693637) (lf 7315693637))) (node (node (lf 17043571204103) (lf 3375473) (lf 8560262135479863541828) (lf 17043571204103)) (node (lf 61026049777679) (lf 8264825971336519286800) (lf 61026049777679) (lf 61026049777679)) (node (lf 14832738445) (lf 8265060171711282511912) (lf 14832738445) (lf 14832738445)) (node (lf 62129722662989) (lf 7305649318299359805448) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 99516071190661) (lf 756694357796782104) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002857885867424645268) (lf 1080943082922999824) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122610110881991) (lf 8265060184905422045248) (lf 122610110881991) (lf 122610110881991)) (node (lf 16443547829) (lf 1153051256375050252) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1597587) (lf 3473693) (lf 15570108464) (lf 1597587)) (node (lf 846763051944411276) (lf 783718705078321192) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953575599) (lf 7084306414808068325404) (lf 12953575599) (lf 12953575599)) (node (lf 6510338135) (lf 1071941933398343700) (lf 6510338135) (lf 6510338135))) (node (node (lf 110512261111943) (lf 3293515) (lf 1044926379994775590) (lf 110512261111943)) (node (lf 57727112224777) (lf 1008911876090257472) (lf 57727112224777) (lf 57727112224777)) (node (lf 12101460469257547055112) (lf 7896017198347805163550) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7449944167) (lf 1044942876092203076) (lf 7449944167) (lf 7449944167))) (node (node (lf 11745222795) (lf 3416479) (lf 1153051261475323992) (lf 11745222795)) (node (lf 7583703087) (lf 7084261372214724771856) (lf 7583703087) (lf 7583703087)) (node (lf 1679561) (lf 7527136368864564609070) (lf 1679561) (lf 1679561)) (node (lf 7584210991) (lf 1098953083654111240) (lf 7584210991) (lf 7584210991))) (node (node (lf 10256777031044682629126) (lf 107212584943640) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1107989974287171734) (lf 6420178589958019465240) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 53332287348821) (lf 8855446071655795523656) (lf 53332287348821) (lf 53332287348821)) (node (lf 7852597305) (lf 140747018207246) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 10000375941) (lf 3227943) (lf 127556503011396) (lf 10000375941)) (node (lf 352291) (lf 1080971124227833896) (lf 352291) (lf 352291)) (node (lf 140750441922748) (lf 7379508363183486566428) (lf 140750441922748) (lf 140750441922748)) (node (lf 193520556818524) (lf 12349300792) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 1006739467) (lf 3473751) (lf 1098986069003108400) (lf 1006739467)) (node (lf 128104447385737) (lf 112163272949836) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107668906181) (lf 8265060166213724373022) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040911015) (lf 140753998405750) (lf 16040911015) (lf 16040911015))) (node (node (lf 79724190736521) (lf 878288798419763216) (lf 79724190736521) (lf 79724190736521)) (node (lf 1466419) (lf 6641611572038928285712) (lf 1466419) (lf 1466419)) (node (lf 15101141137) (lf 1080959575597416494) (lf 15101141137) (lf 15101141137)) (node (lf 62129722695729) (lf 8707836055084459556872) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 7895918115861830975622) (lf 783712101566103580) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953526441) (lf 8855193843688383250456) (lf 12953526441) (lf 12953526441)) (node (lf 6510288969) (lf 747682759421771784) (lf 6510288969) (lf 6510288969)) (node (lf 210014640652350) (lf 738671705970737172) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 4764917767) (lf 3309875) (lf 17181638744) (lf 4764917767)) (node (lf 1026913085091496068) (lf 1080959575597105187) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 97926681079912863791333380) (lf 8855337961075482624028) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876131) (lf 882795697320525860) (lf 1876131) (lf 1876131))) (node (node (lf 5167489029) (lf 3539297) (lf 1108013059601662000) (lf 5167489029)) (node (lf 3288686605) (lf 1080981565829988387) (lf 3288686605) (lf 3288686605)) (node (lf 1663115) (lf 810740297540993064) (lf 1663115) (lf 1663115)) (node (lf 1080992019110461640) (lf 675614714117668872) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 46731190509587) (lf 918841536031588368) (lf 46731190509587) (lf 46731190509587)) (node (lf 64324987297813) (lf 7527136352371890192400) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762089264516544363790356) (lf 7896125296833490157620) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7986913395) (lf 129751768203276) (lf 7986913395) (lf 7986913395))) (node (node (lf 10330573028832560971784) (lf 963859940924637212) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1564861) (lf 7379562404179991855128) (lf 1564861) (lf 1564861)) (node (lf 761939) (lf 828747552983023628) (lf 761939) (lf 761939)) (node (lf 3350935) (lf 127553416003606) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138821) (lf 3162391) (lf 101166210285606) (lf 1138821)) (node (lf 1286299) (lf 89620801552414) (lf 1286299) (lf 1286299)) (node (lf 1581245) (lf 8855446045267516456984) (lf 1581245) (lf 1581245)) (node (lf 6510321741) (lf 1071941932995690510) (lf 6510321741) (lf 6510321741))) (node (node (lf 40134926082057) (lf 3293509) (lf 8707691955289546227748) (lf 40134926082057)) (node (lf 22542605918217) (lf 900825489529700416) (lf 22542605918217) (lf 22542605918217)) (node (lf 1646665) (lf 6641611579735509680158) (lf 1646665) (lf 1646665)) (node (lf 6778560549) (lf 118757658394672) (lf 6778560549) (lf 6778560549))) (node (node (lf 25840603750407) (lf 3506545) (lf 1153051260133146692) (lf 25840603750407)) (node (lf 96218744414351) (lf 6420169578360718196752) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854107422429315212) (lf 1080956277062533160) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13429734148749317144652) (lf 1153011673687425032) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 810733705035423890) (lf 810737553325326360) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12819308711) (lf 5829873772398985314328) (lf 12819308711) (lf 12819308711)) (node (lf 135804116164807) (lf 1080969471202066496) (lf 135804116164807) (lf 135804116164807)) (node (lf 974951) (lf 9529851918) (lf 974951) (lf 974951)))) (node (node (node (lf 1409359877) (lf 3408159) (lf 16509747248) (lf 1409359877)) (node (lf 8117414155484147122316) (lf 900812295390167080) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819226783) (lf 7895963154052764991516) (lf 12819226783) (lf 12819226783)) (node (lf 6376054815) (lf 85222217875478) (lf 6376054815) (lf 6376054815))) (node (node (lf 110512261111941) (lf 3457357) (lf 8560262118987189125158) (lf 110512261111941)) (node (lf 57728185999369) (lf 1080969471201927232) (lf 57728185999369) (lf 57728185999369)) (node (lf 13490512069) (lf 7527136360068471586846) (lf 13490512069) (lf 13490512069)) (node (lf 7986864231) (lf 972886381565771846) (lf 7986864231) (lf 7986864231))) (node (node (lf 11745353871) (lf 3441023) (lf 1153056760107286632) (lf 11745353871)) (node (lf 62126769446959) (lf 7895918111459421437968) (lf 62126769446959) (lf 62126769446959)) (node (lf 1843401) (lf 8855301942174068244526) (lf 1843401) (lf 1843401)) (node (lf 16175194347) (lf 7305739390291907379208) (lf 16175194347) (lf 16175194347))) (node (node (lf 87421443301511) (lf 1008889885857701912) (lf 87421443301511) (lf 87421443301511)) (node (lf 35737953542169) (lf 7526983234382605828120) (lf 35737953542169) (lf 35737953542169)) (node (lf 53332287348809) (lf 8265105227498765598796) (lf 53332287348809) (lf 53332287348809)) (node (lf 1693418338862825528) (lf 675621311187435540) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 13221666949) (lf 3375401) (lf 17181474884) (lf 13221666949)) (node (lf 1400995) (lf 864786796906020910) (lf 1400995) (lf 1400995)) (node (lf 581699) (lf 8264952078723155656732) (lf 581699) (lf 581699)) (node (lf 17248821471) (lf 13288824902) (lf 17248821471) (lf 17248821471))) (node (node (lf 11476787339) (lf 3391835) (lf 1044943972181000240) (lf 11476787339)) (node (lf 1044928033423917192) (lf 1008918477656555596) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14564270217) (lf 1080950779504394270) (lf 14564270217) (lf 14564270217)) (node (lf 1908841) (lf 9002641686692668473352) (lf 1908841) (lf 1908841))) (node (node (lf 79724123619464) (lf 783705504496336912) (lf 79724123619464) (lf 79724123619464)) (node (lf 12148170899) (lf 783705505637187600) (lf 12148170899) (lf 12148170899)) (node (lf 1728595) (lf 7379562419573154644020) (lf 1728595) (lf 1728595)) (node (lf 1657386792662138928) (lf 78074720927756) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 48929945346069) (lf 864776894858919964) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115288703129) (lf 7527055291976643887128) (lf 106115288703129) (lf 106115288703129)) (node (lf 103971162662587912732344344) (lf 891797947497889800) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 17248952513) (lf 1044916484390125588) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 11208302727) (lf 3522869) (lf 17181769832) (lf 11208302727)) (node (lf 10846892702916925472774) (lf 864790095440904244) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 918844288368394372) (lf 8855355975473992138780) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1892515) (lf 1071946881670430756) (lf 1892515) (lf 1892515))) (node (node (lf 86321394720901) (lf 3309923) (lf 1099009158747635760) (lf 86321394720901)) (node (lf 7315267597) (lf 1080987063388209219) (lf 7315267597) (lf 7315267597)) (node (lf 12249124504285601153092) (lf 7527136365566029725736) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1080992019110232232) (lf 9127198728) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 46732801155093) (lf 963849490866135056) (lf 46732801155093) (lf 46732801155093)) (node (lf 93091568025196665124454420) (lf 8855301925681393827856) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 102762974726248130400518164) (lf 1008905279020630068) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16443662547) (lf 738667307924226060) (lf 16443662547) (lf 16443662547))) (node (node (lf 101715094462601) (lf 1008913529384468508) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564851) (lf 8265006119719660945432) (lf 1564851) (lf 1564851)) (node (lf 778315) (lf 1044920335097200652) (lf 778315) (lf 778315)) (node (lf 3547567) (lf 972859988790083606) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138823) (lf 3375385) (lf 130853024677926) (lf 1138823)) (node (lf 1286173) (lf 963859941058854942) (lf 1286173) (lf 1286173)) (node (lf 1564735) (lf 7084261378811794538524) (lf 1564735) (lf 1564735)) (node (lf 6241755165) (lf 738675560972320788) (lf 6241755165) (lf 6241755165))) (node (node (lf 79791760605869319544422404) (lf 3227975) (lf 8707755005684329529380) (lf 79791760605869319544422404)) (node (lf 57727649128487) (lf 918839882200670272) (lf 57727649128487) (lf 57727649128487)) (node (lf 57730333745223) (lf 783713202218582046) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638241445) (lf 882806692436803640) (lf 15638241445) (lf 15638241445))) (node (node (lf 9731956875) (lf 3375481) (lf 1153049061244076102) (lf 9731956875)) (node (lf 1071961176664260774) (lf 7526974222785304559632) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1827015) (lf 7084360467899201519662) (lf 1827015) (lf 1827015)) (node (lf 16175177933) (lf 1153012773199069192) (lf 16175177933) (lf 16175177933))) (node (node (lf 1237015) (lf 900803493190197272) (lf 1237015) (lf 1237015)) (node (lf 16577405079) (lf 7084252369413516525592) (lf 16577405079) (lf 16577405079)) (node (lf 135804116066455) (lf 918844280784126024) (lf 135804116066455) (lf 135804116066455)) (node (lf 135805928259798) (lf 127552879132686) (lf 135805928259798) (lf 135805928259798)))) (node (node (node (lf 4630618117) (lf 3522847) (lf 118759604551736) (lf 4630618117)) (node (lf 10551960982613777399822) (lf 92369916166184) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1441187619047702584) (lf 7084333436405832597532) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101321375) (lf 972862741730230294) (lf 15101321375) (lf 15101321375))) (node (node (lf 110512261243017) (lf 3391829) (lf 1044936275599491120) (lf 110512261243017)) (node (lf 101716168335525) (lf 109964249694280) (lf 101716168335525) (lf 101716168335525)) (node (lf 15638012103) (lf 8855301933377975222302) (lf 15638012103) (lf 15638012103)) (node (lf 7986798631) (lf 1107994370387132486) (lf 7986798631) (lf 7986798631))) (node (node (lf 26939175854093) (lf 734170311808974864) (lf 26939175854093) (lf 26939175854093)) (node (lf 7583703081) (lf 6641584550441164013584) (lf 7583703081) (lf 7583703081)) (node (lf 1843345) (lf 8265042160611307880494) (lf 1843345) (lf 1843345)) (node (lf 16175194287) (lf 8560172030501967134728) (lf 16175194287) (lf 16175194287))) (node (node (lf 118207768879239) (lf 1080971123154092056) (lf 118207768879239) (lf 118207768879239)) (node (lf 3825639449) (lf 8855148807692109463576) (lf 3825639449) (lf 3825639449)) (node (lf 48934106505241) (lf 1080981565829988436) (lf 48934106505241) (lf 48934106505241)) (node (lf 17248985325) (lf 101165002326036) (lf 17248985325) (lf 17248985325)))) (node (node (node (lf 1006706695) (lf 3457325) (lf 134153707094086) (lf 1006706695)) (node (lf 55528894308389) (lf 95668451049518) (lf 55528894308389) (lf 55528894308389)) (node (lf 1630403) (lf 864776895999770652) (lf 1630403) (lf 1630403)) (node (lf 1153045214564942040) (lf 15838961772) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 1946263563) (lf 3539291) (lf 140750776483888) (lf 1946263563)) (node (lf 1400875) (lf 117653516222499) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 6641611585233067819048) (lf 1663051) (lf 1663051)) (node (lf 7584161833) (lf 639585917098639368) (lf 7584161833) (lf 7584161833))) (node (node (lf 10134659219) (lf 864780748316999696) (lf 10134659219) (lf 10134659219)) (node (lf 1482805) (lf 7084360451406527102992) (lf 1482805) (lf 1482805)) (node (lf 16309215443) (lf 8265006135112823734324) (lf 16309215443) (lf 16309215443)) (node (lf 16175194349) (lf 90169349013516) (lf 16175194349) (lf 16175194349))) (node (node (lf 31337759285257) (lf 900827138327379996) (lf 31337759285257) (lf 31337759285257)) (node (lf 516157) (lf 8855220865286147522584) (lf 516157) (lf 516157)) (node (lf 123709622395033) (lf 140747891343368) (lf 123709622395033) (lf 123709622395033)) (node (lf 3162371) (lf 8781478922788425629716) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355835527) (lf 3506491) (lf 17181818990) (lf 13355835527)) (node (lf 10847144907794593103878) (lf 900827139937992756) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1630279) (lf 8265105201110486532124) (lf 1630279) (lf 1630279)) (node (lf 1990851) (lf 828753601303609382) (lf 1990851) (lf 1990851))) (node (node (lf 7526974222789667537028) (lf 3309929) (lf 8560172056890246201400) (lf 7526974222789667537028)) (node (lf 11068532859376584917004) (lf 6198790635077291409424) (lf 11068532859376584917004) (lf 11068532859376584917004)) (node (lf 100344827939107644646129676) (lf 8855301938875533361192) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040960235) (lf 118756383326216) (lf 16040960235) (lf 16040960235))) (node (node (lf 46732801122309) (lf 1008885487811190800) (lf 46732801122309) (lf 46732801122309)) (node (lf 134702591025317) (lf 8265042144118633463824) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426915254295) (lf 8855446060660679245876) (lf 65426915254295) (lf 65426915254295)) (node (lf 2007157) (lf 972854491231944716) (lf 2007157) (lf 2007157))) (node (node (lf 119307280490633) (lf 756694358199435294) (lf 119307280490633) (lf 119307280490633)) (node (lf 1466523) (lf 7896107267041817853976) (lf 1466523) (lf 1466523)) (node (lf 1810643) (lf 140747891376140) (lf 1810643) (lf 1810643)) (node (lf 3326217) (lf 91270471270436) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1204363) (lf 3522841) (lf 12348489776) (lf 1204363)) (node (lf 10478164998020038606860) (lf 1008913529518686238) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4228243487) (lf 7895918118056491204636) (lf 4228243487) (lf 4228243487)) (node (lf 1810637) (lf 882790749048438804) (lf 1810637) (lf 1810637))) (node (node (lf 92918464454791) (lf 3408201) (lf 1153040262869221412) (lf 92918464454791)) (node (lf 26940786647049) (lf 963875884313002048) (lf 26940786647049) (lf 26940786647049)) (node (lf 48933166948361) (lf 7084360459103108497438) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443547845) (lf 891820483057057819) (lf 16443547845) (lf 16443547845))) (node (node (lf 10671497359) (lf 3506553) (lf 8707908156658962727000) (lf 10671497359)) (node (lf 8781505959233624260750) (lf 8855139796094808195088) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1958031) (lf 7896017207143898185774) (lf 1958031) (lf 1958031)) (node (lf 7584211051) (lf 972852292208689160) (lf 7584211051) (lf 7584211051))) (node (node (lf 47830836371475) (lf 918817891968114712) (lf 47830836371475) (lf 47830836371475)) (node (lf 855785096216887446) (lf 7895909108658213191704) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 9076770979996205891734) (lf 963880277192114248) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986815065) (lf 17181032462) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 9463472261) (lf 3309861) (lf 135252279214136) (lf 9463472261)) (node (lf 999903581552459918) (lf 1008898686447255592) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 141300197728441) (lf 7895990175650529263644) (lf 141300197728441) (lf 141300197728441)) (node (lf 1843297) (lf 11007123492) (lf 1843297) (lf 1843297))) (node (node (lf 7379454317793297612932) (lf 3539285) (lf 891820483057057840) (lf 7379454317793297612932)) (node (lf 128105521160359) (lf 1008916280780783688) (lf 128105521160359) (lf 128105521160359)) (node (lf 128106595147913) (lf 8265042151815214858270) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257863) (lf 1071984265065775208) (lf 15638257863) (lf 15638257863))) (node (node (lf 1224988445433233416) (lf 702640711203520528) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 35737416572945) (lf 756683907872915472) (lf 35737416572945) (lf 35737416572945)) (node (lf 13758963857) (lf 8265060175009817395246) (lf 13758963857) (lf 13758963857)) (node (lf 1974385) (lf 8707754990291166740488) (lf 1974385) (lf 1974385))) (node (node (lf 14429642899) (lf 756690501989851164) (lf 14429642899) (lf 14429642899)) (node (lf 3825541145) (lf 7527028270378879615000) (lf 3825541145) (lf 3825541145)) (node (lf 53332287332377) (lf 698136016694919176) (lf 53332287332377) (lf 53332287332377)) (node (lf 140753864720572) (lf 129752305074196) (lf 140753864720572) (lf 140753864720572)))) (node (node (node (lf 1543626759) (lf 3408175) (lf 129756868477016) (lf 1543626759)) (node (lf 88255274414891845003001860) (lf 1008901980485435427) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 46734412161093) (lf 7527172387765978988572) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892581) (lf 2097307) (lf 1892581) (lf 1892581))) (node (node (lf 42333143965709) (lf 3440993) (lf 1098997064119550000) (lf 42333143965709)) (node (lf 11745452171) (lf 123158389325908) (lf 11745452171) (lf 11745452171)) (node (lf 1679563) (lf 8264925063722461151272) (lf 1679563) (lf 1679563)) (node (lf 132506789404873) (lf 666607514862911496) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7748434236364146507923) (lf 900799095143686160) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64324987412517) (lf 7896017190651223769104) (lf 64324987412517) (lf 64324987412517)) (node (lf 48933972254741) (lf 7896107282434980642868) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303419347177) (lf 107761535320076) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10330428896601853558792) (lf 85767544397852) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 516139) (lf 810731501447970840) (lf 516139) (lf 516139)) (node (lf 119311374549144) (lf 10403020812) (lf 119311374549144) (lf 119311374549144)) (node (lf 3227907) (lf 101165136543766) (lf 3227907) (lf 3227907)))) (node (node (node (lf 7305658333200028598407) (lf 3408193) (lf 7305658340891777351716) (lf 7305658333200028598407)) (node (lf 11342766215) (lf 98961684193332) (lf 11342766215) (lf 11342766215)) (node (lf 98531217821732469624815622) (lf 6641584558137745408030) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315726437) (lf 1044926383417786406) (lf 7315726437) (lf 7315726437))) (node (node (lf 918820095555379332) (lf 3244399) (lf 7969885260326791331908) (lf 918820095555379332)) (node (lf 1433647) (lf 7379382255796850196496) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 8265042157312772997160) (lf 112713566560397) (lf 112713566560397)) (node (lf 1071986469458493610) (lf 135249057988616) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 99516071190675) (lf 734172511369134104) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857885867424759972) (lf 8265060158517142978576) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038939215151126) (lf 8265042170506912530496) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852564533) (lf 8707691942095406694412) (lf 7852564533) (lf 7852564533))) (node (node (lf 972861642219094152) (lf 864780749256523806) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362575925) (lf 7896125281440327368728) (lf 4362575925) (lf 4362575925)) (node (lf 1827019) (lf 738675560569667598) (lf 1827019) (lf 1827019)) (node (lf 3375377) (lf 108862657576996) (lf 3375377) (lf 3375377)))))) (node (node (node (node (node (lf 548883) (lf 3178773) (lf 135250937036836) (lf 548883)) (node (lf 237595) (lf 900827138461597726) (lf 237595) (lf 237595)) (node (lf 499741) (lf 1080947480969510936) (lf 499741) (lf 499741)) (node (lf 999920077649821850) (lf 891797947900542990) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 22541666230281) (lf 3547567) (lf 1044925280483147812) (lf 22541666230281)) (node (lf 1384489) (lf 1080962877555081268) (lf 1384489) (lf 1384489)) (node (lf 15503909063) (lf 7895963155152276619294) (lf 15503909063) (lf 15503909063)) (node (lf 7315693605) (lf 101165472088112) (lf 7315693605) (lf 7315693605))) (node (node (lf 25839664226311) (lf 3408241) (lf 1153040265016705092) (lf 25839664226311)) (node (lf 91276186993368266130636814) (lf 8855121781696298680336) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 15906480269) (lf 8855355982071061905448) (lf 15906480269) (lf 15906480269)) (node (lf 7584194661) (lf 7969732104954111623176) (lf 7584194661) (lf 7584194661))) (node (node (lf 99516339626117) (lf 878294296514854936) (lf 99516339626117) (lf 99516339626117)) (node (lf 12416606375) (lf 8265105194513416765456) (lf 12416606375) (lf 12416606375)) (node (lf 122610110881943) (lf 8855355995265201438784) (lf 122610110881943) (lf 122610110881943)) (node (lf 134706416615604) (lf 81373390077966) (lf 134706416615604) (lf 134706416615604)))) (node (node (node (lf 7158066364012550996100) (lf 3490077) (lf 15838576688) (lf 7158066364012550996100)) (node (lf 990878240020267148) (lf 810740302842593320) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953575583) (lf 7379454319987958022172) (lf 12953575583) (lf 12953575583)) (node (lf 794719) (lf 10403102742) (lf 794719) (lf 794719))) (node (node (lf 84122371432581) (lf 3375437) (lf 140748628820006) (lf 84122371432581)) (node (lf 31339370061833) (lf 1008913531800387648) (lf 31339370061833) (lf 31339370061833)) (node (lf 99135754527523827993837576) (lf 8264952079822667284510) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7986815079) (lf 1071964473856475204) (lf 7986815079) (lf 7986815079))) (node (node (lf 96217938911367) (lf 3359103) (lf 1153055659521900632) (lf 96217938911367)) (node (lf 35737416622121) (lf 7379409277394614468624) (lf 35737416622121) (lf 35737416622121)) (node (lf 1843405) (lf 864786791604420654) (lf 1843405) (lf 1843405)) (node (lf 7449960495) (lf 1107960283043069960) (lf 7449960495) (lf 7449960495))) (node (node (lf 87421443301523) (lf 963853888912908312) (lf 87421443301523) (lf 87421443301523)) (node (lf 1107989973884518550) (lf 6641539518842936737816) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 48934106603593) (lf 963882476215369804) (lf 48934106603593) (lf 48934106603593)) (node (lf 7852466233) (lf 8707754993589701623822) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 11074117765) (lf 3260711) (lf 129755526299716) (lf 11074117765)) (node (lf 417827) (lf 810743593928343587) (lf 417827) (lf 417827)) (node (lf 140750441922744) (lf 7527082315773431414812) (lf 140750441922744) (lf 140750441922744)) (node (lf 193520556818520) (lf 13153894427) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 9597722763) (lf 3490135) (lf 1107993268392067120) (lf 9597722763)) (node (lf 128105521160329) (lf 963882476215304227) (lf 128105521160329) (lf 128105521160329)) (node (lf 119310502109321) (lf 8855355976573503766558) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577781959) (lf 76974940848136) (lf 16577781959) (lf 16577781959))) (node (node (lf 9731956877) (lf 756694357259911184) (lf 9731956877) (lf 9731956877)) (node (lf 3557187603) (lf 7084333429808762830864) (lf 3557187603) (lf 3557187603)) (node (lf 16174882961) (lf 8265105211006091182126) (lf 16174882961) (lf 16174882961)) (node (lf 1657386792662171752) (lf 1153040260990173192) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1253401) (lf 810737553593761820) (lf 1253401) (lf 1253401)) (node (lf 12953526425) (lf 6641611576436974796824) (lf 12953526425) (lf 12953526425)) (node (lf 53332287234073) (lf 85221278351368) (lf 53332287234073) (lf 53332287234073)) (node (lf 210014640521278) (lf 9002749779680795328532) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 4765048839) (lf 3375413) (lf 130857453863016) (lf 4765048839)) (node (lf 8412526037914533249156) (lf 1080959579020197934) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681115941660810297348) (lf 918820091528314908) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925351) (lf 891802896575283236) (lf 1925351) (lf 1925351))) (node (node (lf 5167620109) (lf 3162467) (lf 140753058463792) (lf 5167620109)) (node (lf 7315218469) (lf 1080981565829988419) (lf 7315218469) (lf 7315218469)) (node (lf 15772246155) (lf 8264952085320225423400) (lf 15772246155) (lf 15772246155)) (node (lf 1080992019110461608) (lf 1153003977105915912) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 46732801122323) (lf 89619862028304) (lf 46732801122323) (lf 46732801122323)) (node (lf 93089501971846011145191444) (lf 864770298930003984) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 102762974726248130400632852) (lf 8265060178308352278580) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986896947) (lf 134149814779916) (lf 7986896947) (lf 7986896947))) (node (node (lf 84122774184073) (lf 963856087936163868) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548467) (lf 7527136356769936703512) (lf 1548467) (lf 1548467)) (node (lf 761931) (lf 882790748511567884) (lf 761931) (lf 761931)) (node (lf 3449251) (lf 134150485868566) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204357) (lf 3211543) (lf 107763280150566) (lf 1204357)) (node (lf 1302683) (lf 86867056287774) (lf 1302683) (lf 1302683)) (node (lf 12685058205) (lf 6198817663272125448220) (lf 12685058205) (lf 12685058205)) (node (lf 6510321693) (lf 1098963530759962638) (lf 6510321693) (lf 6510321693))) (node (node (lf 79790579942186610048679940) (lf 3342661) (lf 1153022670682914852) (lf 79790579942186610048679940)) (node (lf 57727112241189) (lf 900825483422752832) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933166964805) (lf 7084333437505344225310) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906709733) (lf 127553751547952) (lf 15906709733) (lf 15906709733))) (node (node (lf 9961448974183116652550) (lf 3539313) (lf 8560262136579375169606) (lf 9961448974183116652550)) (node (lf 131403384971407) (lf 6641530507245635469328) (lf 131403384971407) (lf 131403384971407)) (node (lf 1663175) (lf 8265105207707556298792) (lf 1663175) (lf 1663175)) (node (lf 16175177963) (lf 747672308155727880) (lf 16175177963) (lf 16175177963))) (node (node (lf 810731505810817156) (lf 864780748853870616) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16577454265) (lf 6198808653873847435288) (lf 16577454265) (lf 16577454265)) (node (lf 118211661586583) (lf 8265105220901695832128) (lf 118211661586583) (lf 118211661586583)) (node (lf 974935) (lf 101164599672846) (lf 974935) (lf 974935)))) (node (node (node (lf 2483101701) (lf 3440927) (lf 2097200) (lf 2483101701)) (node (lf 1302559) (lf 900827139132686376) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 8264898035527627112476) (lf 1581121) (lf 1581121)) (node (lf 778271) (lf 828744798566572054) (lf 778271) (lf 778271))) (node (node (lf 92919001391241) (lf 3490125) (lf 1153049059096592422) (lf 92919001391241)) (node (lf 89464347826477860678582308) (lf 918844280247222339) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 119310502125765) (lf 864777995511398430) (lf 119310502125765) (lf 119310502125765)) (node (lf 7449927751) (lf 1044943975603830854) (lf 7449927751) (lf 7449927751))) (node (node (lf 6420178585566483398790) (lf 3473791) (lf 1153056760912593012) (lf 6420178585566483398790)) (node (lf 62125695688721) (lf 8264852992934283558928) (lf 62125695688721) (lf 62125695688721)) (node (lf 1974473) (lf 7527172397661583638574) (lf 1974473) (lf 1974473)) (node (lf 132507192090799) (lf 8560117987306438590472) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10671562903) (lf 1008913529116033048) (lf 10671562903) (lf 10671562903)) (node (lf 4362543157) (lf 711652309645639704) (lf 4362543157) (lf 4362543157)) (node (lf 6510288983) (lf 8855401037858544992332) (lf 6510288983) (lf 6510288983)) (node (lf 1693418338862694456) (lf 1153003977911222292) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 13221798021) (lf 3457321) (lf 118760544075846) (lf 13221798021)) (node (lf 1466531) (lf 900815587817930787) (lf 1466531) (lf 1466531)) (node (lf 614467) (lf 8855247889082935050268) (lf 614467) (lf 614467)) (node (lf 15101305049) (lf 14496235547) (lf 15101305049) (lf 15101305049))) (node (node (lf 7453250302387237781643) (lf 3440987) (lf 1062958370958917680) (lf 7453250302387237781643)) (node (lf 8560118005452542083208) (lf 1008918473160097859) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15638012041) (lf 8265105202209998159902) (lf 15638012041) (lf 15638012041)) (node (lf 7584161895) (lf 1152998479547695112) (lf 7584161895) (lf 7584161895))) (node (node (lf 1204243) (lf 878297594512916496) (lf 1204243) (lf 1204243)) (node (lf 16308936883) (lf 7895990169053459496976) (lf 16308936883) (lf 16308936883)) (node (lf 5839167571) (lf 7527136372163099492404) (lf 5839167571) (lf 5839167571)) (node (lf 1657386792527921200) (lf 81373255860236) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 31337759301641) (lf 878307490923020316) (lf 31337759301641) (lf 31337759301641)) (node (lf 101716973658265) (lf 783709903683698712) (lf 101716973658265) (lf 101716973658265)) (node (lf 123709622509769) (lf 1071941932593037320) (lf 123709622509769) (lf 123709622509769)) (node (lf 17248821441) (lf 1062930883168043028) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13355786375) (lf 3359035) (lf 135255768875116) (lf 13355786375)) (node (lf 10847144907794660253730) (lf 864790088998453300) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 8412634141899923931268) (lf 963856087936303132) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990891) (lf 1098968479434702884) (lf 1990891) (lf 1990891))) (node (node (lf 112710479126669) (lf 3342691) (lf 140753461166128) (lf 112710479126669)) (node (lf 7315169293) (lf 1080987068958376032) (lf 7315169293) (lf 7315169293)) (node (lf 12249052438445024641036) (lf 864783493069537320) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1080992018976014504) (lf 101164197019656) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 29139004465157) (lf 963877532305375248) (lf 29139004465157) (lf 29139004465157)) (node (lf 93091568025198314593222676) (lf 7527172381168909221904) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1761367) (lf 1080962874132299828) (lf 1761367) (lf 1761367)) (node (lf 16443662515) (lf 6789140486433576091660) (lf 16443662515) (lf 16443662515))) (node (node (lf 119307280507017) (lf 1080953531236483100) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564843) (lf 8855301930079440338968) (lf 1564843) (lf 1564843)) (node (lf 680011) (lf 1071941932861472780) (lf 680011) (lf 680011)) (node (lf 3178761) (lf 140747555078166) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204359) (lf 3408153) (lf 134151559610406) (lf 1204359)) (node (lf 10478020865789331144716) (lf 963857187447791646) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362592303) (lf 7379409283991684235292) (lf 4362592303) (lf 4362592303)) (node (lf 15101305037) (lf 747682760227078164) (lf 15101305037) (lf 15101305037))) (node (node (lf 79791760605869320014209030) (lf 3293511) (lf 8781541981979301953572) (lf 79791760605869320014209030)) (node (lf 31338833174537) (lf 105564055699520) (lf 31338833174537) (lf 31338833174537)) (node (lf 48933166964745) (lf 7895990176750040891422) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443613413) (lf 891813891691561016) (lf 16443613413) (lf 16443613413))) (node (node (lf 87420906365063) (lf 3408249) (lf 9003074066341757288518) (lf 87420906365063)) (node (lf 1071952929991475342) (lf 702640712344371216) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1958087) (lf 7379508373079091216430) (lf 1958087) (lf 1958087)) (node (lf 15906676941) (lf 828737101985349640) (lf 15906676941) (lf 15906676941))) (node (node (lf 17044108140563) (lf 900827138058944536) (lf 17044108140563) (lf 17044108140563)) (node (lf 16577355943) (lf 7379400274593406222360) (lf 16577355943) (lf 16577355943)) (node (lf 9076798002144061571270) (lf 7896125307828606435400) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986913385) (lf 129751902421006) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 2483200005) (lf 3178789) (lf 127555697705016) (lf 2483200005)) (node (lf 855771350710796430) (lf 92364614426664) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1441187619047702576) (lf 7379481341585722294300) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1827031) (lf 1044920335768289302) (lf 1827031) (lf 1827031))) (node (node (lf 6198790635083801870468) (lf 3424597) (lf 1062950674377408560) (lf 6198790635083801870468)) (node (lf 92919941079177) (lf 963880277192015939) (lf 92919941079177) (lf 92919941079177)) (node (lf 13490512009) (lf 7527172388865490616350) (lf 13490512009) (lf 13490512009)) (node (lf 6912794663) (lf 140750777180230) (lf 6912794663) (lf 6912794663))) (node (node (lf 26939175854089) (lf 684626312694005776) (lf 26939175854089) (lf 26939175854089)) (node (lf 4362477585) (lf 7084306408210998558736) (lf 4362477585) (lf 4362477585)) (node (lf 1974417) (lf 8855337970971087274030) (lf 1974417) (lf 1974417)) (node (lf 16040943791) (lf 1153029265873731592) (lf 16040943791) (lf 16040943791))) (node (node (lf 14429659287) (lf 734173611149213724) (lf 14429659287) (lf 14429659287)) (node (lf 35737953443865) (lf 6641584554839210524696) (lf 35737953443865) (lf 35737953443865)) (node (lf 5973401625) (lf 1080987063388209236) (lf 5973401625) (lf 5973401625)) (node (lf 17248919741) (lf 107762072190996) (lf 17248919741) (lf 17248919741)))) (node (node (node (lf 1543577607) (lf 3506477) (lf 135253218738246) (lf 1543577607)) (node (lf 3557072901) (lf 95663149309998) (lf 3557072901) (lf 3557072901)) (node (lf 1663171) (lf 7896071240443822080028) (lf 1663171) (lf 1663171)) (node (lf 876645) (lf 15973179502) (lf 876645) (lf 876645))) (node (node (lf 1140957189) (lf 3318163) (lf 1044953867785797680) (lf 1140957189)) (node (lf 385067) (lf 117653516222531) (lf 385067) (lf 385067)) (node (lf 7181279307) (lf 7084333443002902364200) (lf 7181279307) (lf 7181279307)) (node (lf 62129453998121) (lf 7305550239107557474312) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 12013707411) (lf 864770297789153296) (lf 12013707411) (lf 12013707411)) (node (lf 31339638579237) (lf 7379508356586416799760) (lf 31339638579237) (lf 31339638579237)) (node (lf 14430134419) (lf 8855301945472603127860) (lf 14430134419) (lf 14430134419)) (node (lf 141303419363561) (lf 91268860657676) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 48929945329673) (lf 918823944650850332) (lf 48929945329673) (lf 48929945329673)) (node (lf 499763) (lf 7084360455804573614104) (lf 499763) (lf 499763)) (node (lf 123159866687688) (lf 698136016963354636) (lf 123159866687688) (lf 123159866687688)) (node (lf 3187075) (lf 8707754996888236507156) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208417415) (lf 3522875) (lf 135256305746036) (lf 11208417415)) (node (lf 11745435815) (lf 918833285130780707) (lf 11745435815) (lf 11745435815)) (node (lf 47833655336967) (lf 8855401011470265925660) (lf 47833655336967) (lf 47833655336967)) (node (lf 1990819) (lf 882796796832153638) (lf 1990819) (lf 1990819))) (node (node (lf 918813498284261508) (lf 3342697) (lf 1153029269094957112) (lf 918813498284261508)) (node (lf 11068532865974057385996) (lf 6420151563962208682000) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 12249124504285601103884) (lf 7527172394363048755240) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 15906726059) (lf 127552476479496) (lf 15906726059) (lf 15906726059))) (node (node (lf 83417800140907063963435012) (lf 1008913528579162128) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 134702591025301) (lf 8855337954478412857360) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426780905495) (lf 7527172407557188288576) (lf 65426780905495) (lf 65426780905495)) (node (lf 7852679221) (lf 1062926485121531916) (lf 7852679221) (lf 7852679221))) (node (node (lf 119309428007061) (lf 878294296917508126) (lf 119309428007061) (lf 119309428007061)) (node (lf 1400987) (lf 8265042148516679974936) (lf 1400987) (lf 1400987)) (node (lf 1810635) (lf 698139315632504846) (lf 1810635) (lf 1810635)) (node (lf 3162383) (lf 11006246948) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1335435) (lf 3375389) (lf 13153894448) (lf 1335435)) (node (lf 85837127663780156267462668) (lf 1080950779503992862) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516143) (lf 8264852999531353325596) (lf 516143) (lf 516143)) (node (lf 14832738461) (lf 891797948303196180) (lf 14832738461) (lf 14832738461))) (node (node (lf 110510650499207) (lf 3424585) (lf 1153049058962374692) (lf 110510650499207)) (node (lf 57727649128485) (lf 963875879145463872) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729259970569) (lf 7379508364282998194206) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547813) (lf 891820488761327684) (lf 16443547813) (lf 16443547813))) (node (node (lf 11745239183) (lf 3539321) (lf 8781695132953935151192) (lf 11745239183)) (node (lf 3288719401) (lf 6198817656675055681552) (lf 3288719401) (lf 3288719401)) (node (lf 16040681615) (lf 8264952088618760306734) (lf 16040681615) (lf 16040681615)) (node (lf 62129856929839) (lf 1044909887320358920) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 47830836371463) (lf 918841536568459288) (lf 47830836371463) (lf 47830836371463)) (node (lf 1107989974287270054) (lf 8264843990133075312664) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 9076798002144061472918) (lf 1008916274136907848) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986815033) (lf 7305649321597894688782) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 10000343173) (lf 3326245) (lf 17181376568) (lf 10000343173)) (node (lf 8191210140077751713934) (lf 1008898681950724136) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115624304824) (lf 8264925057125391384604) (lf 106115624304824) (lf 106115624304824)) (node (lf 1585320401457348696) (lf 11141341222) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 7379454317793767399558) (lf 3359063) (lf 972885277557686320) (lf 7379454317793767399558)) (node (lf 128104447402121) (lf 1080973869248479299) (lf 128104447402121) (lf 128104447402121)) (node (lf 14564270277) (lf 8855337962174994251806) (lf 14564270277) (lf 14564270277)) (node (lf 15638257831) (lf 140753058881640) (lf 15638257831) (lf 15638257831))) (node (node (lf 1225005488064806924) (lf 878287698908119056) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 62126769446953) (lf 7895963147455695224848) (lf 62126769446953) (lf 62126769446953)) (node (lf 16175079629) (lf 8855355985369596788782) (lf 16175079629) (lf 16175079629)) (node (lf 62129856946281) (lf 8781541966586139164680) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10671546503) (lf 756694358065217564) (lf 10671546503) (lf 10671546503)) (node (lf 12953526453) (lf 756688305919426584) (lf 12953526453) (lf 12953526453)) (node (lf 5973385289) (lf 698139315229851656) (lf 5973385289) (lf 5973385289)) (node (lf 140753327849660) (lf 134150351650836) (lf 140753327849660) (lf 140753327849660)))) (node (node (node (lf 2617368583) (lf 3457327) (lf 130856380121176) (lf 2617368583)) (node (lf 99517145063557) (lf 1008901984982138926) (lf 99517145063557) (lf 99517145063557)) (node (lf 42336097181701) (lf 900805693018800156) (lf 42336097181701) (lf 42336097181701)) (node (lf 1925349) (lf 747687708499165220) (lf 1925349) (lf 1925349))) (node (node (lf 5167521805) (lf 3473761) (lf 1108004263508508720) (lf 5167521805)) (node (lf 15772016811) (lf 131948912214083) (lf 15772016811) (lf 15772016811)) (node (lf 15772262603) (lf 8855220874082240544808) (lf 15772262603) (lf 15772262603)) (node (lf 132506789388457) (lf 8707529810309797806088) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1220629) (lf 900827137522073616) (lf 1220629) (lf 1220629)) (node (lf 31339638464533) (lf 8264952072126085890064) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327403610133) (lf 8265042163909842763828) (lf 64327403610133) (lf 64327403610133)) (node (lf 16175177961) (lf 108861046964236) (lf 16175177961) (lf 16175177961))) (node (node (lf 10330573011789929414664) (lf 89620667334684) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 516123) (lf 7896017195049270280216) (lf 516123) (lf 516123)) (node (lf 1008925627905540248) (lf 738675560435449868) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3260675) (lf 107762206408726) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1122313) (lf 3440961) (lf 7969741127546529169444) (lf 1122313)) (node (lf 15503532199) (lf 963869282075574307) (lf 15503532199) (lf 15503532199)) (node (lf 12027736550504384708614) (lf 7084306415907579953182) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7852597349) (lf 1071947981182058534) (lf 7852597349) (lf 7852597349))) (node (node (lf 1171471) (lf 3285391) (lf 8560181070686570725444) (lf 1171471)) (node (lf 26941189316623) (lf 7526956208386795044880) (lf 26941189316623) (lf 26941189316623)) (node (lf 130305886871693) (lf 8855337967672552390696) (lf 130305886871693) (lf 130305886871693)) (node (lf 1941613) (lf 17180983304) (lf 1941613) (lf 1941613))) (node (node (lf 99516339626131) (lf 702645109250031640) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857885867424759956) (lf 8855355968876922372112) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038389123694614) (lf 8855337980866691924032) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7852433461) (lf 9002893890470824935436) (lf 7852433461) (lf 7852433461))) (node (node (lf 972878684850667668) (lf 864777994370547742) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 532541) (lf 8265060162915189489688) (lf 532541) (lf 532541)) (node (lf 1826971) (lf 747682759824424974) (lf 1826971) (lf 1826971)) (node (lf 3408145) (lf 118758262374436) (lf 3408145) (lf 3408145)))))))
set_option maxRecDepth 524288 in
private def p40933 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e1a04cc893243d025e37a87188003025c0008098a5130c04395528789621b92942c44b0062119a262c45309894a0e16f83f8a427484c44552818442064293fc03124d91ad612186b504e5131602684c4a4fb090c35b8272898b131423852198486073c90c8096a4f70bfc138527990f2226490f5277808a03f2359c44d0d6615c423e5275a35a224a2cfc59f109549ce46b88488b0f19bc39d45838b0e160c3035271a40223c2937c30104e149b622586890ab6119a2cfc879113211ea2cec59d0bf6167a935c55d08cd49a62f084810bb5458e2299162a4cf1acc2bb847c86e3011400e80c906e20fe2932c0950fe7235c3f9526383de01ac05e43a58d8e01bc24543a387460fb41d252618d221baa8fbc24123ed49561219254a4bf21143fdc9130ff5497633a866924b7162c24552598016071292bc243052e09c490b8094a4ab1aac0318272908f211c408c8ff10210e1616384d1017d0e061c283e70701494e31b84810b2d494626086930dc9493e01e80b7002a03da926d24d1f6a075c81a524d83aa076c7dc524ba496493480082a1206d493615282ad1ff1492e77b8eef05463ba2924c249008e0982923c4190c5247c2922c3bd07722f5a921c01d01d645a2920c4cd0ca92156485885490b3221c42c523f8d4209a21cdc39b072a0b2a91ec6f50e7548ee06380f2a473048c013438b871e0e2c1fc523788520e7291ac155038948ce32e92318cbe1cea8acd159061548be2dd8b9aa45b037c63548f790f223da915c155031d48a6063812ea44f18dc3035225818e03da8bdc20f22f6181a11dc63b0475488e499887787c6221c43b423d885a08f2910c79507361662115c20d045542e6109820d01e90dc61b88188a16b42e485a520f80b6483a448c425087d1f5e3f787d7112211ea90fc6b708f7113423d446b88a611aa90ec34b07f1486e12586c50cf14866139921790821fba90ac15b0b06156241cc8392427248c3f852118db609c442088f0a41f113423d8093241b224449087ee924f249c49488b2916f246c45b520b88a6131c0218470a413013423852078d721b9a902c4170865480e46d86429233100421a47e78fce2462232c44b08c948064908890a0274804901901305124002901c29f052a3fd2900cff7204a0a3c80551ff80d602e28fec6b90dc947ee72d8e510f3a394a8fcc76d0c0d47de1af8683006e097207ec155031503e607c800d01f945962159164a3e347c432151f58f1e1f0a8f9c64523e310dc2f3c8e111c6220a27bc20f047513c627885e709ed47be30585b90c7d47b62be91a9105d112630e87be83271ef43df876b0d2e19e20c6c18d001e064a223c24900821a7c1ba82c104cd030622483e5088d02fe060800b017d47ae026846c8fb7155c28c85988fb300243ed87d8a3d3032c8f3c4fb01ed47962c88606a3c719148f0c7c921cb451446c50df91ba206648d8818a16b435c85a87a121c942e685c90b30f3e437a85cc7a90f3a42e28efc69308d546de09c805b00aa46da8e2c455238947761d0834b0321476e066830d025d476634886e6a3af0d4c1fc51d586960e7a8e9c41104d147462298249009e009a404c923101123ee49088faa39f143c28ac5150b1e181a8e6ce0d0c0d472e8e388f2a3931a84027846e911b235c44651c7924620e28e2c58b0966122a8e1c15707f120fe0258379031d1f963f2883e819f084c06751bb8a32145c18c47ed906a19143f688e4905746ec41551c18e360c628dfc30d07f146f646c8644a37724a446c51b98a323a2a8dbcf8d0a32408211ec63b041e04b411e51a7841a469a8dac40b088946ce2068444a34b08348d2480b91fe202a436c7ed10d946c630c91af88221efa8d6c923111522fe49488bea357200c46d4853924a214a463c8e3118d46a63f388c2a33708348cd51a78c3e4696205822aa347187428648c99116248c46451a190d6246c411519b8c42466a8cfc88b124623ca8cec343065a2d228cdc4130455466636a8253210d465e8c8874aa32b1aec37246ef8dde1e8c3d290348ddf40dc3d3905a8ddb1bb432e86eea32740ec83087a920d1464649389291209463e1a08909810e3bb23f4c7e9121146361e8843ea3170f3489f5189874e0fcc18e518781e208aa8c2c24d049e0fe28c1c339066e2dda8c0c79b0f3240d28bfc6d50e9945f63cc879720b5208643e8803924a20823f5c7eb100545ee0ad823aa2f30dac43e8869924a21a28bbc45708b2181a4adc95f12b6009a8bac5a90a9e159a8b9c54f0af945c61a18436a2df09dc675516d8a9a181a8b5c40f030608a28b4c22b044e103c0c751678792080a8b2c20f035e08ea8b1c69d08e1458641b8841924221028afd13b087145760848f8ca2b724cc21988858fda2212473c7d711ce196a8acd1530f91455e0d98202a2ab0c2c8a9c92f10bf242c42f485b9252216a8a8c155004d453e107823ca29b08241a18419086e08d48a5c87b229324a44155147926220ce4718832a28b24a44935143887e0f9c1cf5141879644fe204843ea27b10dc89dc927125221ea89cc4170802081c190843701b6220c10e91378fd6209a89ac20701b6087409f9133904224943ff443b8cde197c209862104521f040c1878684530834114443988760f5421c5131840e183c200821a8c93082431484190465191e32485e30c8d) (q (ReplayFast.packedGroup 6 0x1bc25e80baa68718ec27b44c98086132405d53418306103c99fc61f04514cf6281846ca5e300ec978825ca4131aac14c8270a3eb1adc033830124110c4618891f4a67710ac1d052d380ca4b4a99cc3c7087d4cde1fc93358dee4c8a999c42308814cc642a8864a65f190c43888daa65b018493e830311294cae1a5837a8de31bc439553298d920a12993c2df0cf14c96181872aa64703241715321852248fa98fc42708894c762e485af18154c6e11e8bd2a6331ae434787510dcd4c5e34786e6a62b18643dc5313900644c2988c42508854c3e2e485af160545a690091f68d131a24233465791de211432b9168a61b2eec67d819b19014c2e34088eea6130bfc138530787ca0e9a3eec7dd021d484617f9210a60b1aec3755303881608a2404c809101d4c0615f806d01751fee30f82268fbb1fec3ee52ffa4ea11f2494c06f12514bf60218693254d4bd627080cea5c3399c303518988524622968c3f3074d4b1e31d8238a54749ec340803911e646b42335299a29208ca94ac05f05fe1aac138527b8d021b6a939c35910c5495e0309256a41348248fb52678d3211ba92fc0e9004d495e8fb86b705fe4822910c635229d486630d8226a423043c92f8270a41322644258270a3eb1b1414251938856461e31d914ea2d34af439551358d96122a494c6bd091524960e692a282b745dc0ad492388a648221b8c21306e12486364922091fb017c47e491b80b2495a488c2972431242e106916891ff101c89a48ef8d564842476c67d258d1b0636092e091d7172c93946ef8dde464a471c05525a1238602c927a91af019c94c48d5889a499a469c62b23e9086e103821a846308241184235841208d2468c61f230d0976120825c843b081c10e421f840e087a10bc207042d0866103821888d3112c2344233841208ca13ac24304e909b6121826c88fb113423e4271848609c2137c24304dd11fe226847e910f126c97a4835910e20d2414c88710512076443881c900b221c402487391c621ca45dc8e311c122be47188ba90f3238c457481b91c6206a3f1c8790fc51fd643c87f489b7235c26d47e191ae1f8244bc8d7112d204e46b8812915b242c45648a192162282427c90b109d20064858800913f246c44f486b923621aa3b4c9250ed121c6492887090c7249443148a9924a22a243ac92910e91f7e47f87de90c3248c43047d592421f523b4c9110ed1196e477865a919b23b432d48cb91d6196a2f8c8d50be1229646885f090eb232c2f8487391a617c2438c8cd0be1136e45284da87c721d41f1486590e60f8a431c87107c50d26432834890c321841a447df90c60d22004c7df00111f763ee80088fab1f5400447e18fc200223f1c7e3001149f60309294a4bb01e492e438583f20e1291fc06724f90e9622a83a4a43f092491f521588b248528fbc067243d0a8e15191f6a3d7114c8f551d38492474a8efc45323bd471603c91c4a3b701cc8ed415d84220572171c24d05c50a161258284844b08341124227841a089a116c20d045909a6124826884cf092413342638492098a132c24904c911b6229846c88e7114c239448b88aa122a2acc4590ab1098612482608473083c11c423f841e08fa11bc20f046d11be229846ea5831b1c96051c988a6472297dc3f307de0e7a97cc1a7004d49ae24d926aa5ef031408752f5807249aa979c189003a03ca908c295242112ee25d84550b120e92284c6990a11209e41383e311c621d2978c355031d212e43c884aa58f0aa496352ef870e0fe2976c6c10f29484612183010e8648428f1c62723c549c693886daa5d7203447852e98c021682973c6370b35490e30f9242a5cb236c45ac925116949ae225868124d54b8e4108430a5a71134969415ba3f2181c0ad8558a5c3161c3ca52df84860c1413844678896119a139c24304e54b7620883f8a5b704cc04952d98d5211ea96bc02d03ae025296ac125004d4b4e2b9847ca4df090c93748cf8af2230e2f888c31236233a968c6ab24f54b3e34086a50e861b6a966c13901254b2e3b5869d251523de3fa88f70db54b2647b87f4a58f1d1436d52c5a4260252961c151039a068a95cc1f325714a5e90b808e8b27164c94b525b80f2496a960c45500f21654245491388460e8247ec2ff0d6e090c96088fd1226211413a52c18de61d0439548f9924623e295fc4dd0c0d1fde49087f6a57b244c47e52bb83ea4ae601f80bc9207212c43c8902898b1a4c262447188a60124238486f925221bc1f152b7838e1772943c6bd250d49ee121829324f54ad63b58794a5671a3c37a87510e314ac63fa8879113211e62268478a55f10441bd52ad83ea4aae01f80b8a4f3019c93c927ca553079c05e5279a4f2212a953c45308e149ce35b8067089a16dc93e927308f9225608787fb1129222e35d86e68133222c49180670131167e35b80670b3d4a961f48312a51b132494652a3807215740a8846703462224406c92110194a8630085968a13114c0248508a53f0ddc0c6423b847648a294ec1510345496e35e84550972496a94dc66b0cda009a1c4c38907f14a66226926724fa49ce93988968a13142c23744fd8a1213f430352878d264a1a94bc58d0c0d4a56357847aa52706dc101529180b611ea1ccc76f07f10e5e1cb839907f123a649188e90cb54a3e35e84b1251b1a4c375528b86ee) (ReplayFast.packedGroup 6 0x483aa8cc09527c6016c6eb85191bd1545e1ba8262aa2b039c10e551384ee0f241685511849a092c189550f8c1e5052a86d19b008a52caa85c627040e183c438550986f2533aa83c2dd06315416389870f0cf1540e3c187850cf154068728642a9ff0ccc0438142a9fb10ac31c81c109ed53ee334865d0f0d53e621581af046d08e631c81b1047153de31c81b109ed53d621581bf046d53ce38a850ca9e3183ca6d54ef8c1e536c8d58642a9db183ca75d4db29d346ac322482b9056191aa73c647027e201640288e4a9cb0ccc0458142a9c71a749cb92a701e208b22fec6010bfa166aa70c23505f720ac32142f585f60f6417a54dfa28a4524210949d046a1c6ca6ec0ff0a454ba631b92e90a45536e20380db0439536621387d2812f1d5404b54d784ee0c5aa6ac27707a5534e20987bca9a3153c2d58566a8d31884a3454b38c4252caa63c3ff0642531aa67c69f04d15336310916aa9970f2413e82c8a9931dd42b3431b8c6e1224291431786360fbc18b5493881e524aa63c2d705ed249e31684210a9e18443bf8926a98b09dc1d154c38f120e7aa60c277297f4bec18a54bd836a080aa5dc7c7281e50b61d7942ca9731e3ca3154b78c3645aaa5ac0ef233552ce2098228a963104c8cd8507089152be89d87c6a91b1864a4654ad8aae0572a51c41d05ae042439294a2a9570d141fc518d884a4632a54c03f0175529e20687cf27d9529620687bea9470c2c42f892f2939528620483cd0885527e392949d884218bc3e4549b8daa0cd48735499876651f2a4bc42307f121b643687b2a92b100c12983b306dd033e27280cea927060c1125491884a462aa47c7cf0f7a1efc9e9c69727a61c62a46c7cf0f7d161e3348586a3330cd48cc47718ee21562a45c5bb17e552261929426a90f1ebca0787c6a38303fc8e0548590de214417954838d36098aa40c40927d951fe27985ed0c7d51f619a825305e60da61f08368a8f709dc18a54798b460812a3bc7cd018151d630585bb0c7d51ce13194718d3e1a6c3e0546f81de469aa36c5bb0acd51ae16b832505ed51a620987bea8c3214c4349460a8cf0f6c1b55465832a518e2a785a90af9518617b83e106d5517e2f5856690db21b448f411589ca0452a2ec281246d516e3f088cca8b3106ca1ac62b2869515e3c7945588361f1a99cc4232671514e08f8312a8a317842cd544fa32e1d2c2f69423120d51361e2843ea8971b543a754498a9e249e2d4878f0ace249c3e354478d7e1b92a22c7250f91045608a80cea8870d2c1bf54418d324a9aa1fc789032a0e8aa1ec27d073950ee30c87bca14b0a348525439905222f2a1bc885123d50d63c787c6a86716ec62f54318daa0d043a7542f8fd21d32a16c77f0f5d50ae31885d10ca950a60398026a84f1c948cb54258c661952a01c2c12805465e8cb87c8a84722a427954218c6a4592a0fc40d2819501e2169406a83b16bc323541b88421f1ca0cd1470469505e8fc8786a82b05a410d54139a8a117469b54118f5e503e3f3892ca81b1094222540b8c364c0a9cad39509d95016a0284eea81305cc10f540782364882a02c8ad1049500e02080bc918f231c49854018d3e098a9ffc803102d4ff6211913f877e44fa9fdc04b04c14fe60ca93f78f120e829fac27706254fce34a8262a7e3186c8d253ef8c3608aa9f6c423078e110a9f5c0df02120c8c11a93e9827e4f9e4008830a7cb10a4977831c925312f449453e380aa04dc047483983aa4dac41c8000a7c301140c8820d0446181a8a8c07122a14f7e35b8270a7bb1e1c96ec34b25b94f6e459856aa36f02548db8000a7b300c40ed92c524d949ae01692d7242649aa344c5610d114f5e098920ea7ab1a8425f8470862301cc1885281808a4a040c8918524bd4f4e3378786a7a31aac02a87ef279f210413953cd90de214417b49238d26248a9e5c02d093a4d4a9e4c04704c94f1e43d8436a78b1d6492853c3853a1a2c1b2808f278320e412e539180964e42978c68d25e14efe31c914ea503011494053bd8d42013c13253bb80961a7c1bc8266a773012423653b7826e483a9dac6a1009e11ca9d9c42323154ec63548499005e1a0c47b53af8056483a9d6c2e307f14eae0188094a75305642ac53a78cde197c3c352db8056015496d53a582aa0dcc0c753a3897e4a9a47bc8f701254e86350804f254d4e7e287939d8b0a1604303533d80924cf29cdc4ad08e14e6634984c108e14e5e0269162a72b22b445244b189624a9a9c9c2b926a149be358926ea7230b0c34a938f86e6099a9c6c6b111c14e1e1b09386a7171a4437253898d1a11929bdc6b1005604cc9bd53878d1609729c2c35f19c54e0e26f86fca7030d2c1d0537f82aa13da9bec6b104e14dee1828093242e09c29bcc4cb0dd912e635e84b90dd54dde3658284a6eb00ac099937380aa49f4906d20d01214dc603680bca6df07bc8ff5271a4e211ea9b3c05f26cd4db62b785d6a6d700e41af825ca4c7134402082c524c54da60318272a6cf031409a9210a6cb1a7c1335363869610a41d053618be6166a9afc695097a1af4375535d835605729adc29505fe33629acc06b03da02f29abc42522814d5644787e504b94d4e2ae8466a6a31a541324afd96e62bf40cd8b26a69f010c236534d80d607b405b534b808209829a4c6370b2d4d1e8e3825ca68b))) (q (ReplayFast.packedGroup 6 0x12c1bf4a658d7e2992137c84104dd3a0ea9e87551d8a3a0a938d271092e124c75152719d3e127475651d1805e00ac6ef4ec58d1e025c35c85250dc93a0e3618e529c77012ca844dcd87ee0fc428e83130e75299615c86e68d8754f43618a651c76366e28b8d9b093e12647414d9b9b9a12446e54a658d861234721953d14ca366c24f8ec514d2379a762ca691b870ba47324dbd961a14dc6204d9b94ca390c6dd8cdf85d2370a534c6992ab529963618e4307ee08441f8821323a229946dd8dcf1b961d0c2488dcd0a3236f418c8135060608345348b531882039c2958d3e94d3083429b8529161a039c5a54a65842608448e882491c860fdc1f882ab093e12646f38ea71d3e04e43a186a508aa009c28c83191c0a29940628055060614dc9088b331cee0ad4a964a658096387409c802b1d4e0fdc10683f1063238140628055060629a466f8c4114ca097c690816302d21f643f8808e8d87390c3618dc10556366c938802b02724a4494e951b1d894a769488dc11c861b0c6cd9271042608448e88249265a1154013804b02720aac1fb83f10a3246ec94f87ef0fe6210440688f51d7612cc94e8e0d00aa238c73f86cb226a47142b78e38a53b1d0c9678d370606381271cce25253a38e275dcebb259e3a8aa8cc05500ae38248e28df8a53f00ac8db92db0126071c70480572ab237e2762c1390056084c10891d105563ac474f92cf11ea1fcc8db8093038e016402b8ec51cf238cc70f81d52a714a466e08e430d86366c938802b042608448e8953d0d364cb415586f525223a0c340851d0a2e381c96d87f1235a11942748718a523370472186c31b3649c409c9560a4e3084c10891d11c8637ac6f3929124e237ba948c213042247446f380310d02390c15587430d4a4b3ca8c88f11bd24804948527180624a7a6cdce431b82366c3a192711bbe37bc017929f8a2e37a494f95429c771a6471d529f8a3a3ada938ce431b361d0c6e082ab005604e4ab285171cad366e9968e431b820aac361953d24e200ac09c95692ac6366c1748e689b37083428b84b3253e3194073852b1b3555a6354805b2762024c73487f311ea1b6c93d867b1cca12fcaad52719c860aac6f58ddf0d0600bca8c8de90d52016c93855199c860aac28b8def253e1a9409886db25925462ab3d5591c615596a8d95638c0a17fc2fc860325c154ce74f93b11cc95466a8c8093038e015caac8ddaa65b3704721932d2a66557e09c8ddcaa671cf472182ab0c0a17fc2fc86032a66557cab092e185d24b82ab0c02b2a85557e6ef8de92763016c9d85533aa7a1d5472182ab0422084c8e8955f1bce37bc6f48031259e016ca99555f842608448e8873d055655847538eb10d52557aab0c02b042608448e8873d05561a94aaf920f1d3d557e015927b11ea1fcc049805b1c994cb67218dc105561b0c728953d0eaa14dc94fc5190966390c1fb83f107ea0c6475b8b39169254a43659135238a16241d083c506422d8a75bc1370272375a755c06711dd2486062813526591b0e36189209d07145c74f4e81838e075c7628e1c9c77140404b49219c8654f410882130f4624848e88e3b1be20ba47374e3b842608448e887b51bea0ba473849219d521ed475546c39c8654f43d1892105561b0a490cdd10f6a3752361d53d1c861e743d187a90b4600c43618e3b111246b4420920111e64b3c741927b1d6e3a04490805b24da16dc04a492192423aca75bc05904e20cbc0494e839c8654f43d486c31c7646b447992cf0f461aa474149218bfe180c75a8e790ed62482741d53d1d023ada361c0310f3a1e8c34087f10fe646b447a8467259e16a436186a90d563adc22a8e828d871fcc47a92cf253e1fbc900927b24da1cf43618eb6a53f3b0c3da8ec08d871b0c37a84550fe623d496787ef10821fc48d68e8300b209c417e873aa4db016c23e4e818a2e14646f792db1c1938ee1558031110e49b4722955f027246dc04981c71c7601641068e81253e385a71dce3b2abf08346ec8df106ee06340e381e9012a015c6ed4e3b841a46dc0e381d12abe0e440c683771c75557e1c88e129d8b0844106804b03153a0e93f8eb71d06145c7604e839d061ed47624e838d2e1dac3da8ec31d061bd490d4eb79d6e1ed4759555d851e3982906c211041a062a46ad20d11a9556e280846aaab30844107858b0389555e02c80571ce60e447165555850e0ab41528e87271e3982aa9c699097e5546280846ea54f1234953554d80b60a84aa6554f852e55360ed8094a5370844109929a9d273a4c373554b8ebe4de2aa4c75f0dd9551e347875f09961b92aa2c89708fd3a4e3ae8e92aa7b54f472155438556546aa9ed53d1ca9550602b81c9011d54fe72684911ca554f61768ddcaa77016c3a2867d0556126435488f6aa730e4474b53c58d724f12a9bc0411c79240644b89009d2b38c41c88e94aa6b07540e48e63072238a2a99d2c9012554c631494e0a53b072494e551d8426083ca8e552f8d7e0a12a96c3f107ea123424c84a11d3e3a8c89a86cb238a16241d0552b88aa148aa94d52906060bfc73f55298c0a17fc2fc86031bfe0c048e655278426083c295812eaa4b084410982650492198c0135523883210d2a90d52105120a746e255219cbe0a4c6e1551faa3e0a7c14a8e5eaa3f39ac1448e7caa3b0524097551b8d52) (q (ReplayFast.packedGroup 6 0x483470b8e151cd31a6c1324e158c0617fc0ca85991c2a4ddca0d93751cd20a3c75c541b9d5e0a3c73353779cca0a3c7524e159c460a3c70a4e178c0617fc0ca85991cf639e473b8e1726eb15cc2ae81cd18054cb690992d6a60b0b0c25c52e185260bfc0e793e3242e09b2964c0e716b1372e34e8dcaa53f083407c529d892611ea94dc20d042603cc29580faa423011407951fd829600f405d51418422084c125807b004d3b1634a84b89d7f21041364ead8c5e08d2708c67d05321b6a3a9ce110ea63ab275bd14b08693ab61fb83f100a201cc18a80691b8201d43af895b1d4614bc7628cd89d4701440058e53093e128424c8e9f2aa63ab273ace8f09323a2a708c75307ee0fc43af8761063214bc73a8e110a6e014400580ad1d6e37047518ebe9d6f28ac03780bf03f22912751c49f09423a8c74495531d193a8e1558b3306063b0a73ac3f707e20c647218dfb1bba395c729935b124238fc6fa8e4c9c6b127c2508ea29beb01ec9bb4ddf90aa22026e7c5b5033638d24c3ce431ca60a5471f495b92b639cc1558e7c92b70a4c14c8e8e8ea71d4c72e48eda59223b24a4c2a71ce923ae3af86e6815b01447218ddd026a04e46fd80691b810146a9e8e4300a228ac4a4895b091a133c25b80ad1bbe0adc6ee8e491ca6393471f81350d023aac6fd851d1cad02b6a9e8051145625244ad80ad1c86084410988eb004e09248fe48eb80a2256c25b84cd2a7a28ac4a480b50166390c49c8ddd1c9a394475b8287056e23ac71f495b930e54f40288a2b1292390c10883f10426377c124869b00820adc1628269004e11544ad914114720cdc548495b88aa28ac10882131b9e28e44ad4dcf87ee0fc40a485431bf60c4c8a08a391c7e0bfc6e74a2f887e253a4c3c051130e28ba6efd1fd1c8529166ef8a450922126c7564ddf9d3e3a9424a8ea2948b4a7c7574a2f8422084c51786630cca009a517c213042228bc01386712a7a1c643b08e5c9467017c9084a2faa7a014472183f7041a0fc412586730e32025c3b083152a3a54a44e18a5301ce37d2515c6990086130caa84949a536014472183f707e22524124824b2a3e28ac1748a2f2a3a147418a4a2f849637841f895111bae0bfc5124a2b841a26fc1248ddf01ce036c518852b128d25260288949130f390ca9b82e91bb9252694e80511c860844109802712920aa414f8a2b016e198c4c34a2ba53a390c1098211004e252433180512a7a4b8414f82a9017a261e71e8e450786099a4a4c66308aa4a6c0288a3304ce28ac4a48987145e28e6a9f8e48930f13342a280b11482261c72885bd147128ae0288e4307e204c405d80b70a5e29141a18a2a946708344e08455253a390c6e191b7092228bc5198ddca5c319c433185470a7a1c62519c0e701b628cc29e8948a53f123c75c529d9ca64a6e028953d0c0a0fdc2ff83f10d1e1d7c26786e90d721afc35e83152a3a148a94bc0412a49379e6f682e91cd5370e6e18de6a5231d74373429b9c7a0a6c72251fd9d6e37728dbc6050bfe17e430192e11bd13b167218e3f0602395a760ce0b05fe39f25b7cb6f01ce2c4a75bc2e91c793a6626886ea9d070fdc1f88213041e04bc29083149457462c5154e218d1e1d448fe4e1b8c5e506a0edce2103b6386a740d3050b3539be049921724dd383e02c929724dd374e0a68b329ba30844106804b06e607dc0c446c3854e3a62028c6c300a2394a6e5c4bf08d537266f08e7f1cf224846ff4dc5a5361b926dfc02b0062379a535c6bf1b910146741953d00a214943af868f07ee0fc45359447062936ee72484931c9929ae741953d00a214943af868f2a4e299435e86e494cb18142ff8522929f253c190832516d9253e4a78b5280a354f43af868f1d0618141fb85ff07e21c6433380510dce1b9415e84b5062a3714291494f86722d1a028cdbf2a7a29ac4a78e4300a20a1c7628dca80a354f43af8dbf0426084434787190ce219cc01380290cce29ac4a78e831c860fdc1f8805114ca012c18a8dbb0dc9373e69b83391a4536ee24684cb096a371475b8dcf1ba21fc43f791ad2402374c6dd8e811d45374e7598ec124fa383a6e8c0931ba6016c74b4dcf80021fc48d68dcf1bce36ec6f84dcf9b9e36ec7538e9f26ea38126e7ceb31d824dd47074dbb8d1249fc7104051aa7a1d7c1f58dbf0426084434787190ce219cc013802914d6253c721820d07ea01441be8dbb031a071c24684cb1b9e377c7328e691cde46dc909927e9b9f557c26584b51b9e374c3f891c7270e0ba46f84dbf84260844a9e875f0d1e1c643388673004e00a43338a6b129e3a0c72183f707e21ed46dd848d096a36fc6e2831514ca37246e58dd11bbe39b473381391cc71abc9074dd38126000402d81db1d5937461748df49b9f37941748e629b970a741538e629b930af43734dc58426083c298812e9b7f36ec25a85ff1d0618142914dbbaa7a337e3af868f0e32199c3724a6b8ebe1a3c28087190cce49424a7ce831b7654f47218dcb1b9e1d7c34783f707e2337c5328dc5062a0c044a782c32a2e4e446e88dbf0ac2351419a8cda929f1a3c3af8a651b8a0c046e48dd50f6a37444a786bb0f36374a4a7cdc90492372c6e88ec5129e012c12f8dbf0ac20d8c68d494f8ebe1a3c1088213004e19c4535833b0e32253c29e86e49d8b0fac1fa93f32a4a) (ReplayFast.packedGroup 6 0x248496791b8800311548a08045008e1a040ed86cb0126000402a81d72a3214846e1c921259e390a490c6050bfe17e430185192399076e00588f311ea46b48e387f308ce024c0008057038e244470983912ab2076a488c7532a69238e7328e1d0d063a9c35286db11e623d48e387f30546550474a475382da09721b9ce651c3a1a6c734826906e60b4232bc0791caa195c3a980290a1700c446b850b1c91235e106821301f51d4e3a9888b9caa0834109867e8faf142c23947539caa1bd42838047008a01240e2820d01f204c43a987f10126016c02c80571d3e387c7338e791c661a0441c95388ea7071472a91c70ea63874a998e650e7a1a0c12e871906ca1a5c7544753a38e46b40e28e550d02119c4458e1f1cce1a2412e8eb306aa05b434b80010f0e1c643f9876b0e7a23d475a86a724f5195e03c86570262395410686c58a0e03e232bc079038a083432b86c50fae222c7588753259e23d43f980930002015c0e38e3307223a5c0ea92771c3d1d4e72a8e9f00921d4a445c1c52a351f5e72a820d042600a433f4753841a084c3eb8e9e8d8b01e40e28e55041a084c47180291115195e03c81c51caa083410986c50d56195c7458753241e222e0188e890faf142c07d46578cae1b123a9c029241d195e72b86ab00b2071418087430cae49ba362c079038a395410682131ce639e473f87432762397c023867f8a0e03ea03cc1c51caa0144056800b00a601e4362807300e21f5c751888b0cfe39cc6f08e791c5600ac35480930fde1fcc90088f525a6256caa98e7a8cff071402886c500e61f5c72a80791d46222c0388053015a1aac46b8dbf005600b46f18de91bb61d4c6f78dd91d56244433f8de5259637c246bc6ab00a2014c05681c501261fbc420920911ae0c049078e8a91af071435580ad241e3ac2445c05100a602b47478ded1cfa3af40158e6e8faf147436247539bda376c6f08df30932235a362c07900a2014c05681c51caa37443628eaf1d16381c6f480c50ea64b6c3f788410fee4a5473c810f05fa0c0c7588e550d36014400d86f524361d542c34753891a127c3a98e9e8d8b014402980ad038a1b1424c86a9275e1aa424c81c51bae1f5c44548e18d021192362c05100a6002c05681c51caa3a3c6f68e0b0056370c04987ef10821b1471b80771cfa1adc47046c59caa3a3c7058ded00a2002c6e189211d7a02b403c807f032a01f43628dd305fa1d5491e4dd39caa002c6e18053038a00ac04987ef0fee4bda6e8c0791ba246dc7454dd1815a07148e88e5500f23a8ca8d8de71d1d370e24c849709263ae4aa98ea494cb37f493e8e6c91c739d47458e8f1d221a94907407980a201ec03c80750016071472a85171292238c72f8e7305d237824a4c4ad2881238e4718e911cda0ba46f748e3a3a2014402980ad11c621243f9809311d6370c24f8de691d73a3c24f8e8891c71ac493782710d870c14700407980a201d403d807900a602b403f81c51caa1b0c16885171292238c7488e891ce638047478de3093e4dea471c1c511d6238c7068e0b1bfe4c2c70248e391161fbc3f9884111ea256c471938d1d79256e73e8e7f259e39da4a4c4ad0ea523ae0e28e55091a1d4c6df894911d6127c71a8e771c6237444718e1d10921fccaa048eb9b7e38dc73e8ec11d4a127447549499c16127c70248eb9d7e3ae43f78dd12a82388a445d2db1bb91b0e3618e8f1bc6014403a8e0100f639cc02981c51caa222c9bd85171d21222e246849f1d121d4e28091c88d87014403a807b038a1b0c28b95288d870fc4028807507ee01ec18980ad00fe374a0e2ce55050e0714740895b1c7a39a4028807b050e07147408e3d1cd201444ad80731d0218142ff85230dea071414383f50c06256c36183910ea60aac14e8e6b0d3639a4028801b0016486c133837507261dca3a9c1c50d860a1c73a8e2d1d163a3caab82a50d52398423d869b1cd2226402880ad1bc61fd4005802b012255540e48e188d871b0c15682ab1d0d1b0e3618e8e838b0a1c98c82871ce239a402881c51b821d4c4a4807300f629923a9c8eb050e1a3c7388e690ea6222a475c8eb050e39c4734931900a201e430285ff00e2148a6e4cdc91ce523ae47583f507e21afc1d349499d2625247394e9385260a5c74348eb850e1a3c4754e69808e39a2738c1c5050e483435f8e7125223752738c1c5241a0a1c74986bf1ce24a4634792909d271afc3478287053a3a4a906d5211ce639841468dc6a3f701349064e81838a370271ece3d054a394a70bc69908d5261e0db81fe8537079c05b41c5930e38fc03681c5050e390c94b829a930f071472282911c85071614381c503f2261c1c98e1723f5389e28390b89c2f1a3c70ac6bf11d5261e0e281ed03f20a1c2ff86031c2a261c34784bd1d0224a270ac9871c2e38547148287099e389a714c14500a1389e9ba80ba9c2b0a1c70a4e17850e01a4036806f1c2b261c2ff86052a11071614386050bfe38540e2806900da01bc0358e2b1c5a0a54a8841c59c2a0a1c108820f00a200f405e92971c2e389c0e283952835385e70b83911c5238b414f8e36aa2338dca84d3190a45506e2ff8603097a13442cb4e159c2a4dde0059375807a014270bd51f1d1e55747394e159c2a052c028809f00da0a1caa489869c2b28ac14380bf016e133426784b700da)))) (q (q (ReplayFast.packedGroup 6 0x122a6e9c6270c853746312860f0c85373e1dd84389b9b07049634dc9a3da08ca6e3c62d033608ca6e2c32d240936fe19d88fe9b7b03fc11a4dbb8f9a46ca6cdc63b19b304748a74b738c862bf687287c694cb10a49fa4a3988361c941969196945f06bc215839c92b70c5418c80c72851252662880dd1aed244630f822a91d71fb411a48e381ba087246bc5bb1af120e630686448d8b011c134465780621a043548657012a1fc43f791ad2402119c2d4926c8caf1aa401886810b8616dc97f84668c07016490443f7896e47f21bcd1c725e10dce026847283b700ec3468466814b08441098372813b0d9412e40798d02126c477400180023704052807900d238a203cce5500f202740ed806f1456027a0edd37703b5027e7248e51091e393204ec0a526ee01e40e28e5503b60fdc2ff83f10c06083c037809f00da01ac04e809b0626166466c930d0cad02969bb8e55014a076e3628050814b076c9bb8079038a39542ff860300de01b405280a300d201ac2cc837907e20fdc189820f16662bd458f8b3f0336195e4718e2c83b701e472a85ff0c06195c02880ad00de01ac2cc81db10723a2c7168e8d11ae15cc5b94839838a01e432b8051015a0fc403683f700d20c4c41c81db00de17fc301806b0b32395410788d711c62ce40508afc91c738ac17f8df891af28ac522483980de17fc301806b0b32083c5a48b33169e2c840508dcf15ed076e32b80511caa388403781da8caf39549bb8e268c0b1a3401d860480f3195c03c806f26ee01443628e548a1702e405d81f9059501e60008dc126ee20e428580791caa0fdc1f88a2b0d8a0de4028806d00d20c4c47188d71c85238e0348dfa91af01b451c8e3f26b60bfc04e8b48907301e472946058d120d949aa450b899a195a03cc00100f213446e040799caa1a3c03c94471caa388403c800107ee0fc418a850b0c0a195c41c80ad07d60fc4376809d058e28ba41cce550c0a002c32b86c58296389a32bc0011b81181672a88e31caa01e43478dc48a1718142ff8dc711ae076e30285ff00d2148a03cc75f1ca9000672a81db00f2195c00086c51b750de60988e27015901e672a80010d1e1d7c1bc86bd00f10de672681db000208441068839005600b42858dbf23a2376426293911bd637940c883790f4e37c2285ce5503b6142c41c488b857239a241cc1db2536395400088eb10721494959483980b6071405680930fde48044208e431caa0004347883911161afc90786af1bde0ba453282b90dce1d7476148eb9caa0004710805b038a02b404987ef1082390c347875f1072511c445c4751b9254a49ef483980b602b404987ef108201440398e5724de38fa362c4c12881076e721800b00a2011c0228049005200040e28e5507ee0fc432b888b0d7e23ac48886c506320a1415e883900b625240ed81d512b6025441e87ef240229924adcea71c0a04dc9b941db8016014402280291c4a076c73149499d36380c490c6af276d20f63eb81d524ca20f241cce9f1c3e399c7038e970d1a04dc41c46c5841a002c0288e55028e1b12488c6bf00160144024954724e123ae72a8001001601443478507012d222e47586571caa00040e28911001601440248e771cf2124c0148e7f11161abc9db8dfe91d7195c0058051009200040e28e5504d6016447592711222222ca9489210fde210493782710d6e3ac2490c00b00a201140148093012a04dc0ed81d71c1124463af86f50d723732475c26b0cae395400088e3801618142ff95470d72235e291888b87ee0fc418a80510426083c0a3812e8caf000435e86571ca9203634688388faf1a349b546c38d862be40b58b0e8d8705cc0b68af08cff1af432bc68f0ebe01e625a86e4800301fc0e28e5507ee08341f880790002123428488eb1ca6126424f8e350a0e3a7c46b800b005201140238d9b1c3a3994753851906321a0c3a18e0500aa04dc1818dbd0cae023c70787f10fde39dc8e3880d0d9644d412e91c50ade058c0d18e308caf071c0e4956686e7092402380268003000472940538d3201243eb400180f201fc72a865708aa00040148031005e00b48a086c306e5000632b851700f2195c0008455038a014c8a08049008a011c7448ea70e86238c09b85191c09014e03c86570002014c0e28e550d8639dc48880591d12381409b867f01251b0e34c939a8cff3a24a94895a80a7395428381c50016014c03d8075217204c44a480931cee4f44702400180f2395410682130002002c33f40018cae145c000868108b6195c03c807f038a0fdc1f88315124239cc7488059111601140238e19059a49ac74684b30a321b0c66c4921922254a4490805512b6370e09b809292b71fbc3f9884111ea48244ad49219bfe248402c88ee9223051c74140018cae115403c9141008a00047218137122214646fb49118a2e11548a080470d961a040e281371242370c352874311e623d495191c70fe6157448880950a3254620edce19026e37da000c0790cae11548a08047008a1a040e281db0002386496785171c4900060e2865708aa450403c8045008e1a040ed80010fe21fbc8d691c7101a119c443851708aa450402386811222011403f83f7041a0fc46e883191bea0b4c1e483911ba63984746825d096605cc5cb4dd38d96546403d845b259e3aec71c84b30ade44d26e8c47501fe) (q (ReplayFast.packedGroup 6 0x207c412885b10022154185830702760bdc178872900b20a34343802f04ba4f3c41b51558e4a107c8aa8e2caa67107c392830aa8bf207c4119145116e517c3e45525810e33720efc07f03bd4e36369874e922710249c68912a98718ec8b2548981fe461a94bc6ff0891244e48982d70646102420f94890696108c94b8c1f26a6334c40f8725228a216c18487c504d6530a94bd5332a4a207c8a392969227350c61f8dd9103e45148a48c990c5e108411981951bce1e241a58912aa67451c63c552d9d760bc2a95c427231554a606d8c1eaa4f107ca92d1491cf95486191833319b9547e0ca81e0aa3b0eec4d7551b86ee52caa6ec8a9100213cc09f84d529b954668c98cb2aa2f0d0c817551589e617bc2b35511904210d26e4c62d1b91513e197841f0e4a513aa84c6cd059d538e3e987bea7ff44cc0a150a5a7fe0792843c61329c53c0e5f68f0318b141ee31094b306ee1f02781c3771f6605ac6c541ad835a4b1a14cc299210e429478f42999e060a64152907aa9e7184c20094e382d6086aa69d14b1cf9532e0d9945c9d473a8c67983bd17d9531e29487d2a95f3ca4853828d21153c0e781828f1e1d5236317842106960e7ca14921f8f12065490f54898f9a4ccaa36c735062d511e09492c6a88b1e3c70d543d8a9e3722907c4210c5e483ca4e542f9e920a7c786542986960e72a0dc0890b96078aa0ac45d220d4fde0e68ee0a7eb402c7768ff71f66408c14681d717854fae8058f8d060a40a211dc20f047608da9efc03d016d4f4609482368bef17cc2fb8522a787137429153b1807a02e27fac069017600340974eeb9dd60a8414b8ff49dd73bac1458ee8a75f107ca1a539b835e28bc1d086c9050a01cc11b5147883a451a9c6c427087d451e3928e7d228e52729c4c1bf28794dee1dd901ca6ef18ac71653758b8207928b9c5ab22e54dce0ca823ea6d7065427b535b8112172c0f2530b8f1206541d3529d9bc631d2904d4fd181139eea668e7a9d5f0c1c0db8eae9d7b0ffc9854eaf84d60e8a73dc337078639ec94e83ff083610dc43d9149228a3af41a584291d5e482460f4ebd87fe106c73d8437253a10441a584290fa639741fc82d51d794a761ff841b086e21ec43e834b2292451442d8803253a4d6c61f8e7d0e4a0b5c60f830904d628ba9adc34b252a39f439293530f8a06bc21593f69cf704c429480f907fe106c21b887d1cf631ac06f8f58a6ab1e246f353539bb2332a9a8c129229d4cee3e9902ea59718dc6ff4ebd81b6081c43d887d10de200c429834525963af417853278786261a986c69b07054c2e1bd83f904a20b5417853098f82540c749c2df1d254bfe6ef94c6a5f33ac46ec52f7877230ba978ceb111c54b863ba87aca5b7036c7ac52d584be0dea73dc8031cf54b2e0af92a381b6085a94ec803252e31e294dc6d520494a5e6ec8db6a52b37646a1527f9bb2342a93bc277145d49c60c2837a9cf710046ec8e7aa4d71c5422452658802238a921c2dd07f139c67388932a47b06d4242859ca4731174278521f9bce483e8a38232a41318bc8f6cde727f208ca8e8c5f50c0214328e6c803066e471643e8436a383093c74851b9a93a470475651b78362375a8d9c0ff046d39f63178e7ca28306b497c513580d202ea094c12924713b0e1a2886e9d83107411a4ebf82564b5274dc1271d353af6128837a9d7721544124eb981be3dda75ac17f030e009a759c3f306293ac641084369d5f06bc6eb4ea9a29610da753c41907763adc6e34e738dc639ca752d14b04693a8e1dc83bb17853a7e30491769d370484013477388ae54aa1a7c34f0ee53a5e1be837f0096099274ac81b11052bae5758aef0cf13a4e27186fc9d230d340134e8fa85e2202746c0d104591fae0bf802689c31fac44144df89be13841714e8ba30a4c9c1fc4e83808e4d42740c22b045201149124e7f904210e273ec109046939ee63888e31b5139e68a584309cef03341714e75877640fa739c277016a0b42738c885086939be20c82349cdb21f4735c80311c5399e07f914e9ccb10ac1fc473185ba2992396c72d0e6219e2731c34b2675398620782289cbf037ca7f473389021672397c72f0e6619e2726c41d27d538fe20f94889c7b00dc9e146578922195a707c2931c1d38e602c92e09c231aac7084e3780b2553a71ac4972a9938ce305946c9c6300349214ddb8d3a376a716c41f28890276345809c9c57016c94e4e298142532a713c61d29e5389620294149c4700e49a94e2180be4c221a4c24706911f7e12387de90c3091c43044db889e136a70fc4071be5379e3178de687ef01bc1fb4e1d80764e2270cc06727bd384e34f95169c1b127493f468980721a22705c2952529382621392208d5f1d0435783030de61caa468c20d11a1375e31d8dd69c0f1a6c36243738d3a0dca702c4552281380e206948c9c031884a694dff80f644d26fec04f243d37ee10684130f821c5c38886070aaa19e26fbc421229245146fb4df9884e53da6fbc62f1bce08cc3c481950b350da61b482f09be71854a8a4df18c2a4b8ca8a4def8c2a10d441095149bdb183c6f5c4050b92190c8d5950e9bd308aca8680f69bcf10843e34de584ee48da6f1c62b08361e3ca578dce9bc30ffc19b84309bb711ac30f94e29bb3184ca6d48e38c2a238a6ebc42d025a08fa363c6c70b1a) (ReplayFast.packedGroup 6 0x450e13b84272285533e02094ceaab709ac184552987c20d5c178548d82c605bc3f153f5883210da96ad1491d5949c68a4914523da0fcc8dc5243880a184c0b9821aa37310848dc51bf807e0622781c803043539ee8d0836a9b7b003c00b80b68737451c6ba438f808e4d9213dc131071e10441a5842904f6083431094b307f20b746f4839b07520efc1bb953d2b610e6e098841104f618841c78429069608341fc82dd1bd252cc94191851b7a379413b93fd073e39ec1cd8e3baa7a1f4a1cdc429069609dc1cf8de51c761f4c3b1839a9cf752cc0bf950d299a18842088e011c7639ec553951d207d39ee0c980270d7601ac1674dbd84f653349fe958b1cf509ee13d8dbd077e3916ac7933a9b7b09ec9fe87d308220e3c1a58131085236f47b5838f1c8a09dc214948d047a54a2722ce4504f6244c9fe8e7b9d464072722c131071e10441a584291b7a39148c68de504be39ec0d981a9154e2a8cad980271bba490a722c131071e10441a584291b7a4ff413d89131cf656cc7ac4dbd9b7a03cc93882132ab536f6023804506f509ee1c795af04f60f04ac59577071e56bc13d83c12b1646fc214834b082204c407c930927be54f43c1878506ee0dd46de820f29fa3a2c2ed828327e936f613d8411026203e4a9e87850f060f048df93df26120e3cad7958b075210a41a58f031c863bb421c91851d16569c43d872f0506106431791491b7a0c5a13dc52902620e3c8df827b2b5e10a491695951d4609dc7ac958d047a0eecace427bab5e10a41a5841101f24c2430e87151c8a49c496a801104f539167518e452ab556de09895b6a37f0e3cad784290696104473d83c318b2362c6ec881f23da32cc10794f9237e28baadbc0f91ed556d6208956f0885160e2c19022ab67036c62c55b18fa655bc81f55af884a36eaaadd2432ab556b61ff82f2ab57148c240854aab530ffc17b5277879e49daad3cbb3010e3222ad2c00b03151a6e208869b0f81568e1bf804b06f9556e908955aaae7005400580f6a613008400980f284f710443e087850f0655cc18a827b261149c696a80f304260fe212fc25f24e15686317842104653ab62108eacaae304c4ab8559b881e566aacfd57b00820deaaced48d1965566e0c1955b292556662f090652b2f565c2e585c31b3d565e60285bf17ed565609880f9245a3d6aac9c4091121564616e80eb25e956260689588ab1f0cdc19d8d92ab1b0cdc5f6558b866e5612ac4c15f0459561e38d80ff062d56161998cf2ab0739c43e440cf85ba033aac0c24d04960c52a92cebf2a4955fe3f48748aafb42dc84182ef1ee15066a4e84210c5e5062abdc37b2ab20992487c859121d55ce39b87390cf155a60df81b9004d558607c80cea4ef0d2c93b5525862e541c1408026a5ab0fcc16e80f3008a4b52489c3330676344a1c7c9132ac20d2c1df8e430822549431094b3233655bc1bb87c120564cd41fc838f0fa640b43ae8797204954962088913077e5584ab987d32a4a3d64916953d0e2a0dd481382ef1fed549648983bf02620f041e195730fa61044ab080f927be54f47768f032a4a55a489c86131a16021c602557989ca37a2abbcf590a5248b2abac7610f8155ce4899561205d55c607c922d1eb15496a928bd2aadf546c7005569973e021c61753dfa7be00f400a80f2aac354841e595489b67170c6d952ffa5fe55b2916c0db24593abe5f685b71b1d244e75789130c42103c10694b3233654340bf834b085653f48c283f9266a03243e082e30f0619c433380270f2a06fc1d048c7918e15e29bdc5570c0d061e207818725a94d4631d917726a13abeab482d7122655848cd95491d5e55bc659937b176555be20f80d12a9204249f48e7caadb0ffc21b4eaf883e39ec65981091cfa386c41887890f1e217c7578d8eaad721ec6e755698262244cab0919b2a9218841068a5f14c6326469584210c5e39ec1ff843717a621eca59950d229245140bf8d431d5a371c11987c7293a03fc6a381950f121c6c9748481091234d405c8027011217040659567a73a3bd29e1c6372785559606f87090c22513a118d14910b608c418381952ac709ac1ce55619226103c211843eaabf20bc718c81903c11fae207820d0c3e4d044688e310fd552ae9e6933529551fae3f58e60aabb2b345688026aab755649e4837aa3db18bc2109149228a47b2aacc37b0d3e0dfaaabc7890b415556aa4902eaaa314bc2f0554f915222d427785ef0ac54e2621593889ccb0d2c732554d905a39f274bce971cf9552619b83231a55534ea699352aa87057ca59543d8c5a16aca1e4e9790660f8a34dc37d0d363a5aaa0c26b05a154fe2e0845d0ac617bc27644df89be0fe29f3c1091c353af69f3813a92273af461f83231226316473d937b173d54f630e87150f8154e649888331b8d54de8a28de6aa6b3aec17b551984d60e7a9e7c1c128514d4e20d8436a3270ef404381e49d7b1044489835502624be406d83232a6a464c9a98417069654646f08e451eb63e3c9e7887d247610ac42980451d7954669a980db080e54643438dd8aa330eec602535381b6101c5f68d8b0d0e421a8c9d2f9064603fc084951923262ecc9a988211b9d54d606d840706aa39ec6c58dd90d0e0424a618cb2a5f334ac6a18401066e106c97c53cf9eb63e3c914800b24751a1e20f82d70646))) (q (ReplayFast.packedGroup 6 0x1cc9144e7b880a39ec9214723803e006409746cf8e461b3aab1c3e1068a558c18355bd8d9a01fc16655b7808a0622ad3c4cd05a1560e20d9582ab3b12dc05c558b803a003c07a51b9a29245148dc5571832a375aaa6c71b0f85547e197813ea9a70ff41b854cfa28e36c2a51c423289951b67578d8f0f1e1eba9e6c4051cdb39b41b853c786564bc620092f0a66305b463852f9875a544471252f38492092c1654e7b82e639ea94ec18d02d63ed294ac03d01e946ce1a883a091f34b5443d437188364842173c87b04774514a1a41a1834209ec1b882e7185e313462c8403066e08ec60f8419086e21ec8a49145183e1064317870d9bce3ab4a4e82330f1203fc38d81952b750b9e1b8827b080e036c3868a3f19ce28ecac58cf30476322420c843710f621f48a488032b92536c10b82d90bc6058c0b78169046a0414173470d81b6101c1b881a104f609dc214823b11f246cc19b929507924074386929d194d1c36214870d253b106493893c6a52b04c406d83371eb209ec9798fb3252a2f840b58d6ca52b29740b48439176621ec43e8419108e0b54ade51b3885209dc13d8cb31aaa46cc70d8ead0f1220b441988031262085ca4e81690e362fb418a83c925f523e61b887d311f1211e8a491451d5a527407f8846a4ff01fc128950891f30dc447c958b205d23e61b881a124fe316419b823d11f231e4294957091f3307c19b827b189a100c13b88f8a4ff49fc06d95b6a4ff0dc42948e66a45b114c22b93091c4d46ce07f946ca26f05cc7a74e67ab1e40ba717c2cb299e0b4252ec3af076a2fb247cc41b0c5e453421b80ff10f645248a282331bce5274432c1950f121c6c8c448478e360c72386c3af19650dc60d083710d0e30ba220c6ff108d0dc622087cd06e2244c13d8ce701b60684212840d02623d6443283c70e1a2f0a435c1691f6521961b8823b191206842129271103e49fa42ec92b2869211e3ba87c086e30684220823d04f60dc4a5f8ca686e308f43e68371067652fc669437181b6109420681311eb21dbc1e883712b863eca3b7c4250ed3103421f470d82d20dc47d94687884a1034a264441a83e06821f1c76f0f0d0b9e3ec880f0e1908ee11e81a185ce30fcae781a105ce326411d8d2b0832552461f8407086d0b9e11d954903420b9c60f8c5904f63134201841d29a50b9e0d0823b2a92101c13d841f05ce0f8ca698d5487c7107c16b95c92a990b9e20f827b194e0f8c659423b8262103411d87cd24d603e491682e719ba0db620687cd0617108c22042e786463d6211dc1a105ce08ec60f8c3f294631e2173c33b0646352a11dc1a104f608ec6538d752946347a11dc30b1a9608ec5308a5d0342326406d840708421a1c080810505ce536cae382170bca0f8416d816902c605bc1af8363291a1f64407870d10a2241417a870706da196c39086cf8d9e1d321b6c78b0ed224ac6f342e78342326421080db080e081c40f8825104655dc8a287e910d60f846f3879f0f36350c0b9836d05ce1d3a11dc30b0342337411d92948fff1ddc3be865a8e1b18bc2109149228a08cca1a81a28477036c203827b0262207c4119149228a21ac11d83d1193218bc2108233032a379c3c4842307420d146a181730efe0daa11dc23b17a51a1e210862f046a5734416430b85ae036c103841f061655dcae3430b85ae068420f95c910ba20b449580db080e081c73e8c8919a61c94184826b06160f4434394db0bc638b2343c81f10de0d14211839f0f121f12185c27b02622ecc11dc169078a56720d0ce672a9208ec61f8c590d0e09ec62683af035e30bc1e4842b038e105c16b827b189a100c1178de110f621f442d823701fe0c2c18395a70e52082c71780630342211c13946879cce08ec5cf954918b253f494e423b9cce4be49988e67047609ec6aa870d0ffe036c203842b035e21948d9868690cb101c13d88e30a52359a3ffc27b1aaa0eec5f0470d882e09ec6f0887d100637646b6423b85ae399caa4841f2b92205c1f18cf304760ea431d842b07922fb4a7e84f702d23abca8f43e385ae572443e84072b9508ee733954905ae107c06d8407040e4cc439e827b026233cc21583e32ba208ecae343e385ae572442e87ff01b6101c103842b035e08dc07f830b060e04ec394872704d601641398a2f10860d1447c83e310ca4f3489b885511c60bc412c870caba32fb40b4959cab9f21f4ae6c8032529572e1d78430ab93036cade55c781b6101c1038359042d57168a28e2ca663399c998555581fe3732998c7d32aa90d661af835926620bc2abbc4032aed570e0b4817318095486a358ebb1be511061e284409ccf399c9c4c4271b75399e7339389185d399e213827b01b64e246738cdd2a42344c16b841f1ccd57060c68fb29ccf56f4495885d0e4a38b418586231ccd4e262068427289908ee40f882510de21541a2952905e24e247ad835b047606bcace55bf8dfe1c242248d66ab7b101c103880310a6218c10b835b05e156ee13b9188a97f10a413b83c52b7620cc4988de7293a1e2438d94beab770f14210862f1d5a08cc07f81952b7329941f98de4ab671cd4a6b55b1885249c2718ce311045569e16b8417060e218c1358345145d48461d7843486e30dc4908559d9eb63ed4979c04525e556561a88de4ab1b0f140605577903e209443788552a51) (q (ReplayFast.packedGroup 6 0x16e456c56798b76306ab3bd51104390d360be834caceb45149d756738c52190c46c9145293959c608495f0acdf10646e3407780ee48d248cc419123159b61818eac9d830424760566b895e177a2ccc6370b3157a62fd95e89f1b18a4a744f2d91b61912768c0f91d8f3e347638ed102723d32680d57304551bf6306860b1a010b8617086fc9e573cac2488f2ca1f3430424990cca1eb43d424990f8acd343f479ccf331e723d0ab33cf1f1e32124478d56658cba122ab31c4110f81581eb03893095fb2bf432256618c4e5152b2fc3ed07ca0df2950d2a10a455976313841b07fe47cab2dc627083647cab2cc6472caf179c21c5655803a003c07b565382b2062ab28c6210f814ca620d91e280e701cc9944e65841e39926f7c4071bdd443e75a8228a20b100410e50fda1fa4414249910eac9f200c43e964d883610d2b25d0fd1e663ce62488f38a1fb126424f90fcac9318343058d80abe718343058d38825f57cc0978337163d467e93d919f11c1591e20d8a00869b155c1a6564587fe106c1908436ac870cdc1918c34a6534ca49c056418c1a182c5bc563f836e50a2b1ed1c908d647ac34e8380ac77188474056398c4e191283dc41120f558de8a5956cac6b158c457c8af110558ce307860d0c16319ab18c5af0b763322b17c7e70f6158b6306860b158958ae20383311be158a619b8a28ac4f1044a8187c096e7189c5b95625a10a428c1468f1cac47183c3058b16ac43103c8e0837f06fa092475a507fa0fe3c4c1448f06a0ff0a74149907eac3f107417d56178492585ab0ecb091c3e2ca2b0dc3370642252ab0cc5c51af54d7670f8c14869b0d349ae412f866257ca006c00d001604baa19c5c52865585e12582c8ac2b200c70f4ec7826e04d47634fed8b923fb2b09c06f008202ea17dc62905f608cab08c0df01b63062752c4191d493fb62d78fec825306140be8128ac0717242e28bbaabf757ecb01560f8b5e16ec6c4560d891619a42ac560b8362174c2cc407180e201cca14560985163fdaaf7c3231a512cce59995ee9d23103c10691851d220fe280ac30305fe4052b03c8bb0c8958162dd85c516e1580e6478323164957beaf78cd706662d1a599c337166558062e485bb175d57fe36c87b2abfb03bc48855fb86420cdc59055f98b762efaafbc629083223aaafac5bb165557ce63f8333164957ae2e495eaabe31074a9848d78b8a235aaf7c31f06462cdaaf6c5bb198157ae2dd8be8a9c318a420c94e0abd318042914fed8b76300a7e5cfed1e3a07247e54b3386420cc459955e78b921ec2af2c5c7094b022425255e3823a08e2aefc01700160642ae2c11d29f156fe70f88212ad9456e20d915b286955fe33a86630f0d5486ae2946a9b3710ac6cd549b81ce1c24a905317aafe24ba3ddc7bb21df102caf050eb84a60cd47e247bbabbe56348778d7519ce103436a87bb1a3e047cae183352b7e526c98b90eaaa3354e46b850efaa320ea406047bb8e4a0ca487787bb21cd57862118444ab870a0c39c8316aa335464ae155c5ab8a2142aefd58d283e06845c58b510e4a2d0419492318daa43bc87392070d7248c2aeec77f1cf5336631d842719b1576e13b9452836706cc14083a2abb349249fd8224870f0fe41c38312907b00c441e4f8d9eb23bb40998f8cabaf007400b812eabab0b2c16480b50dc9574e1b0835f1fa104ae0958316a8131014a044a5da96605ec52e94f8aba3094c67954098c265022acac6d519113a1630f81811d0906a60d49594aaef18ec9b54359840e55dc1ac821eab9f1bb483655c3831a570c7e153ff81ba4ffc47147bba632481c34887baab9b109c9a14e7d883e39f2ae1d3312b862e7a998c169266156ae1298d129227094c80441a18342244c8175519878e40faa00d40129061eeaa55c0d123353dc637b8e769ccf094c7fb41a1850e068216cc3fd06d506860d0842f1ccd034e16c80d305ed3abe07f946c9d0b03c41134a5daa1a3a6a398c1c11bad0f8e8cd950d1bd24894a8341ad825206b401341a187c654640d0813114ba1884209926b233654346f492250e61297613d8d551a56107c52e83c90c42104c700946924d61bfc6c2954901be100c16b82f710a2452473e8cb308563aba52ecd2b083e09ec6aa820d082651a493586ff1b0a552406f840305ae0bdc42891491cfa32cc21594c314ba3a14a558f70ab1f153c22e8562a9a305b4a68546187a251da40dc2d70806218a1f1c1a11c0251a43ba86970dfe206ca8c8cb328c2364c8a38d2b04f60f241f1921ea8c3364c65991471a561084317827b1aaa29748cd94b301a2057c13b958f08065184495882d2b995466a8c81a0aa731084a9c94349d5f1a5c10687870cde0d4c757546d8c6e56aa757c3f9266a0b8c1168e8d801a00740c7491da96654340c7481b834245ecac794690dfe380434b87750826188413d95cf10360f8cae5481b84f635542018bed14ba375c0ca81c11b1e3abca368915122e24748a28853103650d40f083dd02be3a3417b55cfab1e364c34b8d2b0e4a43bc2c3c5870f0d573675682331bce5274432c0ff10c9487e2148277084218bc6f2921f073d5466205830a86bb214c431835d05e54c7e416883110c6217c1a29519060d45ee205931e91a318ec10691850c3e234426e917b26a1572e13b83c9145d572634e8786ab8f) (ReplayFast.packedGroup 6 0x405a824c1f9157a0d54331867515ba1e1c3bf845508a63bec8249054adef1dfc83b54858db23bda884c63b2212106450e504989264122884c63715c60b9e1fe82e706e10e061c0840d21f31f349f6438187022b46aa196fa87030e04568954313da19d4331866b0ce22bac56e8173150a5244531873b0e4a14c433a86630cd619c45758453157a1b9422e86d322110e06aa189ed040e057c20396f9081a19d4331866b0ce22bac1e694912902298c20f832505ae43e437f87b507020dfc1288345290943e6335866308aa115c22991a30a7a052c55e86e521f15bd60af8add2dea2a140b994b313d95bd61fa8abd0cd6198c22a8453299a5bdcb7d83cf2de9582e31c960aadf75bec4f656f9adf22a12b7bc9ed07ea2af40af96f72df75b5cb7cc17315b95bde0588204adeb151c05886e709a55bce106862122ed5bc61a583bf06fd5bbe1a583bf08460e72aa3c45520b2551c248906cadd7387cb74d1ab0c8d5b9e36a95e6adcb2b740b589ae933f2b140b5899eadbb107c8f0564b88362dca9dfd061206a0d847ff536b832a1e242ce51258b4a190a09ec195039208fc07f813ca1ff4dac2be50b9a93a25124afc01b002642e402845ff87ea43f42968a91083614cc560853512be0d0c22a845721fe083c2ff820d140e2754200843729be21ea87fc6192db943f63e796eaa10b3edc7f14a45884e4efa1fad08508aa114c87e8a4507e943f624696e721090fd6b7283f50b8a16fc56e508587ea11542299059091e41321fad6e921fa0fd487f82c5213a4214b74964b05d64492b76c841247d421687e83f521fe0b14842964b21b25ba41778f75029651a498456e9add243fe87f905aadc317cc114564ba1fe592c3af87612241592e87f96e120b543fe87f849108a6410a87fc455209d43f622a904f091a19ac33186eb08a6416c24890429e670094009818e87eb114c22a8f331e72123433586630dca114c22a8f331e721d8c1fa4f39a1fa125c250849d21fd3cce79996ed0ec6592c79c56ed88a611541fa564b88aa114cb778f35891e125479a4f3988aa114c79c4f338cc619ac2468f3308a61154b2586e51e853cce331866b091a1154799848f2dd93cce2298455091a19ac3318f311e6612543728f34a693115422c9348addf3cc479dc49b1e755bb624d86e51e755bae30c9424ada718cc303409f88aa114cb6996d5013d5b4eb6996e588ae116432696e38ca2181ab69d6d308aa416424796d520c9551e246866b0cc61154aa396e320b1551eb72848d0926123cb7490651dfe198c335902f0dd6551c162907105d64022b74c48d2dcf19ac33196e2adcb1234335866308a64134b71c7630dc95b86246866b0cc61b92138c05f04e158fe1e1963e8ee71b5c1a0808b0e9a050438d80ff0ee55b7e311864490c709141238862adbb18cc8bb540581ba5012b69d6d308a619343288e4922ed5b6e33586750f295b6641188b70ac95b5e4bb827b15092b662dd85af15b15b563298e5d0c96193c8bb56d388a64132977c56108d10e361c692ee86331bd437b8318ada319743338718a57301b495c56cf8266023a909c059259a484c01a48d580ae2352b66cfff20460a7477a56cb88165032b33d0231dea04dc7c950f9a1f2599a7f0c04322c500d634280349f6f3edc7f0857520ad3ede2b985711fd1156eb658fb70ab63efab65c55f0aba4122b64d6c91a261b4c67e56c98daa1b646d244678076119ab55c6192d5511960fc80bc853701ac14d4035806a1192b63c05b005a075404a409981321a229c7c04b271d5b163af86e88ecb090c3b2865b04eb212c13a52b1a5620252b61c6c90f294e9602593a4ad831a0424f9284a58b4b14942446589d611929d5c49f27555aae20696aaad7f01b402082b701755af65a1833116d938c60b58e31210d5aee2dd860b1ba55ae639291e2ad6f106431491f2a64b18d421384f6a553072c0a8803902ed0e3e1ba838e920701ac01f92a887eb5adc4818f4087e30fd41f8839c9207440c24e911284e30c0c14886b104e2240c99256b7ad6e3d1c2499106ad6f123c24b8f3685170a2c85356b580d202e2966c02b05264b32480c0590526024a357c9010d5d3ac67589130ac0f581ca2a55abab5635d2b59c6290c8a43946f355dfabbe52a2b58cc07181a16e45fc4afd8c4e2bf2b57c06d0509569600b95a4ad5b172432356ab8f9e1ef2b54c40d088b1f3c22256a791f210e2b52c3392ad95a8e3cd8434ad431d2cb4fc7e911bd5a7619c8432ad3710d4b4cc5e70c8d5a5e20687cd24d55a5632385e706e15a4e8728646ad230ebc8ad53838e224e0ab47d65728395a362109434a4230ff4908568b8daa40dab44c25307660aba911c2d7244638b2b43c6250b5e190ab42c4050435543e20f8b72a1f343e424f84992179450e1e291429ce70f24739465780b6195a71ac02f1c6906a61e481a8813b00dc04e4a6b8d2229aa749c4052a1d033e09280ce8e6f1cdc7494dfb8c4237eaa47c619291d256eac0895a86d3100c1b454df8c5e537aa24c62b289152662019498a8fb100ca3e4925889624926f8c4071be152ee20d94baacef59dc6bc85bd17c959de2e385b917d158962009676a0ff41fcb1256838c16478631391e10c855a0600e818aacff101c10e567d87ca0e822d6c5ad1572169455a567b802a002c07d45ad8b5a))))) (q (q (q (ReplayFast.packedGroup 6 0x3d7e7af8ffd05de414a911c0db1ed546f620f92229d2f08242108e96a2ff46e48de5177881a4ce28b8c5c90c85452e205933895832ac43848ac09417189ca7749bb9416387c4dd5125885613da884c41b0776589228dc51b21eb004c795d6d50bfd3a7e08d8dcc9cf339e4b37475588123caa28dc71b1d3e43d428d875b0eaa44248f184151b7543d674f851b0eb61d54884871b21ea189c8f1864508422364500914511a653f455050f58e36146c74f875b0eaa43d2884d46906e143d6a348371265142e6845909f052a42027f3c6270f853f46b748e929edb0ccc1298f6c9d3f14a428d4ac581fe5062511c4192d4927de4f9870913b5257e20b843686530ca48bf4945ad42191a3b9c3dd07aa0bda335c60b12d509d613a88988a372b1428d90f50cd6193c293895f22ed19ae74f866b0ce21cec00990f50a362b1438d87732de625123b9c525047a004c2d1864711b2237c8a288010fd242e47e8823d08aa115ca6f8a230ee61a1c4fb4fd188aa115ca6f8a069d3f004c28d871b1fce14943e98fd11cba3a7a7f3cac50b4619ac338873b047a191c46c851b0e363f9c89250f58ce219ac28d873b158a1c6c29a80130a5608f487a914a9fa33f44884514b8b463f9c32388d9224b115422b91e329be591a884d329152143d656285310a6a103499c85e09cd753a470f4acb880e526a562c71b0ce219ac39d8e6b21ea08f42ff80130a4a189c8848931106622ec41c85ff0026189c22a84591416108411981950b322b2c562860b224944262ff801308b2189c3e1949d0f12494c4698a18a1eb08f42ff801307ea19ac331845508b22b0450386270842527449889331066221411981950b322ae46e396a5132e2a44a6683c72afe1b943774e6b8ce219ac39d823d0bfe004c1fa871b1cd6149450389d50842183c8f14e6b8ce219ac39d823d0bfe004c38d837121ea14c44a2c6710cd61cec11e871b06e2189c8f1864507aa108446d8945137639ac50550f58bfe004c1fa8a070842478a852c40b087d420e20c840122e11eee30787baa09359bc8a595229fcf18241b8820d22ed23fe19d88fe9fab183c20096b69fa3114caa3904c93c7183c30589e29f93421c0b590a49f8f22b446f4a1d891a2872799c3312ad93cbe2f384349df7175c1fa4e6dac2a236a6f5c0e71ed52b7606f8f6a954f176c8324a759006421a4f6c99713aa37ac53a49a58b9216ec4d248ff8c1e23fa4bbc71528d11eee32091ab1d250dc6307860d13b5099e3e68e010cc619d4a59928b018105d621581af27010096afe90488043184c00dc77f22e9004e012801b002600843dd81752dae25dc13387cd154e0ff41b8887d10062b74b7989ed1f8e238caae4add82ea5b5c3dd82670f9a4424553426782ea1eec0108267157b1884209926b1bd105d60ba8abc950b593c10d4175a96605d45428f329483094c198908282eb2904700862102ea2a9c9818377018105d6542951d02ea26be1ff964c82eb1eec5428013004a008400d85432aba290456e8611135e170c700877502ea21f445a856d08ba3bea520d6f30f761f345538e6d148221ea736c7bb0f9a2a9c20d8a852a3a2bae1ff84349483106c8a2943514812a163dd82670c422bac797916b29662a140fb8add2afe1dfc700903b0f9a0ebc5534aeb84ce104c3dd8e6d24d62baa736c7bb1cda1f345534e6dadae099c88496f284cf009400d8013004227b41338aa708022af4b6b89771f8e39b4aae4fc7adae27b41338aa708021eec0ba845708a6389c0688217100621f41b84abd8f76150c56e89ed02ea099c553840100260094010801b2aba185410d880310fa208c45b881f228a1eec79785a31f8e2af422e856d0aca17ac20d96a328a93f1e2a387ba9e5f0fd477dc54715792bae2098621004237a2571d2432872159a50ec5e107e90e061c090f51e5d1eee3dd89ed15d62b8cb6d8a1d0f1e533456e8a852afe5bda50ec7bb13da5bcc31d89af15d62b8ca9c8a1c95df1e249c04aeb8f7627b431b96f294c71c948144a418c6e2b8a3ddcaef0f76099c553833904ce2a9c2008aeb087210dc1dc83af082e10645208a8514c649dc50e4aeb84ce2a9c200817510fa200c10d861315b91eee5778267154e26bca8e8aeb10fa200c3dd4aeb867210e23ddc267154e10048438adc84cf4ff410a80250026064457587bb27fa2a140ba866b0cc6006c00983c51482099c1428efb2afe3f447e482891f8d3bee3bf8adc95d751dc33a86630cd619c4575840d0f76298c9fe8a85042a05d401280130e761c9499c89af03120ed47ea47bb9df610949fe8dbb0f753bee9fe86871482198c00982670ce219ac33a87cd15d61b9c8cc8a8482eb05d47f386211df54cce0af93029df7057c0ba89af15ba05b477d50f38c3e03bc1165055a86e1eca824c71928d10b9e20d82e69fcf5b944f64f2b877e4cca77dce611509372620496f095a310441bf43819e56126424f90f282eb2b441c08aa72dea168c0af81751df607ec0ca8fe7157a174c5718add0a9e06bc50e84190f1e37227f3c48d036e175a77dc66b0cc602c40578abd14821bac36c83b9206d23568208577209505d60ba83c3150907c6149902c82eb5bd40fc81f115a204c40e3866308aa004c33a83552092123456e878707921dfc0ba8efb20aa3f9c520826711aa401483b828d0726) (q (ReplayFast.packedGroup 6 0xff4b48520586424812b4ac61108ba13d2a24c77f2891596620d823aac9f178483256478b62190a704c40b0c364fbc7048228ac5b189494c56278efe159ab10c01d002e4962ae4c5b11ba144ee20d83bb286a44ec75c557f8c1e374a704d325265a3822ab4c6291d81557e06d953529e1473620080db239a59faaaec42711a1551e2d2854f0c824b942b3552588362752a8ec57709515446316860d0c8a541646c9503a28a5a32542c40115093a560f28e95086953ae217933a89c313840a1549b88ba13b2a3bd1490c91515e30c8654a88f1064a1ed55f046550de20887bca84f10041dd93d1aa22421a571c61302e62b8a9c0c19b28794dae05580a3004d4d26149926ea65b031c02280129cff453c1f2822a8ea70cdc73f94da88cf186431a841304524fbca86922109ee031c0094037806e46b48e3875308cd4c4e346855d08cd370e02a8dc2a42f382c90b93e28057015401596cea26704ec899821ca613054c430880f03454a663058642a5031a3cb6252718ec61bb292fc14724490126024805308e6454634e87c08027004c8a8510f8026443a92cc0132c4148b60099626a383004c8e04129802604a2748c0131d213ad60098eb4a437004cab441ad802606b28a0c0132281472e009944694bb004c52e5137802654923f5c0130fd51cb6009872ca26b004c9e84ebf80263afa74dc0131d353a2e0098e8a92b7004c4ad4dfb802637ea397c0130e5d43d60099504a0a7004ca81501580264a027fec0132435064e00981928cf3004c33c40278026009a139c6ab00b20a8413980590d060a8401788431092471c3f9825d076a02520a4c14922693e3602593929e574cb49e54efba9fa17721bcc15503ce00fc1bc4e27a3960a8a6dfc06d057e4aea5dcc2bb08c92ba635d879495b3052c9d84ab9807e01ac0f380b8956b19743ca4aa18802183c7c6821c953705ac10c4a91868647ca50cc48725d1280612982f4939f004c076925e935326a45dc83af176d26a61da83bb19c1269602995c90f8126064c089a51a1616c468449a58b7a16ac6874981977e2f0c2d28bc0814b004c05280508b5b003c92c44538e1231e21fac0e7226d099e70f92431981027e9218c0480273cac0098267013e168c1fa85bb1569027e229809e88b3065497444538f12114a22ad4df11b1114e4c0845308aa11640db85ac933f0ff4b4a499387864d8a4c0c9931302027c79585af0025027e7958013013e189cb49945493271e3c4c0cf2b04ce3bec55c496f875256c2133c52f04cd25ae1dc85ff867a10e2133c2670a4a3cacb16801284cf3cac009809f0c4e191446c91452cc21e242ff93491e56004c56c8f2b0bfe099c6df45ff813e3cac00986270c8a23648a2966111ca221422985d30bfe25ac5118ae892d7027c795801312b3189ca2b45ff8bfe1e3c50c49398aee413a335c3372ad9198e08d94f88a3722dc455409f84ce2a6c2ff8a010842027c009860b04ce146c22a85bb2a620bec5b980ff032a1e243c786628bff530c229409f88a6099c2ff85d5013e2a42331d2e91541114e22990f48bcf0d0c3a74453934a191c22982670cc6273c2f396f28cc7114c331893913020eec335493f86865962335c41b0cd6191a49cc6630c8e106c46c9145286a5bcc49c8637135124e61dd841b0cd723944428de08cc7114c331893f2de619ac31b896e8cd7106c3c7866b16e5179e46c91490c6e18ec4c944578776183c6e985e71d71114e3078663134a256420086270836374c8f888db1006114c4b5893888a7100410e80d10436085422b84530686238c4cf8e271ff92b06b2b96ac92b32694133866314162562558d31311b527561fe89d4943b45248a2864926d651524c9c267132628047358aa093ab0eb421a4997910a10a4a9183a924e119d6a7092470ce30c0c8f04663a1ea18f450e8267156214c45488627132e17241dd866313aa183c200864311b6200c8438ab48cc719c433186752336104ca59862101de2b0438c903925161f02558c53104ce152400990151522265c2e483bb0836150c558860d1ba623944428aeaa02b152450e4eb98802593241ec2a1107936fe3e9906486e303fc1b849f78842371c2d8882a93e7236432349ed865e107ca1345d9884617624edc3bf23a927063138e2c9377189c6f649b5883e5ae24b2d01920e60c147cd4371a02a4faa133cf2b002645dc13389bb081a26d4b4b87cd06e2259449f898113b6189c06f864511be2004a7f830b138125961338f2b002626d4b4b8371137627b4a75896493db189c00949b5936a099c8bb89bb127e27cc19d8f2b261219c43318a1d13aa149438c89db13ee3ae24dacf2b002645dc13389bb136a183c4f688db100636fc203896ba10e25aa6dfcf2b0026183c4f688db1423200ca6d4a0782be086a4f6cf2b2c72004a4dac51b08aa115c4da89811272183ca6d8dbf100603fc46d96df0a4526ee29589ba93c7101c84349bb99b23cac009826713c645dc50e8a1111b2236c8a491451006189c21189bb0842379c1198789032a176429889ec8bb30efc9c045ad8c6e1682133c6710cc6102c13386210b5a1c643e093fd2afd16b6b7986231e5645dc00985250c7618dc2ec85ad07ea191c4cb8a0715722364210819b2531284632296bb0c522842735c4211b8d259649f922d1cd625927fed4db13e5) (ReplayFast.packedGroup 6 0xf3405e4a3d80320144068820f0496092490682cd137e27d451a8a3d0c5216ec3098643235659fa720c66d0cca1b9c9c583cb0166585a6eec24d049e10341fc85f900021bfc3e086650cee1e1a52dc66d0cca1b9a52acf0d05264202528c11b0625285612582492171283684690b705d23df2501c0110032007c10680f300a127e6213840d2309271e4c6817312f926de0b489de930b473c9504723815e585a343c16b02da271a264c62d0336511a1bdc08926e90d5e20292f88443183c540413b849e092434382210eea04ec208837c84630bac7ac413b930a1c8c1ab8131027629241918011003e294c0798f58827713243438723130a0d5c1bd807f047a093c4fc921f13f2093c52489b705ae1074191813b04621ff24c2c72306f601fc11087750d0e0d5c1248423085610a4b2f8a6d13f226dc52483371d7a39f2391c37b04421a1c2648357026200440118249003e0d5439180b5140603cc52983e5031e2612501cf5506c23d6a391c13100321a1c125824f06f6004405c8a2f044239049b781b70e4610a474b472384921dd49df81310e4637745288109140628542d38a0c94a3294452d85a714a939061bd81310022006405c82490d0e0884125824f145e04c491b87231bba1dfc52a8109141937767c783611f110dee26486872c2d088634384c906ae08846ee8423085610a41bd49858022007c079933f01ed0dee098872307ca0dec332824b0022006433b801f0f0e3904b0b80b9030603cc7ab8f4d130a3d62720c24b04920b2426792f286f704c43918011049e092400f837b296603cc7aa8f5b1e9a3d3c1af89b69bbb08841ab81310cca00441268677003e294c0798ddd27b9294e106824d049e104c1fc42218d0e0d5c0988011049a00641278249003e3d9c72c903b200a03cc3fd92592056294c1fc82211f7e0d7c19b8a6c94a7092c80b842b08521c8c4c28f98936f27e40848a48930b586c17f8a4c8d0f04c4008801f06ae13241e083c507921a1c079802312391a1e8cd82491eaa199400880230cee06247a7868706ca1e1c7b3468793ca29b2264c357049a093c34384c91bba26145148423081a0fe24c2c35713ca132634384c90262004400f80f3130a407419b89b7145126160988011003e03cc1068687099219b4332824d003219dc1278249136e28a419b8ff71c82261452984291d163a441108a2706be3eca4c2c011049a006400f842b035e3a444c283ad144d294e512813114a53906098824b049e0e7491b842b144a294e391915d13e926de21190a48d0f132419996092e01132609884c906ae26dc6ee86870cda199433b824f144a10a4745840d1452279619b8f58936f04c4008801f01e6104c0988011003e03cc4db84c9866613224dbc20d0d0e19b43328677049e28942148e8a8ff70834805468786ae04c4008824d049e007c1918f5901e60834343842308160fe2343c1310022007c1ab83231eb203cc10682d70752093412784c91c8228a41ff84171bc221ec8a4886f0d0e0fe42158e7d13e91a1e1248ff70442103c7d9835b144d0d5e0688eeb06ae466cb7e43578d0e04c44db822f0e46036c06f835701a2004400c90211f1e04cc0848eef14a6270c4f287fb017140863438131136e08bc39180d1002200641e48ec701722794518c32322b9279606f852514a526de06d835701a209244db94fd13ca0f147fc82e92039279634380db06ae3bac068919b2c86279480e468781b60d5c77580d1085208f45188687204226de8cd89b6a04310a4125824d2336272c21090209463037c068824b049a5bf451889f5234e108451490219bc2211c43d49e5adfa27941e283c113960b9c4e350039d4a10e274bc39f0cda19dc3ca49d19222400c174902692230bbc1768ff686af0d5c1d4891101b603444e88411082610344e396fb075a272a4e8c01900a24612488c0df1dd604c41258011003209241f2891105924bcc26780b892230344b7e891114610d5e06d83a90496093c51794ab136e0d5c4e892370746270c3c493e693a33bacb7e80db0496093c51789b7049206540db89e50c5a27441bd81e72c2d274606d84091396106419b963704650d5e77594ab2dfa036c1d4824b049e28bc12489c7204202d44e8835703ce06dc0f789e50b663ffc1af8fb886af100c4db83a90262092c1278249246e1c8c4e1810905ae3e241ab8e96a0433baca5596fd0752585a3fdc24b049e187c3fd822b03ce3f6e1f2839c9dd73bac7ed500b8846102c8c24fdb82620cccb8084c98496402c1248ff70496404c143801100320a34776934d070a02ec05b934509923f6c811848d03e6408480f80630ae63ecc3468924ae03092c1248ff9201a0a2480e4eeb850e04c412580110032092477580bb099e404ab04c24b0492582480556ff88520c72b7ec0db137d5bee06d897cadf309dc8ea56f786761d32b7ac27b16e93cc679a8f30802b005400580f4ade7109cb544eb79d6e08caa2ec34b28b90dfe1a583c306fd5bc630a80dd2c495ba681e90350f3a40dab72c4ef0bde1592b6fc417064256fa754c41906563aa476056db8832100449589311266200c4198885043a3ab409a8436a7070b7c9c156d786065272b6ac19b0b620beab67c11d258d5b16216811b046d5ae630683ff2d6d5a8e30696b6ad4316fc22e86110ad954fe308953ead23))) (q (ReplayFast.packedGroup 6 0x148482b407980f249e47cd4079870a415c2848efd00de0a24128826b05fe017c1748f69007a180c09884b70a2e41cc358926f108a4af4175906f0676141c378906b0a1601e483146f18d1e1d7c37887188c07142477e82e91ed200f41c290570512145c0a590730d620bac837850701ee030c51945098a12412c1c290570c0619fa341c8ef2271142602c838520ae0a24341906b0d5614249378e0b20e614847cd45099082024c17482eb091a3da4284906ea4f30e1491bc51920ad19fe28c8f9a8c070bfc175906f0c0619fc835460380b20a24355849f0c062104049467f870a19fc82b4683870a415c28c8f9b05124e647b486832273145c83946838d624d9a1c2c68322720e1477e849320964e6490a4385a272123434186b700ce0a2493c904b0076123c8319237070a40f49508843238e0ba417593871ed241bc83b875f0a0e5b449c552a1a4de3884839851d1f3549e689c848d25fa1a0a8b4c51d20e544e623a91388d070ba48358f690d061234248933d20951a0e35b8067051249e477e9169012700bc34187ef11e2024c19d86daa4f31a0c35b828922d220dc44488f10db61d1483790791456412c01d81db04ba1dfc92cc7b520ed49567058f9aa46f052c90ac2e91ed144e689c905699f716747db8cfaa2730a2493c51378a320c5a0a3d25f028e543407c510f8f52418a876c7a9207942be2099650a0eb0dd49b2506780624b127e7c49d27b13d460a881cb03453d0e02093709e6b194c26585de9e5f1b6404585bf1e853af674991ab2b91393620091f09c830ebc3fd4b3d880221ec43e9149100619240e6821a8dfb1bf449d860b0c1e30aca5a8b3c942b10a450a49c38642270a54dc613153500860b980209c1f00e49774dbf892e3cd26ddc059259934363148e4c99f301649a4429b807e0a6a233ca5308cd336e007962093b7108c4ed4bbf89a236fa562c2bb257129ee0f493a486bb100c1ae4359880e0d621c3c429070d298e1ed95629493083c9a84a2d881a523a50ad581226d270e20b92fe9303103c88743d787ae54a24bcc0df29c92036150880c84bf0f3c12f4973884636ea49dc60b0c1225cc31b86fd0c1e30ac26e820d1276071c09885252c0633e405f864701122364ab394de92e7182c49d81c70c7a34244c0819b0c8e23648a495a09277259c09d860f0c1618245df86fd185634242948d0d12e633bc98191a51d0a05ec06880eb004e24ec66d84dd0c6e122475f85230a4a1c6c67c86d329be2414b7b49738c161bf42948d0d08320d0cab688831176191c2e2852519f1259ea82941c92a356c443d494b875e5a3a4a0c4190cd524ee1918ebc8ff73cbc321431394f6548a126c24b049a10a418a83130e362b12339c4292bb514f6b6b8eac804b00941e5853d0a6a1f4a059c06324de495483340258ff60f9429e8025128240bc49d80b30852092c80d86730cda0044011873b20ea0f044e18301031229244c481691f8525063fd853d0276071c33686650496092480d9009205e24ec05782cd1dfe1b9402c802f011e123470787ef20ea45a428b9058927719b43328a430dce41b43698531145924d61258a15126a429c14790e6926b0a2414f90ae8ff70924125828714b6404a059c66d0cca4bccb0b80b30dc9009629e86730cca009229ec13b0ff624ec49a8955080214f44bc841b12a210dc43d9149228a259c21589411d5a527c07f8f511295254609d8979126a255420d87fb1276100429e843710f645144b3895114c6252a4a8c24b049a211c4a849678ce619b438d873b293a254611e8940926b04ec3fd897913f2250449a89732c46108421189510e3647842dd896692a3103409d824b049a39043928315129524d63e7840d049a093c72e94968ff71fec09d8a53246e04ec4bc8955227204ec4aa8979241a25045299215126a52dc7e7895112ce1dfc87692378852252a876c13b12aa25e4339866d05fa0cb4392873b21d948561dd84291296457e196915f293d48362158a52a27325cc89c86ff22bb1f4ca3451398c4e28e23f6c6290fda55a285cc62729d142de306965ca11b189c4f64eb188023ac2840c3fd152140ae1ff8ea8a043183c89c501788364bc2805c40511c540161278249255d3f6619996288e67173c3994fcf8cca19dca5b87869f8b10443c34fbf882239927ccc3b92c553df690a8606931b0eec1d7898c9eab10649784f5184960934b7f453d879614f24fcc20f13f13bae008801f01e53af6ab4810927d127be08490029387270c39289ee9d2f100430a821a9d234c5ca4e4e5988564f3a72bc61315093906126824f1cae0fe26eec08909512aae1e096f8887f092c126843f28a614f253dc87b22924514528491193a23d94118c91104623d5253cc43510fe1f9c12582490b923a54ade87b294cf10049e84a519d5a561ca4e4a3d9e8e3fcc0e48fd893bf183c30589de899316dc2644a038b8638c24ebc24b049a10b452849c78c4e1f224cdc9d713363a4c53c49a18b7a4a62343c687138e26824dbcfc51ea20bbc7e746878d0e26dc53d45f98c42089a29ec53d066e0ce44bc453d92aa0cec555443f887e293419c8a66887f0c841928aaa8797108c1e5428b84960924845828b21750f2e008824d0032093c00f840d14a60fe42fc800100a2280c37f80fb1c061f04b4b8ddd1c8228f421f853d0796) (q (ReplayFast.packedGroup 6 0x1e480386952609051e02b901903e2045481e804f2096015c80c8147052e3f0414690070586075402c8f2b0d0a0a4a146c0590d1a0a347954297822a40f402b901927221a82149d31920dd075602b901903e241cc0a38115207a015c80c80590122401c9c88fc125ae1fbc420829a828f015c80c86a1028e3fa408a903d00ae406402c804f209600c49c882c31f8207248168293012a1fc43f791ad10821a2467c907720e60e3c98c8f69242641ba0a3c115207a015c80c81470122401c34a82c3205a33e48398759240d051e831925b20ae015c2cf9018822b015c80c8059009e412c018829703aa045442487f3112e38dc04a9063039e3fa492d814683ab013c825803100ae4064249849d20ae418c92d85191fd240b471c8f9a822b015c80c8059052e0a840ea90570a2e0452150c1d520ae015c80c852120e60a6e67c902c83ab015c80c8297247d051e8fb9056822b4064839896526f902462388057809e412c35f8057050e0afc15c82bd1dfa401c816903d006202442468493093a415c831925b0a323fa47cd81cf27c61fc48e3938708ca4e2c83b4091809e412c02b82b9200e40b415f8efd0122415c1748f6900620a1c175906f0a0e4acc0a3907312423e6a048c04f2096015c15f8efd00620af481e902d0572401c14380910fe2471c1759387145641ba048c04f2096015c15f8efd006240b41438dc30cfd015e81681d5200e024408a8efd009e412c02b8fc1026e0a747cd851920ae124c02d82eb107a1814837903d20ee1d7c53541d58122045477e902d02720a82048c1d5022a3bf4027904b00ae3f0401c902d05363e6c02a82a7111e1fd49f18091053a124c24e900720ae3b1483142a7a05a0a6c0ea81151dfa015c7e086bf009e412c15a906f250212b424684cb207a081440682a715ea401c445814c856b045477e829b1f3601540ea80571f821afc027904b0d0a4f2c83184cb24c241dc7078e3d09d60ad214dc1d5022a3bf4027904b00ae3f0401c851920ae124c02d80910fe246b43449077053641bc17582ed056b401c150cf69008e4e4a14dc6911c29075608a8efd00ae3f040ea81c9095e40f208ac1151ed21afc81684cf250223ba08ac06d099e47f202bc0570d7e013c82581151dfa0a6c26584b520c6415c7db805b072240f47c682a1200e3f3c83b869108ca1b9a08ac0570ade2efc267892920c6240c7db4057822a4e4480380571dfa133c5624057809e412c01d83911fd2015c23c888f0fea11949bc9063093a074415a809488cb1d7c232447988f21d8c83c4479809e412c9bc8478895b013c825875f2a9611e653590631c1a41da232d06f05d640b208ac11505371afc7c6902d200e4a042854115822a12d482b4115822a3bf402d848d207a013c82584cb20c611e44498899235a1fd47068e3520ee4eec8034115849601b401f952f05fa045448181550536123425e80270262044c82b80c31f36018444a8478822b01b4a97842926c60e84267803f049601b41a8802707e654bc2148e5b2602405408a4273858a1a82027c04f1dfa130c232404f84e641ac027900709824e82150c2a72059013e027827320d61a4c02682a10962415a150c2b5009e09cc83584c520c6125c02d8475005e0a847f48fb703a24ac2150c6032032013c139906b098a418c1c8903d054241dc2609396856b0a7481642a18d1600bc71a836105424f02139c04f08ca09cc1b99077097e19f2139c5030a023da48378a3304e60ad480c427388ca123402786ab04e614243f792010de212fc25685030a02418c82b8f6920de4b4c1778fe914f6401a378d3b50d41142628486a18c06401a284c465091a40b46dd8f690a064ed2139d02d08ca123481e86cd00fe013c3508f6904e60ba415a900684e740641688273200e4eec28446a191da40f215ac04f0d420ad4378903c91db013c28183730a111bc6378910e856b0ad49c746f1897e1196232804f009a40b4a20850a8cfb1e8c83144718c064062232d3a1200d013e027902c870b0a1c1548464809f1bc480386a1009e482c8e4906b009e418c378900708e2111c1c24471a55e41aa1c2c7a320ed013e2388f9b246e3bf48e4906b09320e1480c805905563f0401686f1200e013c83787451c2241d4a9d404f809e4724835955320c61e8c5154385a39241ac1558fc1005a1bc4803890120de19f43a2838520e61a944769057093254ec02d86db20eb04e447a8f690fe64f5496b906291db11c433f4385920241bc8e4906b0de2401c2388f9b1f820c4415a903d070a0aac24c86a911da5b1a705d03d0f4a28ae92c90789203472483586f1200e013caa990630f461ea483b903d056a41d2378c2eb20de0ba40298f6888e311c480382e912021bc47b4490188e20bac80344af87223fa2238cfc10d4212bc019802d1ed23bf42618470895f12bc77e86a1098628ac238906f05da3da2257c6a1009e47248358fc1026e12bc0ea81c9207a3fa41c890191c1621243f992a7120112be155921720324e8493c9057277a12bc15a92afa1da418a93cd3a1091a0aac9f187ef2402015496c5215a42a401a8e4d02d273213047b4927923924a861749006a4f34e647b4850111dd28ce177900691df0bb4837446588ca40f2378c05320dd180e03c902c8a131e9483b40798a123bf403c904b1456142e175906e870b) (ReplayFast.packedGroup 6 0x48344df41d584c228a40f889d7144a105c1ff820703aa0b5cab6887b10fa21bc401826f0c2628d2137c24904c207c40ea8ff7205e093c10e821b13a2057c1ad87b70f6a0e0c513426193f207c60f883cb145107c64fa81f10642093451241f193ea18bc09d894707fe1064125843710f645248a28a510f9228943928537148507565148fd90642251c4eb8a2482ab103cafe414985ae54ca0a3c3ab2c550476077861f0c76047473f412b8b7654c208ac01100460f040c59004819f0544019804e817b266c5664091a28a45243178091046502ce3c7803481330654aab4091a87e379a030c2790255015e30e87c080830b4402082ca809f017406287dc806b40b4030805720d6013c8258035093e3bf4248905700de126c831848d0229018602b906b009e412c01a849f1dfa124482b851720e6123404c806f00c240f40489007205a1d0c0598845257a1e9483c90770f6a41bc37982ed1ed247f415b9289203102ce02b906b009e412c01a849f1dfa124482b8091200e40b4020851700de126c831848d019e162c7f480b320320adc6fa80bd13264d2a067c05720d6013c82580350922415c2468dff2032146492a409180c240f401a848d009e412c02b906b0922415c04c849b20c6127c77e844b1cb6090401d809103de07d47f48fc102a20a8c1af88371076210440593692552406410a8dff0a32143c8168f9b273a0ba402e8f690faa00f40a58505018603d2048c035091a013c825805720d6124482b849f1dfa01bc56c8f6905d240b2030c05720d6013c8258035093e3bf4248905700de126c831848d03f22b648168f6928064a8201ac035205900deb2a891c806b013c82580611dfa00c401b805720d600d447888f524021fcc6e18f9b0a3a146483990570d4a38aa034d6e109ed00d601b805720d6013c82592cf20e6147402b906b00d2418c01a84b320ae1aa4027904b00c23bf40188037276e3e6a034c03700ae41ac027904b259e41cc02b804f00c200d42d1851709a5018601a805720d6018435484b720ad0186816803500ae41ac030874520de41e426690630f464962030c037009e412c02b906b0d021b6c027904b00ae41ac34088f3235a23c49008037006a133425b906320ae1e8c71192d320ee3f047f481e706f2055441f9006806f015c835902d05560a7c1548efd200e40f4223907700ae41ac01a84cd0cf900d603490570132013c825805720d61a0404880371dfa051c83b8061235a052483780351ed2075436d88f50fe600c406741d580ae41ac14382ad054a40f41c79006829328ac0a3c05720d600dc77e804f209601848d68e0d0f4a1a24831903d20f23f0432981f70bc1033e28c902d1b863e6a04cc05720d61a9489c409180ae41ac03490570a2e41cc3a1902c80d340b402b906b0d52013c82580371dfa00c403091ad11c213a4155865720c601a493d873d20f2194c9eb854a80d31aa402d88f111ea48043f9926d275615bc95b4061a05a23cc44987f1009e412c01b8efd0062015c83582ab259e370c8398f9b0a42415c32b805b0d52418c23e93ab0ade071c2ef865320f100de027904b00ae41ac03490190132415c35480cf205a02440a38037112623cc9679073062241e47cd865300c24db423e4037809e412c0488069203201b40a392bb1f82033c02b906b0d0246b48e3868920ee052481e81f9088e2eec01b90068293015c83582a3200e010434f8264828f01a480c902d00ae41ac15b900705d641bc15d8e0a8123015c83580692032418c04882bb21d9024681690630122033c02b906b013233ec9ac90ec819f015c83580cf200e0a7c81640cf850e0264034901900da015c835804f008240b41548385207a418c2239359158a3edc2ad859d1b390266034901900da015c835902d0132033c08ac29f070a010480340cf80d240646ff80990b16033c6fa8115200e01047a1899304c1045604c8069203201b406792bb1f8237d46ff858b205a0ba47b4803d177240f49b19384819f40b40349019056e401c1748f69057640f404c806d00ae41ac027904b0a2e052c83992ad259e389c7e04099a0c602640349019057640f402b87a920d502668169063012201a480c8dff0ade4b2c036824b009e412c02b906b0d02396c6fa8429017a02ec0db8993023e3fa42cd8f9b00ba155c49280271f8240540674091807a010490a407986a252b2034c05720d601a414a902c80d340b4034905700f2495c7cd407980ae41ac027904b0d0240b403490571d5645a2034d02d00f201a47cd4079809e412c02b906b0d02017c3414069a05a015c83586ab009e412c2909073259e0c0413788f080af015c80c86a101221ae483980791dfa04549af9057008201a426781490dda3e6c816875f24fa1abc837409180f23bf408a935f20ae01a402b9019009e412c0489391088e02647e04091812240f204cc09920ed024603c8efd022a4d7c82b869500d2015c80c86e720f21d5c839902d052247d2034c11500f23bf4027904b091a01a4831848f20ae1af404890070d2a584c29b86e8822b01e477e805704e64062034c0690122401c02b80791dfa498c1d1406980ae406435080791dfa123416381f900ae406434a804109721bac05e90570d7201a481690731f3623f4aa5906e80f3015c80c804f2096045481e81470926127482b9063205a)))) (q (q (ReplayFast.packedGroup 6 0x43dc3d983c10db228da33bc41b07762baa2b6c56d09d2130c33b86110d051a16821905b250e413a341c52d08965434236853512d20d0c80f467f8cf2268a33ec53d134d19e62d185d10a7a2b5a33bc44b089e11442b6862f041221d4453870909d919b603780b88ccb1bfc3ba90ae8b3f13b428d85628adb167c2b6852d0cca274c11e89c5065a1c94369874d120a45149bb94fd13cd19962cf86578856119a302c17b0359180e0b68e948b3f15b44dc84130a5a281430d844b04560344384833909e24e3443c890c8b371b4c251456d899615b429a89428adb1004265852d0a6a257420d86d3047a253419687251d1e10da261c4c30ad915fe43d94d2898718bc104852d08961144226844f0986274c4f0861110e621d4498889b114e5274276873f0b7e128a2bcc34325e1130e30a840108320824228844f10e621d44988883114e10dc261949c8adb0824228844f13b215b431788731106288a2b6c613158515a62d1853c8ab70eecb78453d88361412290c77f15c5142622584510a11142e225845112d224dc284c61302d65b64a79450588a211343c794350c56231a280c87110b913ae1bc88c10af5132e225844f24ca1854a0244c588a211343c7857e896f18bc2108dc70b5612da261c44b089e1d0427644c187763ae225ec26b0daa021c15844b98412114422785f1106a08ca25bc82f235211f2258c4b106b512d63168451089a1e3c258857889672a544ab94b5139912c68d4892d2d1912be30884ad8a4e2b2223ec451089a066c2bd4479810e0ec40f2447188124872232c5690bca15b2223c7750f6510fe323880529fd0f8e1a5944307060f049e443cb867e10e21ccc42904ee0c5418983f30752487a1cad149228a14f21c7c34b15a10e1614d91ab20150de6227845110e10dc621494c086b717942f1878f0af10c46209862107c50b363a6919129390b0e30c87c0857705ec14541db80ce123c359927503b50ae631a826109ed0ad63af9194855b0ffcb4e42a988520f14a6042a78daa021c1de834128621d340f1814105660ac43d987b10de61c8402e868b0ec90a8e2118de5298a09dc1f987892a9a0c52150c33b0fd2213c40086d5010e53fc1de943105de0aca14fc40b2ab90a6e3069638852f104cb1d4295adea357a13ac06704ea47da149c293052a2e5c0b98bf2852b05a40b68c5e852731145ec816b1ab509b617f805f04d90046008932c852300449b5428d80223822145c011139d004e0088012851300444c04279802248b2094c011025109ce0088eb484c3004490d41ad802206b2127c0112281093600891ca8497004452e424980221faa118c0110e590886008913483e3004452441d580223afa0c9c0111d3506260088dfa828b0044397413b802243d208ac01120a502f6008819280c7004433c40278022009a011c0630d69007e1cc87bc8023004400f828700461d8c52d4023803e092c12490128033094c1b440118796004409d8955003e006418f8a4d13ae09344fe401980220f2c0a2813b12aa19b4332801f050e24d437580b1131e075487085c3152d00460a2813b003e0a1c0088019004602dc08a828b03e602f2011c66d0cca007c14389350dd605141e58011004602c40c4828b017a0f4c1bb8e010315075600f8145126a007c143866d0cca3a620c4c331003d051600f824b049252bc00f824b028a0a2414e8f14828b007c125824914a904561e5801f0662255207dc1cd03ae3b9205ecfd3003e092c12494af051624d4853908b050e19b433286eb251a123426884bd2192438486a931300ce1adc444920125a61acc7f7839521e101461fe965a804b107c8ac401f803e4834028401f80a2007c0128a52803f0754028801f0496008c124891d017a0b24166907b0eba55ba05ec023003e2474a59815f2336104c1e5824b00220064127824907820b2c1be86e30eea4e5c05c8543028a02f4a348751062e045473a80fa822b092c54b8a93151a293422e83711f2102f61258249059604ec0f887cb0eae0c5c05e89fd131e2a5c551862f012223644d040bd81f602f452f83ff077629e205ec24b017903ee1258989017b0c849f5401f88261884332824b0cee092400f94cd0f0e42bc700953d0eba37a405782cc80a30f2c130823100a203ec05e89e907fe25f41dd8435110622ec2e489df1ba502f607d81d504c208c402880bd022a263205ec401031210dc43e8803205e390c12482732b7e02f414689d12c4a09e4110428d8e2a1edc012918484e706241e0901c831304544c680110046062419c8401049210d46f7887d100602f41398a81150e183c38a89d12cfd09ce19c824904f20ba44e88fb10e2a09ca13cc401086a21f44019625042e183c0b489aa84e705a44d840fb83aa098411889cb00a22a8c307898f049617243138b731bda190c3c78a6d11b22a741e094fd012227f2028c0110046007c02880fb04e6009421f8e43230a10440c486871f6509ce30c86650cee1f2c38a926b04df3f143dc405184de00640288249004a461421f902f1eb21edc4e8426f8f9609ba118c1d50cda1994125824907920b2c39195d504923bac118826f04e61d747b2427384921d844e8426f8022092400f902f20120ba41758f6b20e21c5407d4261879604ec0f8c41b12aa108420f89fd13ae29320eac1d50276251a0eac1f103aa) (q (ReplayFast.packedGroup 6 0x385c25885a7155e391c9ca44b180065aac3ba8e030dfe18ac002844b08a211342278563116622e445f847d115a15ec10484ed032a4c9450444ad851a000c002844b089a182430884ad0a4e276498196ab02be1dd4257c465116622fc1ad44ad800a1844259852d0b4e274ca588aae851b000c00284eb0982279c25884af09d6000c1468a1704124fc4068844b08a2113c45288ad09de12b2260c0050c2613ac2968ab70006112c22885bf2d561dd42b188b91142166c26044b38f9e000a252c5a907bf167c1ef850482ef26e4104859e8007000c0bb8991094a50844ff44a58006108433c4177800613ac54f8177139a081c002861302d6112c2968a8f0b4e11442b288b308fb1144227862b10e905de00284eb00062a7c2968a8f0b4e112c228821502ee11f446088c5116a22842b28611094a12ca23ec4eb00062a7c31580050a5a2a3c2d38451089a11f42bd89ff032a18d489241778c360014001815f02da3984537400589d62b5c0bb852d1566283c210800482ef05dc34384b109d64c94146819513ce13148d4892d047a4ebc4e2468780062a6233ec3b50f5d19e62758a9f0a5a001454744b189d618ac31789e7051a285a0bbc00315325bcc33c867d040e11340bb85b30b3e149c2588a0882ef14b433e81768cff1b4c3d5467d840e13ac30a8ad70cfe14b4228844f0c56167c33e88710b66065449593252d1a281233fc4eb000614b45478a9f0b66167a33ec451089e18ac46184c48cf313ac56b459f88a21134227862b0f1e233a253c62b094d001e228844f000d13ae2cf867d09d617442d1844b08a214d44b489370c2605ac2b288bd1052278a2cfc67f0cf2167c4f046798cfa19e427585a308961144227861b27e24c0c068815f0a6a25a4342c6110d0713bc28d85648b37112c226859a8cff19f433f88b911421a0c342853512c51a1633c867d09d6168c296844b089a51bc4ae84a30da614fc4bd46838cfa1a0a33fc67d0cfe1a0e4ec8541127919fe33e86790cfe2b0ca3789688cff19e430d930302be13ac2d1844b0cfd19f633c84eb0ba2168c22585270d061a14561899d094a227445a867d0c325aac4ec93030eea057c23246858d0619e427585d10b46112c2cf89a3094a2274454868513c24fc406884f10dfe380a342c44b089e037430a84ee8d07149c2968aaf1566167e308867909d6168c2258451089e380cb5586ff0eea167a33ec6130cf213ac2d1844b08a219f42b1467f88ca19f63ba96aa8cf313ac0018a990a5a2a3c2d1844b08a2113422794fd13fe08242998aad0c5e1b4c251889b10ea18442938a948adb29a46e587b889d715b400184eb0a662ab2275c73d0ada000c2968a8f0da613ac2df8a988adb18c426144eb8896113434244c38c321f3c32a44c18a662b9a253c451089a13aa001c527098615b426080030a4e106c0028ac929fa129a2b6c0030a4e15b426094b302be106c369844b08a2113456185bf0946226c44e88a3228a22d4442856508ca0ab42f1879b0f8d196645784648adb130c26586590ada2b7a32cc3bb075e26cca5b8a888adb13042df84c3099652d44bd83372966057c1ff841b089609c421989b310fa52dc45a8a890a171dfc23244cb8f9625da261c0030a662b4a260c52d000605da253c003098628220bbc527155d00162d98504800715b429684c1094e142c31a80030ada00140bb87cb0a7a2b9c11c81b10fb619644f884cb0a6a25ea32cd19b2a1a031c0d641778c6a000ca2b40058a160014001850b09d214b422594b323d6410a002c0030ada13a429680050a9205dc265897f08960224821934f1de9142e28585bf0a5a15b4260c533157d129e26084a70a1715b42998ade894f129c22784510a160824308862f10ea21ec29685bf0b86534c4ca94b714e5142e2968658894f14b42858679094e081c3088451089e18bc43a881f24ca16fc4ae46798a5a19e2285c5490a1519e62df89d28cb316fc502450b8ada14b42df8abe898315b4228844f0a662b7c5108611041218bc43a881f0982387c4f844c188961844228844f041221d445995430ac9129e2658942894b112c22684a4800b00144f840078c5e21d2001c003000e168c2e894210a7a285a005c46d08d6002cb32427181123a52003c0030836168c2b6844b08a2001c5108983141e1f2c28483bb0c2226e41ff8e01086a1dd4b1a41778a1624f2003c52d1df500164d9850915bd000e31782090836168c2b684e90a5a112c2288659089a113c25384c10c361a1c43a8379097221ec459892b105a5274756867f0aca057c00185d1243208a49dc83fb208210d421b82711bfe403a001c2150b46001c00280030cfa15bca6981771012068a260c4c10c2a18444f044c1894e18bc1048451089e21d41bc887b116624ac6f385a30896114429e86830ba219e426089e68d07112c22889a312fe13062b1879b1d71129e317820908a2113c25386830c2a21d443d84c08d0718bc104841b08a2113c4f08611077621d443d8aea894f14b431782090836168c2b6844b08a2113422786830d0e21d41bc84b910f6226c459892b13aa379c53e8a730ac615943cb81c9094d1a1e274852d0896184456f87cb28d2385c82646838c3614b431782090b4615b4274844b08a2113c207867710f621fc43a87e70c222b7c55983bb0f9651a43de8e170eea) (ReplayFast.packedGroup 6 0x286c6fc8ae10b52167a226c003000a184c226881f24862a0c1e6949114c2081c228844f0c5e21cc49880c1293e1f34576444d800600141038007143611f46fc8ae086f31b5412982ae869f15541a74049882e4f1a002c00300920de450d89eb000a2b6c2e185a9135a2b84a5994cd089a057c0bd8a8308aa1dfc25384b8889b0124001800515b616fc55d85a915c2170c4d68379143627ac2d1919b296653340af817b15061dfc25c84a701e212b4242859d0f22000c0248adb15061dfc00285bf157627ac20986210b46112c22689a509a644041b987868973112c228800727b50de6024800313d6001456d85c30b5226b457094b3036206040bd824c800f0824003417781a2057c2fc4011884e18e40088a4480eb02a40d480a1004d012602480050b762782024c0050092001403a817684972544b52407580ea129c125844b089a52cc8cd817b01e2121428190408497112c22680532966466c820817b091203c203ac0050972014c225844d2966466ca86817b049608e4063802700ea4102125c627049608241bc88db2c7112e600284130c42168c225844d2336533424084b90496582c2aa89a5208112e63138209084212e41bc819512564d542ce44f58d7613161b986e68983140c2394053882613b46ed80530bf111560da8454895b028c22ac0f123350f7e106862109ba181c2ab85550826120424384890312376c07885f92346060c34b878681e303ac078802686e71a4434790ae80931724024424b8b76283a0bbc5af0b762b5a077c2d7004901262dd89a2800b05dc07780050496189c02440ef87be00141258373096a11544c18a0f0c16189c225845128ea03bc46d815f02da22d44fd85630eea372222ac45528de5a5c256860b15be268c4b491470c8e295c46f94bf054224ea22ac4a709590dce1ef80050c4e092c209845502be13141b980ef2bfa13044b444ed809a4e5ca2090ae86e7057c313800308961144226844f09ea183431f88d911b621d445484ed0dfe42bc1b98ea124d23a7227ac0ef1585131622a815f000a189c0778a9888ab52cc12543df8496001431383df2a8603ba1efc24b02ee00141ef862700922a64a59919b2a1a115425a8a0e88ab092c0bd8005095a129c0758027095a129c31b84dd0912115432344c187fe13021efc0050c4e092c0bb80492966189c0af818301de29f41fe83df094e1314260c41b066e5a6421b43df89ea53f450740ef889611441ef404988961144a59815f07be2b5a002c24b02ee000c5708049000a26b41dd83b5154a4ff454140058c420124001800501de45ac54140ef80060ebc1d98aa528c228fa002c00315da000c077897504f62b6c22594b3233654340af817b01a2001456780eb004e130423288b30c6e06b426e848929be286a260c00315061dfc56d40ef80062b6c2258451089e52cc8cd94b502be034456784a70aca1c242604049800653f450d8049154a03bc27ec3ff2a4503be00194fd1436104c310862f04121144227887b10ea129c115800329fa286c0248aa515b61084077897504f652cc541815f0a150126001820d0816146c4d686212966466ca668049206a0f440f98a3f27f65b32024c44b089a07dc81990310b02161427e80488a3752cc00194fd1436057c56d80030896114428d8565094e51bc4ba827b051a2a0a28dc62f0412000c228844f116622f48a48875103a129c0f2946f12ea39f40438a61297e28fa285c44b0a09014e02990ae8a0b0ff43bf865908691316a5a8968896b18e45228427233652cc008c01109ed12b6228844f041218a4997424b800627ac25a800313d6189c228844f098a05dc4f394fd137105de12581771372530c25641778496141411781768a0b092c00189eb096b182c4f0424b849612d40018acf0a1618840019303234a2b6c0af80d1000912d6256824b096a52cc312844b08a211340af818102f6129c5618565116622fc2bd819508a2113c1268a09041221d225ac6250896113c30684b5233513ae1d78a82896b034427544afa966466c074950d0c09129e00184a715b6184456744a78c16183456144a5885a064c11b424b895a187c8b594b302be092c25243df8c16129c2b2424b87be141425a860b083e092a252c0030896113456d8a830efe12bc252450b8a7a2a92125ca0f0496295a256c4ad000626b41ef860b1345045e08b94f489eb114422784c584124cba258c42b2aed12b6258819b095a131429e819513fe10ac9a144eb89d618fa262c19b098913ae7e384ee898b0654ae68a0e896312c422684510c4a15ec8d488dd0c8d12de3ba84b38f1e19f2258c4ad00062b6a256c003096e12b44f58a1b096612c2260c51b09e912ce209847308562342239c4130c4201242fc804d06e611cc34c90ae896315bc001844b0bb6410a256c4b10ade12b2258c60b0b3d12b6001844b089a393c725966b1c8d129e45a9202851b05b428540058896114422786848007000c002844b08a20a3425682070c2611f445984b10966169c25385650ac606540af81730eea4c946e489fa8967000c002852d140a4c940ca84a70b5650844ca44b1851a18ac00284ad0c26081c1bc882d08fa207c25980030a5a10846e384b1132a490ca408a72896312b414680050c26081c2d3859e895b149c256828d0c56000c002852d089611442278e030dfe))) (q (ReplayFast.packedGroup 6 0x1cb605f86ed29091c8e16380be8de34134375c65320851b8e2978d7a8d6b064cac846b3866e5972357c6270cf91aae2e48aa68d5335cc7498c768d432a847ea81352bed1a7e2de8d408d330cdcaf7468b8666399a344cfed0be119f62e494ee8be3176c81145858842082473e810905ae386c3c4931e8a3756c446c42b98daa52541d9886c80ef176403b89da818f186c9f78229008a10ac15c80c72441113e2118349878a429212dd5bf0e12039c70f83dd1d7656a2067c25b019e2cb43138b870a36096c3138b87019e2cb432b8b1906922da420d942717010d2612d80cf165a5bcc3138b8684b7033c596825b170e0d2432b8b188693033c596825b170e5bcc5b48401089e2e241a4857b88360cb489e8e2c889f033c596825b170e113c28dd4211605113e12d8b87019e2cb4b798b6908360eec6f7853f16f511361dd8ac084b711345b4851b1712096c227444d889a033c5968569884e18ec14f8297229d14f61dd87fa8a37113428d8b69019e2cb42b4853d06420d2229ec44d0a3659745b4451b819e2cb4275c7cd22f5113e0678b2d067255b421c841707720eec1d78b4f167e2c0c93b8b5c889b2c6420396231632033c596844d0c86530c987444d91b6200ca618b03210e2e021b6c80311b651d21a4c23d169d096e44188bb0899033e001836d019e2d3c3178421041225b416b84eb16d20ffcab6887b10fa45248a2886f10a6568475687c70f92527c0a9810d02161ab43b387271712146c310841304b60d245c387cb0a4e1efc5bd86ff13860bcc072825928b50d261b684eb089d096e001896d06921f7c3f088cb04b60bcc385852916f5146e001956d110622ec43e880307fe25b458c96df16f6149c5c38eb12c4655fc961821d101e03843ec44eb819e2d3c16b836d0c5e108410484eb1712527c392892b125e483c012885f032a03fc184826b169e108cb778b5d10360d141d386c127d513ae27580cf169e14cc5c3851b16ba100cb4b8b7b0c1a1f34a3486ff05ae0db4317853d10a22364179864304a64c3ca308b3e8a7b1f342758e01019e2d3c2998b870a36108c5ae840305ae1084104886f068a47b41e283c71c262cfc98782530bb6427228dd69716f61834310916b0a7913aeb4b8b7b0f9a17c458c436d819e2d3c1928321063e2e245b4836d167d033e067867d09d62d7420195af16d20cc459f8277075e0c4a275c4eb0a362e2419c8b69084a15ec2c28b868a3713ac209851b16d20cc42bf8b3e8cfb2e2419c833516d252fc59f457f86960f0490f44eb89d62da433e8b5d06622cfc2bf8687a2924514342c27714a119f658c84eb16d21004208833906622e2459f867916f654f43c18785028a0e6233cc4211bde387c1d495b1103d17c607c8dea89d752fc59f941f0f9a0cd45c440cf89d6033c2f88b690c5e10845ae83fd086e21ec8a287c90e36452475680ff2b4206543e38881109e21f44348853082618843c483af29ae462459f865984d60da612982af0f2e5254ac483688be3033c2758b5d081652fc59f85a784a6167eaec8ff68b371f44b6540cf800613ac5ae82fd084225b458c8405019e2e1c2cd8b69086e21ec43e914910065684756852716f6185474b910502c605bc027459b819e2e1c27587cf081a2d74a5f8b3f0b03500448940cf89d62d7458c840505fa10844b6860f0b022da421b887b10fa452440195a11d5a033c882458189d62d7458c862f1bda2c0c21294bf078e2cfc1d9858123da0d14aee8b808b03207c9218b8089d718bc21084eb041a103c2c08b870c3652dc581842906964a0c1fc82d505ba16145b48dcf07760ffc43d887d2d4e560c75b914510a603fc38d81950f8e1e248c48283050209e408a82730dfe0e0c12895ac8b0b1f3cada458189d615ec227cb690842113cab6457b8c4245ac987850b0ad3182c5c0444f910622ec227451b8f9a146a29ed30f0a15146e1df931089d713ac58c450b88420bec2288b728a1339b441c44eb80060bf4210896d09722da4200843710f621f48a488032b423ab427580cf170e149c5bd8e9701c6054402740cf8006033c89844eba20a184c5c044b9877e564a253c25106dd11f6416892b1bce1156ad084518f1206542ec444f8c4e1136a3a8b8088971f343aa4007815e0802002c69d08d5000e0018627000a183c228844f2a163cb2001c0050006001c552844b135a2b6c2e185088897000c0038aa5000a112c317862b14362b84af191b712ea298472280490a522b3a225c44b0752000c0038aa5089a0012225c003000e2a94002844b147e0ee4226c44d10f63ae2226c003000a081c228844f08a9112e00180050896298423e8975015e129c50d844d000a000c0038aa50802106c1038451089e21d443985f110f624c441a84372cda1f22253c003000e2a940d7842b29ee080c2b48ae088fb000c0038aa5000a100420d820708a2113c195843710f6115643a844d8c262b6a225c003000e2a940028401085209dc226897504f62a0c22583af1436560cae5871b1d651136001844b0cc6286a225c2770006001c55280050802487c189834b09d5001e0018adb0006001422584510c2611344d6816b000e25d413d8a832486208c45b8454800f0014001844d135a05ac309844b08a2001c45984558b861592003c003000e336450d444d800a184c0018207089a) (q (ReplayFast.packedGroup 6 0x31a42008343083610dc440884f10f645148a483bb047a156c3178eb71d5a379ca4e819501fe12f2282c0cf030213b408380d9083615e411e8c1d144621ec4409149228a1fa475695a11bce03fc0ca8789293a1c6cadd8c2d0e1250c206cc0d90a0a2ff4a66852d1aca369c6cb83af29a616fc3bf86d320a9141629684ef0a0a1b3c5fa8cbb1aba18bc1fe83af29665434ac1817b0e362852367c6cf0da613bc20d8343199235ac31782cd07fa0ebca69871b2336453475b887b1102034407f8195228a20046f381430f12022cadd8d088d9f11742df84730de11416a5b8bf508e6231c60140d989de0d0c06c8cc30c5e0eec6e7900310f6220407f9149228a213cad0949d1bce065425ec71b0f124624add84bc81b313bc20d86cf09de104c20d820d06860bf428283bb087221f4440887f10d2200442787e910321f9c2e180030e02036412382d914fd1c062e183bb194a321c0b682d9285a09dc21481e1068a4c2a282c3431b9e21f4429834308520d2c28246d18e361e2414091888d9f0d0c6648ad501b114161fc83ff05aa21c2277c42d08cd041e2768181019e20d40838daf1a92105c27792f118ed13be0b084390cae21eca938cd082c30ebc1dd8d73296e302a083c0cf106a13b40c0810702c231a42008d3b082e10dc458887d100650845fe94f31b4d058608380cf0302195c4584107819e20d42768181020e106c2bc8c3d228e30740b094211739058620d8579187a1c946e788810fd21d34369852d18c1041e0c084ed019e20d4067841b020e451c52c80d917a2533429694b31a3a35042828d3281b318bc1dd8dcf2d4e21ec4408105020245248a288010fd256843e48de70da2065c390871d0f161edc3b2808301b2050a083c6570836041c5d894cd0a5a52cc6528cc90a0a32ea083c657192e1c94509841b1b9e21ec43e8881228a22a440087e91c5a1f1436787010da21d342f685e30f161edc446919b01a21d44a8f814309de00b408381032d8205843b247518f1a1e2c3928dcf10f621f44409145115222d440087e91c5a050c39787010da21d342f685e30bd61edc3a8879d09de22342b392848a0b057c1d785bf08ba1412276c0cf1b22360c0c0883b0e1213b462b8e1f104a1fa49c687ac89db360c0c094b30a5a13b46c48d7b118f16fc22e86f08f5b14b46bd469990a60f5a0c0c7ad0a521a646d680cf04f635c46c78181279a31d232cc80310fa534a0c0c6991b1e033c13d8d7107fa1eb420986210302333c20c8337118e351c39a862f11960ebca6996a71d6e21ec43e888101fe06548a28869109e51543c494d72312196468748cb88320ff44288853229221f4756843101fe0eaca6b8d0e918f106413d8d7102120ebc47c8de0830308f420d8dad019e09ec6b88d470656060406f8c09075a378444088010e5e14bc6d148c58eca2122452c3ad0b8605b428246fd9f8e13c2371cfed154d1a663d685290dc61eb406788c50d32217435946998c42104c20d8627019e060434c87350d66183466183372ada21ec43e8881229245144298869109e08d4324966101fe06543c4899329ae46246b286fd04d60ebc1b446998c4e1a6485b88a519850606310820d296618ec0c0860523360a5c96380cb02b638043b090ae918b1b8c31380cf118a0a6c5fe89a11b4d231620d88c391ca22ce442866a88af172422b48998776211619589ee8dc71eb437188c30a52188420980cf1b060a6c46c88db11be45248a2885310d2213c4228cb11a1a3ab4ad0949d1bce34a407f81950e361e24a6b8993231233c46a9826b06660ecc1b448458c42104c74094f88dc71eb429480cf1b062fac14d88df1002397c67888d90f5a1b8c39a8687196204b4a6b46e3819e2fac14d88df1002037c3d686990e5e1b8a3d6c845019e22cc3d688991b211eb645980cf118a0d0c313965d29da1eb2462c8b31187033c62b88c18c4e53b245ed4751b6922ce3e994b10fa63804a3486971166083438c866f0dee10a49ee42598e0e096417a425784ae09643f048b98c1618346d348b3819e20d499d48b19986451c69d47ad8c1631ba220c6d5286211043d648af917651d2452d02b1a75228e0d1889b9022002244ccc77112b106c30791cc91271f4ca58485987fe183406f8709112a20e42f684f31162221442c8892912b0ffc46d88e510a62214449c87107ba5a92355c7d30d55222e16e827290e71dfc0b68e3290e3037c38482f690db1a1c46c485d8c1e183463448459c8a033a38fcf352b4d1c167f685db21c10b663bf816d05b11b4636887050e9d1c0638f87010e9520fe199833b1a2120f619d8c7680d3069c0bd806890770cdc19d8d90906b20d469483431a9120d6195832f1b2120be16b872502120092414c6291071203630b864d0c0d202e02182048f7303e43dc8f6a90131b4c39282cc8fff0ebc21c47f58dbe01d4a8947eb81e2469a3f1c7710c0d136e26d87b68fc31d943db47df884e42923eec6d507661eca3edc41d021254c42dd8db48f73037c06d8c688ab7330c2ad8c1c897b12f468142a78f7220da001c003054d013e001804e8fb3000c3ff47d580065232004c00300111f4600187e28f73000c3ea47b7800623323d2c00311d1196e001865a8f37000c473476580061f823acc0030fb11d5e36987b0828302240a047518f2e1d32397c0890285) (ReplayFast.packedGroup 6 0x23ac07f8d2725d214dc23a8481168e14146914085832e0654210860d15fa1e248f1871b11d603fc97484750902348c2e38d2d149618f43e986d3126a12a40e481cf010a1ecc02787750432380461a41bd941253f40de84e504aa11342e4839513e5139650d81bdac922824272841d0c4e191446c91490466065c0ca88eb0216043407f87ed11b6200c4f091e315fa1c6c39387290f124ba4240853712522d944a9878b1c3e2c4410686210826466ca59950d1bd2032c0de939d16ce410c230c46308c21f824f5c403076a1dfc0b6828d0f5e1ecc1b781e5292a00ec230845d0d4e23da4f0c4e50c4e191450487ed11b622d4454863d0fa627ac4da8b6d0a6235fc4f789e128d2380437f87752a7e3632272d4fd1412107c4da8cb50c6e53f48f1871b195a189c32288df1002236c4018e1f182a18842098537164a57ec6f4829701be13943978523090232aa504c9f9141253f45108629142d28865d6860d1437189c50bc64514272394507c8852c892826a7e8be7175218344da87ed17de14dc57d4a05a8ea2fea4ffc151009d27f6314860d0c8a236c40188d922922a6c84380e307aa23ac1198197009d27ee181932893f318344fac60b17f527c63e994691c021a5c38c866f0dee4f724f7c60f13d642e470f49eb936a361a4f4c5c907765a6a4f3c6b315ed27864da8c5a93bf05ac6a849d18e1227424ecc7091471275e1ff920493a722146e249d1864a1d2a4e7c8db29ba237a4e6cb7f0e4a2d2a4e5c323067634b24e2c0df1a49139e19d8d8685c3139c170466d918e19b24dfc2730bf104e609c8eee809709a402580470bf100de2098621006e08aa463c03d118d26e631b94168b2f1af42cb49b3872a408a4d3c6e70842269a1c9c18d1f850e466fa8393072216724d8c2a5211526b630689b493571c94b6e49a791d61b9e59889b5164116661b986e4853b0aac14e909e8a3f17842cc428fa0220a3c7ff448389061b9a23fc6b708fd075631b851f03a926461418990815b4a7c05649a38f121c6c7f3499d985626ec672499b8b9257e2241c4830d7616724cad22b296526463c983a2926b171c6ee47c1ab8e0e8a0ded267272e1f0203ec48500f901e60de807885a30b4449a82c8931f2e842de8c72931b493476c8eef03b23bd24c4c5bd1b41260e10891c2930300549d8497f98f626d4645400dabae00340c746418c4e191446c91492ad226d4666455b82da16f42ad8640928f251c836497d8b7636324bdc71b1d5d075648181d492eb1494b02496d8bd651d24b4ccc7136a324a4b2c6bd0b39258e2dd8bfa92bf0cac620495d98e638b461d49578c3a09e24aad4330c8d2546195895e8d43183c350494d8c1e182c62a4947892241624a1c173150924f63139606926f35e462892431a9924d634a86e4925317145b14925997216f45d549218efe2c3a489cb1124862d52481c21126f52406021804d03f923f65da85bd199923e631e854a8d871b0c58b8b0102d22d6a47ac52f2c0923ae31488ea844b47ac9dc822491e74e9c85748f186560d0c5ea48ef8b76349a0e1c1c3037a009a476c5c915fd23a62fa936091cf16ec2e48b0091a30d2c1d348cfac96543c5a348cd8b763512402c647100a050a465c5b90c8d231e01f85f891631e24b25483fabd2166241ec1b7132520ee2aa92528d9f23944429210835706d40d54639a4d21682302c06f2b39141622e95e4837701fc16441938c7210b48a784f70376064a1f6c5bb195d0956305860d198108e62e9923c835706ac01341ad8ba6009c14894bc824753dc1f682390362048c0d686052959085e2dd8d408123110c06c840d019e1f3c3e6809118ea036c10b8db904f635c41e394c30a0a463468786d504a60ecc81b8ff91d063d6a10bc0cf01b21f3c3e68091088631d406d8407181209ec6b88169042e207c412885b1002095436794ff1a1d09562118db9047a095241ac7892285095619d82551a8d024606c8443019e024441a4255a9120522048c8c10f9a103463b883d0c4e108c1e38255231a30b436a94c3183a0244a3a8c6e8123108446c88df012247b4427826b06965a246254255a986095241ac0cf088603643e6840d1182108c63b8b9d2d5a237c150944d18591f5687296ac84ab095463b47ada966030431981f709851cdea5893d2888703648a584428b4f0d4c57444438c42083406c840d234a52cc2d387cd157a529470080c90e26108c8eb928b0885169e06c840d2bc2036420680cf0f9e1cdc41f87ad1a1e09ec2d38d708f5b036406787cf0e6e20fc3444765ad5a1d4687289c08e6f113c06c47018e861eca367cccf297e141200ec01d02ae4eb22add0df08f114166dc8d47228e333a276d1ed11b112f621393032a1a06020f8cfed1b6630220c0c63b26fe07c206cc1810a660362158c41b2399095661e9147183905863bf87b282671cdc13c40d981b2149c0c04107a3120a0c74540d989da033c06c8daf0836041c63b883b25e1041e067883b01b2060408384ef19a213b40b0843910f64514a4e871b08520c4206cc181020e13b406780d90a0a31a409984bd17f904ce2008343083610dc440884f10fa200c43d914522922b1c11e8cc31d5a56846f3949d01fe041408081950f121e2c3c6871b0e3a264cadd91891aca340c13583af0daa0ac4157813304aa085c3ea865a897b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x239444288db100618f43e9851b205e0ea41e08e1f09fa309419a8c5a8d0b1a144d44a398c5218348b84a2b8c1a189c4d794e907764d724d7c5c90c4e183432188db11ca200c44289af26b9287e8a29149085246e4ad08de714a20b7c0ca8789050604541a7813b04f223a42a385e093fb23648a291490d0a0f4a4f5c11f2b6526a61e9903f1352273e1d89244939b1fa44c441cf839e4ff448e950d296648ac310863d0a3f155c31b89030a62143c28f49b38e1226220e7c0850a6e073c4d98c211347172430686270c7e236446f91450fd2047c3848989181e09dc1e28a65062e268c97d49b38c4e18342e4899d9cda190a4c4c3352895073e5228537010a10944c4882911b2236c46f88dd0fd220643f391451bce1e248a495a10332065445a886905aa04c4a5f95b10bb20ea42e489b30e12073c6118531066a4e3462241cf8e1222d42108209134e14c44ce81cf184d269e4348853134d26ce62789eb18e5269e19a835d28f92626314860d22fd215e384887910ae51aa43cc60d117621e4a3f4969a966102c106842308e2260c48e48f9a8ea2e6a243c637137247e430385050462121caf448ed8c4e54043e14827812e51b2338ce1f01ce54d222cc207104e536a105ce5f191506f612982f0810b23b4af9820b037a23b45a58671010a18f4313864529da236461c84b5229245144b48ead2b42379ca4e80ff032a1e2438d946d08b249a42fe46718c4e082c0de88ed16962f34042863d0b9253bc3218c3911b2102ca7e8c93013249a431087cd0ce21efa476c20b11da182c47c8bfa92c7183c3b28c6c91f302144769633096a17240de88ed2c820954415c82b1cf923b610581bd11da2bfc042896311822e64b388569175923b647c88ed037a082c04285c9083e47844e69671096a25a2476c5c9010a23b4191863d0f9a554487048ed8c4e021410581bd11f218f447686430f9a12d4a3488d916522576aa8867091f306f410588f8928b2684494d1ab13c523e647c86270d5e172432188d922923b04a7e8c1891f323b458a86270c86236c40188f8924b07042ec4897912e1eda47cc9e316f106f60de95f30416021466c81bd19262f3431b84210a6234bc2e38afd0c8e116417d878911b6065440185d91a323a4c61c8621123a143c48141bd91f2182c1058bfb11f214dc3b281bc91f3107c0428cd90a6e082c47c8cc713ce2eb247cc537041623e44da8c0091f314dc1058085083e279c20f86270b9224a45b995f12c3e1c6c181878901fe06542ec92e91ad237b4636820d0c424e7c8114805994237b460c470b8a5e28ca356c4810131163e2e289248417082c51980850b1e1f34105863d2c9d19c631b80991bee121c2aa813a8cb730447e88c8c8c8318f4b5885c71311163e1058a33041623e40428cd90416183431e85e10b1e11cca86919b2086497c8118f930c82504c20f86708c8318344da86411922117464a4641ace611643a184870b32416a2c7c20b010a336432d858f0c822f522c7c63d0bc21834313864311b622d440188d9228a336431b81310d5a2934b5984591bee1e242c7870b1c3e25740e785d918651c2e6988c37149e27f2356c60d0c4e190c46f88a117962e945e7845d0da6116423a84a28cb718344da820b0c7a1784313864311b6200c46c808519b226cc52446418c8e23648a291491882326c7e895a11bce1144690420b8a5e120430686270c8a236404c865b2c02183424086270c8a236404c85310dce082c3208c9a8cb7021425a89450b9228aa04cd145229218dca6f95a10132379a320c60d0c4e191431b8a5288b3189c32288d9229218dca6f96b32b420266300809884171834313864511be200429884810c6e18f420f89b52a1e478c3c486ad0e361c9c22c87ed176a287c06f83230f1620144e7813f0102020c38580ff0206196ca3687d109aa082c3208553265d1166313864511b245244d386e701fe1164ad049458c1a189c32288db100614c42408637010a12d452b8a39148628fc19d87091289295e2988085096a1834313864511b6200c4da8a5501be373407f832329cd295670f8b1c94a70cec38480df128b294c4a2477386761c2406f877294a71c6c4e74a4d8c1a189c32288db100629244da85091821292670f8c20948b18a42844a439c3e2c3251fc0df01ce2c3251ccb5329de310251bc41f174928d68328a338b921714a454a2b945616ec5e74a2b8b762e6c5658c068b83072c55841cf8b82073a16cc3bb05b121c619d88709453183c59e4a218c4a28824e5c337139505261928148944f1694b16428d8b860a322b4ccd90ad109d635b827488e3108c23842b58d1e0ad21e5c3b9079528962148aaa815b04c405649858c6e2612510c60b2a8d287620c8eb69437189c50e4a17880e557a504c7250b7a5a0a012c0ff004927be12a862712a527a622b8c1893cf1c9449449e1ad762fea4a9c3ff0a7b172429e49358c1e10043fd43f596aa06341fa49298b924782282c411022a1ef2272c9a11b0106f6306860b1b5502160428505037a106427241bd810a141420c8629037a2f34306864511ca2214494853713cd24a6b528bd48a0b02140de94fd174a106c272c3ff13d1073e22e828c810b06f4a7e8d25191e10843068afd1792189c32288db1006237c45088dd0fce23648a48233010a06543c491e30e36) (q (ReplayFast.packedGroup 6 0x8dc2f9811703720a2c485814d007e089a272d50d132912d60e993af191d0ac662b8c1503a71084b6a41278b6e02163c7950e80f304cc03c89f502660aa403c8be7010a1acc57f408582660aa403c8be707fe04cc03c80851d3e2eb41548be70a36278203cc08500f216440e94079810a3a7c042812703a60aa431e841b07fe0eecb26887b00f227ba0e7c0d1137d049e0e982b102660aa40e78d8716ca139c2e4864711b2237c1508ced096a021431e8dcd01fe048409394e70fa603447009469137e4f4a25ac4130c420aa40998085195a37a416e842904ee211a0e7c2a9056204cc5b281d3041a021439a8621052e104c8cd94d71bd2034467682dd12ba073a158c0851d3e0aa40998cad010a18a4154813303a618f403c88d909c9074e28f84b50266074c58a83370899074e09984b50a3e02140e9823d0c1e0ac4594451f855212d4099808516ca314c30794db1006236c11e851f1959074e200860f0c5210640e986430ff6170417d45f598a6360431389448a3723644cb88e4896b021474f82a902660de425a88d92c66147a25ac085055218f425a87d3085210843139149228a08d41198de70f9203fc0ca87890e3656ec8c489a90a360a0c16f85c90a0a41942fa85f30c71147e3149170896b021474f81330c7a021415496ad06f223648a2914914a256c450f94d486f327a465642a9855204cc33b863d0c4e0de457f94ed173212d45d68a2914090de6154813317f6182c31e8085055204cc1bc8b991d3e2eb431386450a3e23621bcc1330552021474f8bad084204c4313899905fa183c32288eb11b2236c20391491006086c10e95a1006627fa154c085047a0de433b80850266189c4dd820d100a331c59485c90c8e188452b88d91906451415449bb8c4e0de40998805183219f459448058cee0de42e4863d1472191a1bcc5c90c8e18f4042842506f252cc0af81330b9242941d488d911ba20640f285310a3e32dc046844f1905147e8cd80e90a3d0de604286770266189c1bc93fd10090de609882fd297e172432388d911b6237c8a491452b62200c42795a11d5a29441d483bf032e09ac51a8379188e29dc307967f01c2013a1bcc9bb18520cd41bc4a49866a399a51acc6d137635a2502c8d90c4e04cc50249cf884a1f348da490d9832389465048798e120ce443c4875867256fa414c54d10e9209e0e081d885471c6c1884133810a08f409941d9878a0a8a099c13303b2209c5d4860d10521acc579487987fe56fc1ee86709053076409988270a6e2ed45d4841b0c4e183432288e5110a5a92413c67703b204cc2068bb5010a2244414919b01a2209a414c40d010a224409981d9171a039c413d6010e1221e448683c513122e8a288d6d12521076631481330c1a209c4e788290c8a144431e842123c6104c310919b052e1c6c0ec8de89053209c41488d9139e18f43e9863d013214c49348a34939f18f40998827139e18343148645147328a446c4a2b920624724e7c82911b2021446f87e911b6200c21291b905ba18f44e7851faa1a18848a495a1032a0264244851f004d273e70f8ba10e122624a5f8b8e92f70cdcb5c4827826619dc29b80850c52183432285110b23104c3108de905ba466cb2a820d12ba2472288c8e5110a236c4018e1f15e225045ca41cf87a6021c4e78eef249e3d6a099c29b0a2228e409981cf0c7a28ac3e9919b2a1a0a5c700946923d21a5c41345118a22237c3f4880111b622a409981cf0c1a18f44bd859093fb09dc1674591839e04cc46d880311be200451c85110a26397c2278c8a8a2703e452480df06763d62288ca3911be1fa446d880311b2451409981cf0c1a021459886272c3a27f410687091312188458f82a9878a0a8c31b83c50a22144c28e86070b220aa2288c27714ca144497d4a398266073c51c497b81be1c2419d84f3027e1d2c26a897a8a2309dc31b83172b7214448f24a5791ba1f9c46f87e928621b541de86ff088d294e38d94d69473236431e8a298d5a152a0ecc0cb28d904ce14d81d9039e183404288df100204cc33b82970c42104c8cd8de9019227f4097ce5f14ca04bc2268c7e93fb2c944a9c6270836254a4d7d655031d04ce0e7813303b12576214921c826723648a491451bce1e24a4e871b2b4206543108297010a18f401b895d143204ca342cadd1ed6039c58441d98536021446d880303b256bc4d741d9810a19dc0ec451b9cba4b744d441d991b24514a4e871b1bce1e248a495a1032a3ab407f9189050610a431e851b237227f416f8115069e04ec0ec96628cef56bc04241cf839e28a430696011ba5073e0e788e5110a19da0e7c685039e28e439e80850c7a27c251cca29039e14dc65a4119a5661c6416f83148227044c08c8026888f111c8574a29945228e2526c33119d128a604281cf14521a1251fc27725a22992514c8d90c7a01e2072c0e5009d27c6214820d13e10f8e31094692da21412116c20d082610a41a583f905ba4a0c3108283050209e408a89bf04e61c4c1f14079a28a379c3c4949d0e364524ad081951d5a03fc52884292b620a0413b91b92a0e0f4c1f4827300f20a2c11681d98bea17cc31c88e883a710040ec8a292a46207c0e9947683b344c42008a2903b2548a342c1cf0d0a28aa4d7d35d077626ba342c085039e18f429b87d3147223648a491450d0a) (ReplayFast.packedGroup 6 0x34ea155c12f00260aac228837903a618e446c88db228a200c4e0890d0972324a228ccc718da183c0e942ab8026189c03c885d19861144634412f80f204bc1558685117213acb248959126222eca0e4685855601e445c84b7aa720952223c6cd0eba111a155c12f12a6189c209801300f212dc155863911b2451445f868509d61e3c9d78d8128c655c469246858c7223648a281d3195a1f341df93af2622324a25bc01300f212dc371863911b622d400980790dc613ac6a783d71b0112de20986210d0a16c40e98639195a328446e87cd0fce12dc3de46858826360c3e695e08beb24b48d4917285574ff46c1412fac660aac00980790bea04bc63445f588ae0aaa289c685103d0aae00982ab0bea01e428942ab8556004c03c86e3a712360a155c6e300260aac1bcc60f2a723062155c6e30b6201e4009863d0556074c1bc46e380f2189c009885d18d2360c03c80131986114621085c91bda2dcc17d84511ac91aa61d683fd08611a1645f91728cef1cd450a465b8e360dc231cc6252c8d17e619c96b68be7272c4a7451f878250a225ec3d511c512d6064895c887f18f437143d78efe53421dbc2dd12b90d961db85fe8537189c44188bb1071095e06c813d8f1e24f2009c0130c1a254a097c5b10f1e592a049c0df0e120cec3a782f524fe050a009c0790026189c12b80d90a3e17cc049812f027a103c14d88df1002236445f8e6505ba397c1eb836519dd0f5e1a583c1030e09846f243658f1e55c4a31413d84ae004c28f85f3012604bc14d88df1002236c45a88d9117e01e406c862708560d2c06f8e5f0c760d946938cd70f1e518c2a783c1030e065409e82211c661dd466d43658cb60a6a151c3d71035024e03c8257002603642f9829b11b2451428f812f012610b415188d281270a6c46c9145097a0a6c46e87e71032236c454885311b245142d8860d0f1e4ebc4699435076a271452583dd07aa1ebcaf3843f0eea1df43bb86a5215e1bfc17c82f709e60d9426b935b03ca1e6c0408092825f104c310829b11be200446c91450c1a01e406c81d3096a466c14b8de9019204ba2f9c07904ae004c06c86270c1a074c59285b10c86236445f8b670f1e518cab888ce8a3f183403c8257002603642d8862701f2190c46d88030bbe16c403c863d0a3d177e70f8b108a3f037c2ed8f60899b48ac8d9818e897b4ebc68a420b8856049a0c0c3dd10e1049e310950d030252ca009c257024e188425e851f099a01e4221860d03a60a6c46c914511b6214c9d785df0c4e108c46994350e36082c0ec82770b5a0c5418b82dd244a004c2fc420b87aa0f7414d88df1002236c42988710415177e64d87732869147e03c84430a2716c431e82aa899b15a431e80790c1a110c2d881d30c4e190c15588d9228a237c3f48b310e121b9c46989890e362c7c0ec827700c216b418b9235244a17e2155c7cd154d049e12b851f0a26049c2f981270c1a189c2d8864311be200420680f9084e0aac72f88db10a623648a2943507ba0f54438944d18610aae3e68adc824f183431385b10c86236c40180792c2a049c52a86390e1204b446c914511be1fa446989890e36535c58541278c1a189c2d8864311ba1f9c46d8803081a18f43e6830b1616049c52193110eaa0ea4587940104a642743c7908b0bbe1334af382ab1e19196eb3a88d88be7189c2d8860d0be618fa31ccb1d136a2c322f9c8d9228a236c40185f28a3f01e428f45138c4e183403c851f0b62074c32188db100603e4b0e86850f9a144a2f9c8e307aa50d228fc0cf01221ee228dc2e3266a23ca158c9cd11bd095e12b82b10a6e01e46cd86270c1a18f428d851f0b62074c31f88d911be45143f489c1191e1c243e98e0128d2262434b8c7f0e320b7c33945c1866a280228fc6270c1a32c421096b3107226d447591e30f12236446f8d2901fe1c6c8a487e92b42065438495bb131233c228dccb503a6364212bc2b10a6e336412b4367a33652cc4b480e905c64cd413988f285e3046c28d42578c4e01e412b883911b2236c46f88dd2292451442987e90fce113c17893fd2336034422f851f0e120d9c4c48c7c8b231e3cb73451f9366321a22fc40b281a113c31e949d14a20a0c34485db0b921d043a1905d2522416a178c44f0c4e20e446f87e90c1a0bc40e989b312fd0d9e201878f286a234c1da95e707ba1d0c17b42f18c4e20e446d88a911b2452430689b50262325c52c8ead2b421c2402e81972336034427984f109b2043c3fc875908be14c469942578c7a102c313860d00f2095c448844f27fa0ea4aec931d0c8652cc46c88db11ba057c8a288691032079403f82f103a6322c654825308060d9c1ed943485e3113c68885db2d99095e30680792336034412b85b103a6021464d42578c4e33445728d49263a082421082d72a1e587caf8864323c21e240ca81970332042c46d87270e520c0c2ec88531ae6100c40d82f10ece095a158cd9b00f2189c29b860d0b220ac430685b10c86236c40181d30b8226d428f8e1f134517066108e2527fa32a22c8c6270c1a1644158c5090561164631385c10b9216422e0c50918391646306864311b6200c46c9145229210342118209084256846f381950f12176435489b50b2252fc44891b90752387c16a8c4b185a1c244d345919a3a1eec61e451fa7fa196a28dc42b229e))) (q (ReplayFast.packedGroup 6 0x3fca7c477b8cc612bc65946639b261c2431788f318b220a42039520886700dc43a84331a2623cc63c841b1f3110ce3bd894507fe10cc33183b9191110ce11e8339083610cc44087e90e124e344a9c531197925163bd88f310f2114e97b83ff06720bf420d8131086622043f4894f08a625124a7c209127923cea6688f18fa6224243ac03711e223cc43a866319a521d6479841b0fa6227c331887491e724343e9889f0cf231e2478c037129e1f4c81788f12b8a334a478c32d2b8a32623bdc7d311e6227c47883ff0ef615ec3119164929f08bc01b88f38fa6227c47947f998b220a43fc493d8802106c75c887d10c624f24a2cc2f067e4e342988c62927b18bc200861508363ae4b128a1d150a21ec07181512292013c11a487590ea307a487c3c90ce60fcc90f490d88365a94343887a91e723c4479877b8ef631e2479c3ff0af618bc5658c1e91e31dec61f48cf8bae080a010d40928720082455d4fb23b1229e1d487b08ecf0d2cacd418590d21d9a0bec17d030a009a44fc62122d62246a3493d31c01222e1e495b89043208448c4847900a362a414c0e718b120162a785a90a41091e1dc8ce6848b0914123886e8ff3101c70f880310fa1fe46c98cd31a260ee4a9147f99c3e209442a84070e1221e46798335038a170433887bb9aaa0b54208895c8ef71dec69588791a951dee56596df1b2519fe392832f0599128e2108a3680c31c6c0304465ad1a1e3c2d9892d0fce19fa02dc6d308ba16fc27888a71156451444f88b71bce527425184ab08ca1e343c5871d00b61decaa287b6839f18440e747b98c2251223b3c87d13ad1ce6a4f83fd075e274c49947358f1e2e72399cb8f07562e4a38cc62f041220a46fb46e78836207c401839523891b8e9d787388a030fa416e8de88707103c730817f051608aa0e7c54f0a0100de01b8533039d0de63e5902e86d3106cb154037839e00dcad7803717fe073c1b48be104f614dc582436997a6100c3e6840d05ae108c1858bc3063e094c1b391b5173d0d9e073952d1c3d00de1b38bed039e14dc582827b17c200dc1738731181100de0e7853717da2ecc20c8b0504f62f841d78bff066e37c401b8b9e86cf2fb40e78537160a09ec5f083fd17a6105c1d7832b086221ec8a48e7d176645149d79208863339c4a2a41cf839e0da418c8b0504f62f845ff8c0d0e12037c201836717860de45d9931b01be1c241c1952086f3451ca5f8bd286cf0ceca18890f14010c661b48cd9039e0da45ff8c0d17660c645cf836715960cd45e994bf17850d9e38484071596387c3388bd3103e0b541bc4319839e2ecc0e78369181a0c6419a86e28633073c606836917fe1c241b38bd3084a047c81383190e320dcc81286d50dc7113c5e14369839e0da46068bed099b0ce481743698fa6073e0e7828988465aa212dc7cf283d073e0e78bef0836300412d8ba10c2a5b7cadf8def239a2f5419883af160e2f145f194070afe2ed212dc1cf17de104c12d8bd52c8a21ec8a485350e69096e0e78bef09de2ed412d9149228a5684756949d1bce065407f871b0f1210a4add918905020c4430c94b323365434074828907a6133212dc41b10f655b4a69833117c615fc5e241cf839e096c1b4459193da0e0e2f1944e86d32f245f38acb172a104c3738be706cf1c243178e3e84b7073c12d8bcd082e591443d885b228a50d4a4f814917fa55545d6425b839e0da41ff83390e12096c5c889c30af60d9c3178d9b0ecd0da60e784130a6a0ffc19c841b086e21ec8a2836901be2bdca4f86e286d30ce41ff841b086e22043f4870913864e342968bca839f073c29a8be715f60cec06f870906d214b45f24369a71a241c454859109e1073e30c87b9041a104c27781cf175a106c19c8a2310f621f4440887f229245144298869109e1f9cad08ead286a52746f3819501fe2ff438d87890e6602645f8848917f64624add86d30b7e09ac5de83b906d20abc3d98bdb04a21dd44ae834b11160e0a0e7c33909de106c0e787092d4a22043f4938d0a5a2eaa0e7c41b0e125a9443d887d2292451442995a11d5a52746f3819501fe1c6c3c48429231256ec14091b92b62541c16a83d3039e56a23dcc7b917320ce429a80f925b62bfa3dcc53501f20ce429a83671eb11dce30a91048ecf21e45c64735960e39f439a4739ab423ab40a8810d11451cd60638bb48dcf031c5d446e3818e2bca355c62f0af51a1639c86cb226d18e67d9855d2045164622e8be8897359a479c8f30896f3c7c860849d21ad117e5ca8be902e62f5a228c451179223c457b4451865a0cbc57d4379884a46e21b3c0df01ce2bc2155c4e52d8904be03c82ab025e18f435542ab86ce0aac213812f024e004c2d8862706f21794307896318721e3c32388d9117e55c42be437980260de466c85b10c4e18e446c9145117e2704228878f1bae06548b98c6729de2de2228cc3929de2d2a1bccc6d0c1e572446d88031c4a35a463695c911b2451425c93af1a7d0d9e03c812f002636bc15583790886045c178836686f331a442e86270b9237b43218d6511b245144e084b91a750aae09782ab06f2004c22884b70026074c31c88d911ba45143f389c119261034227889119060ea42c84451aa72331a1bcc2ab025e004c03c8cc31b5e172445c80790c4e004c321967311b21c948a4914508be) (q (ReplayFast.packedGroup 6 0x52cca868b0102fe09340ca94b88b070cac479842f0c7a18ec10785f3205e536427b868900f2187426e88e70b0523ce21784170a5201e409780d9261e2bc419086250f7522b620b886a90c31f4c21f432b90c20caca66889fac661aca195c52906562246217863d267521d644a8c7290c3105c430812f13f201e421780d910d75a1c11dc23b11b12186195842f0c7a215629488510fa61c12428c529108f18f43e98079105318f429285e1146643823fcc2d7142d1eee3078e4c8e93106473c470d9d8647b2286d2490a191c061f3930682bb0f9c0ae46739f723eac0e88ed88ce31eec65340fb9f9603ec7d681d11db919660e388508a230fbc1f983c907390e0e1c1964487c74e0c4ab43838c26101c43d887d2292200c75695a1220a086c02e80e101aa1c4a18fc7cd290102be0fd80af2b3d054e0a984210c5e5a343e381a30f16218440742f988421e3c9c042f787ce3f6a155c4070ce109a62df8d7c82c3184c4a1414d8cb2490a08dc4212292451438640018a6e09a40008d9327fa00046ba814d1a260eccad582691b26046c0b083c71ff105866898d7500960aaa08dc00102c205346898d75023e570c08d82ab98f206ec6db411b8002047c08d95ab098a400429896c882c3053400082691b2630346898d4b063e1034ad58d750b3e3fdc63c93fb10d5053600082690a36364a08dd2492696053204fc5c302c100060008cd9013d000604f823d04d2027c00082f70c42045c1c14001823645dc000811b813e33641348d55013e0be408d82ab1b9a0f8c62c42f984d234ac17c82691aaa027ca5a8c5929fa0f8e4238d8e85f309a46c28acb11e2316217bc89f18b106ee3bf817324864684a4a409f813e45dc000c1c70a56000204fc2f9013e144460f8bb3194e0ed41f182f7081a06ec30e8673191251cc524467387c6146e20694a2837705a42018cc50e12387c073811f104a208c42a88190b8206ec6444511813e0f8c17b840d28de5b2c227851119110bde17b82f9a7fa0f8a17bc3e3013e326465382f7198a1874192840d29463224a398e6685ef100c39282d7064a1c245658c1f2336034417b8853120e1d242279594855f0cd494d41dd832a24bcb77885f2ab5027e1f193fd07c6146c04f94bf03ba0abca5f8ce7066a31340c68d6d02d63eca157d4bf03ba1034157861d28e61084a5f818d266243ac6178d0b076a278c30985c30efe208ca2f87e70e023eca157d4bf03ba04c4a5f82fd031a4cc47d983351a0a1fe417c881f104a22b415742f99a0a387c61741dd97860cd45f08b9f031a30140b98fb283770f1433982772b720b540ca82f903ba09440dd409f8a560f8c28d809f081a20a40c6933129463ecc192833519b920a66b38d1f1596313204fc62f08422e7c5e987250f92027c495451b87c61034227946f006e146cb6584210c5e20a443a8511866a167c1298d670e121b548138511204921d648e85572a1a52cc915919b0c42342c68286110e12034410686370c0e135443a87c70f12143c2d04875a84624aa414c7f9066a167c12995188ff354e4687451b87c6466c074919b0a3625a21f1c87504d232cc5f683e318b2227c62c841119662fb43e9857f1b161fe4751816b1b0a40fc7e1861d06ee1ef21f1c34b082209a41068621105210a494195391b1e1f4c70083e30a0a43cc3c9828306ee4752414c6210ef61bfc1348d2b064a34ac3928e910da620a243ac26910ea224244fcd2b159614ac6c2489197da355462c81690fa60e4a43ac52b11e121462db81f0905314c46be431384ee0c4a134c82904d214ac6d847e18e0e1f82414c33929d51eee1298c888ef71044a71450d9bfa520c28647578b661d5a04fc803013d1d9e0a88171009d0d3e3c1834e8e270594451409f813e2f82355d3f31f99091e1d7824689930eec26446a98e2e255a331c2d72c8a377cad646238b5638c2266c3ad22f21aa2157d1490e12342c51d95a11d5a02640cb848119fa0396072923884d309a421784e900021f4c1578cd308a631e430a80e72211114e310811707062242157c42f09d200041dd83390e1209a421c88810fd24e346cd895284d310bc3e9841909d200040e3826907fe54e41dd84351b7237bc6db887b01321ab463c85c324d23694239941484d309a421782af09d221e44f88c4d0afe114a134c42f0fa610642748001038e0ffcb52887b2292371c13486ad2b3112d61dd915e84d309a46a342af883210bc2748001055e10bc27483550fa623c42668c78886710a451f404b88261884a38804a855f18541ab42698d5636e20e2c78f28224eba088c111015e05f40fd4119841245144378de70f164c22023c7130f0d00961e18766800300046c28037008e33146d8823d067234f416b872522ca53e43118024808f00046c28db1006e18bc20c83ff0672288c2bd887b110234f48a49145109e047c48782331bce527468281950f121c6c4c991891ace09ac1d58253055e1b5c2988d98800300dc2198001008e33cc6c987090fa6227c62c8829080e04643848853120e262208cc1c5066a17043dd82f6808f364c69587251b2633cc19a87d32461000621980370cc634ac47988291b261c2405787d3000210a41e482770352544c164869502323e14b3d8047004e09a48e984b48cc7364c384866319661dec62c8829080e51ac428885b0292) (ReplayFast.packedGroup 6 0x23bc33e868902625334af982090b7634e461d893d0f425aca34fc3c3036e1e4c1d186cb0b3904460a08629022257cc32188db1006533434f8d3f1c3e310234fc1410222533431495f30c8623944428a231a4a142461a41118c7a14ac0884689919a17cc2dd8d27169a216469c467d8b8a16ec2928d3089db323c64d8c950b76191c472888508365a920a0c14109da34740a08bc7002254e464644ed82822f1c097852b02822f1c0088c8d025e18742e48629168a53bc61984eb89ba137e31b8a2a897b5a5c03c4141a7fa0502257c52b00f1116e27686428553108c1a583bf23d9092607f840908460d2c23885d92dde137c3c88593278648cc37c8ffc828305042958079055204bc1248bd088a70ffc19c860b248d0c1e19c8c40828300440a08126849357cc09e41418a520aa40978ba515ee25ec5e641278c7a04462f9933a8023530c00840738c1630ea008c12700e600440888cd91a2904460888cd90551044666c8bc90b92055461a860f0c4e349c4948642802301cc0088bc70222004c68c411180e600445e38b450b92189c08894ef1865044614f8248802309240888073002201e40978bcd17a22bdc30686250b5e18fc46c88db077e451440187df286a12f45c8401180222bdc313829f00e353b45c8401180221a7c0388011019e0a7c58695c911b6200c4f18b4c80e30044038864711b6200ca7888db116a236445f8427041e30ec61e86270c1652e40ca8471046e116c3888e768023102400885c902822c34b118627080e190c46d8803210e2d320a0c5c91416102400885c9188230ec313833b2532237c4008dcd01fe05042928c3684930444039812704910aa65e480131a4909265e4863d0fa61724a7e8aa6822301cc088844b04422f1a038c07104910446039812703622f22039c11119b204441548073024e189c2578c430c1e578c4288d5285531a24088d4c302210886b4b812e822301cc1108111083e0aa457c962313ce2d82154c627055253b45c942a98c4e1d9433e8c4e822301cc09381110ad22d52088c073024e04442b48bd6822315a409780730442049c31e8d570fa6044212bc41f13cd0886039812704420aa409782572d2e2d52154cbd717265a5c20f860f00f221ac5ef4257825e5a5c3578c42844301cc09384eb17ae06c6294812e82230cbc4144085a9de2e82039c085022201ca0bac5af2c3101ce0428127055201cc21394a11bf2095c0484073883e0aa403980d90253183c43540738552107c307834d036201cc1e7842b29f205d411081290f1202a4a3c8b7280e706c421594f9078601ccb1f42a9aa56533458886272c860b5c1e1841f069653e40ba8a2f01fe1e2413587c722a60c1a042c12708a6021409387d50552189c2b4889100f22e645ce860d275e211ca8048918c4e5a5c5d089c1126222ec47c445b89ba083c30e863b0c0e153420880570eea1e0c0ad85630ab208dc22d800f2476468a3eac2a911221f52460c76516391f5609796971182211cb4b88c111e6182c63787d5275d23ce4da950f0f1e31da460c5c91182182c3b28c729183543c3c4892491230aa414f812e855318f41548b9515f61884448852917de1dec37f908c9123189c03c8be701b21834428c5af2a024eba154c63d025e57ac15485db0c7a14a43e985f321c10aa609785290be62142115c011055101c621383bf00e253d2008c61f260600441154085810a1a26093845388a6189c66c86890a5201e45f5878f275e24b48d496cf032a518c5f446898c4e2fbc4e08931115e2fa2229c52b025d0216229812f00f2183c46080cf1602169404244538a52107c313860f080e114c8f094ef0c861c9446d8b8514ea2c1a229c8c111cd095e2d7860f0109049e09395c508a6095c5e38689025d114e09395c511e6095c0938891120e01e40978bdb17be2f8c30685af0f1e114a483d4b51726313c1dd86270e4a0ffcac148f38a6e049a476c5af0f1e23b2448c2570c1e1a2403c812f17be21562d780848d1314ac0934257824e095c088852b00f204bc5e88bcf0c4a1e3c34489588d3f21542d8869e90ab2f3c2d28bd084af095c09348478b9216bc5ce45c78b9248ba12bc11104ad045e2d785bb18dd0446215834b29f20f0c0d7939b022e0442229c72511d9095e31e842f0a6e1f4c295812f0b8e114c12b4689925a46a4a3296ce8b8f171c03c85af2dbe2ff22e3c6270a7b105c19087ba8657171c32342578c4e2e644ec8ba0824f049c12b8b45083619ac0938257110622ecb5d8d1a84af049c195825707fe14f212bc42f299a588c12b94cd161a588c313841b03622d342dd964b126a1e241d48e628a7b189c20d8af70a7a160e3058b4c8657049c19594cd066e160c20d956d110622ecb5d8bce8b070caca66842f025e21446f180d8865710bc44a964307fe106c21b888311765aec61d4127a9860cac0938417085e2be4097852916c217cc2c196a501b2220c31288bb13422d6a195c12704160caa2c1c63d10aa01e2195d0212c8a220c45d96bb1891049e1958127085e160c2f988908b075334b118417085e160c59983cf11ea592c3c481748b07533447a8627049b588c11dc3ff23e1049e19581270b0505fe0978625160208eca3a412782fe10bc31e85f3049a049ca6c8704849b17cc423417f885e14a403c812f01b218944ac892d2352)))) (q (q (ReplayFast.packedGroup 6 0x46f4907892b068a06544018a07015d060e0a98117065905060088033024e03b40a0813282a751bc2214141849a0504307862902a64c7410b41538c1e18f40f889aa828310740a0946f18ee0b5c1928725138207749074141812210fa099ccd1026626b4661413399a21024b18813328de055460e41338886033c0488c1d065e2b2c3fc9297198503b609380ed09d24ecc09940ed824e092418f8127049205040198153079a03b420e852b2c66060c17d81952a1e1e242ec41838a62177a053c8db100623648a484072cfe086c06880a681db0d340c1949301d203b414581ab013607ea0a9c249028200cca6681532c661fb44da8b7e82a705041248033299a071c0a9860f0c16588c8a38c7282a7054c25a87ed12e9054e20e8629041212bc25e85bb28ea0b5c203953105f62364437810d228a054a25ec4ed2ce22c72257c5bb135509260a084af024e00cc25e80790c3a107431e867d096a182ca9882fb032a14942f08e51049119f603c853b8a4a28ca25ac52510562e145b883251011050609380330022050425a852b063e189c66389c1126222eca3a8cc0896b12d45948627299a3064af694ee896b5a5c25a8cc7136a53343078c18896b4d042858257136a0e0e2dd8ccc84af189c4d58b3129de30820a0c1270066004425e84af0282095c5da8b310d5e308212bc2570c4e26d4a7684b484af588c12b8af282830db4305814086db33343b28bae8283580403c861f041a18f420f8b7323c21e2438d852508e217644ed85e123b62612093c141024e14dc06c424d825e2ff20a0c14106da00cc29d8127070619f430687ed0a6e23d420e86290c8609341ca88d8870705041b680330a76049c33e85370705177e2dd85c51b290e0e3148079038e0ffc7548b1516f225841c1436d8a7600cc0a081270cfa592434486290fda14dc5b3836d0bbd1a26b248d810b7659c429b8b648283004401981270a761a2433e853704aa105cafd81408d13004429d8cad0cfa32bc313947511b6200c9ae467da99a01e229dc529024d0506313823b2bea16ec0a0450b8c1e12d63058c1a889b04bc5d84415883a19d2196cc6f0c1626aa0aac60f1355049e19680110066049c0aa8415089a12d42dd85c50a623682276c5bb18e512d6314852b2c66284c32144558c1e182c639444d806614acb1989b4882b0cb40088033024e055420a8c5b12fa183c314864311b6200c2958e1f1b0d10560198011024e05544a689b481c7038c0b88218865b0044019812702aa0cb420b825f089a333461085bb08291136295844d0b76306cb6f8cc0889b09544d544158c4e1eea196c0110066049c0aa8cb5129a0fb44d54155882a055422694cd083a18a47f6832d1b6a0c8422a432da99a3fb420e8629065a115425a8c0288ab182c11d444da99a18a45f58d910b9236243a89298882b05546688cb1065a53342268bb082ab53340aa807884bf0c841928cb48283408460d405b982a0fb450540338222016c619860f0022044464682e10222346c088860f002232343148a470282071ca3a88d911b6452440195a11d5a0174019405b8222050412f8d151a3616ec02d946f2be6102c0088c8d009652cc8cd82bb084221ac5b9809b1a3a1e241e393ed294608e43e68cd50dda492a12fc11107fe004464684190282016c31494b5009652cc8cd8d1b2be60aec2dd87fb077238a466a405b82222d140888011191a18a402d8c3329e2200c46d825e80b704440088c8d1a36182c02d82e1aa0a5a1a02dc11105c234540a094b302be346c2dd860b233603442068a470022323468e842123c22dcca98871b0f1206dc9f680ff0c6e4ba43e683df0902348468c8d170e12016a170c011022232343148941110622ec12fd4751a35029e0af80a68233183c20c862911b2236c8a488030c9208d48988767220904460a080110222046412f8629299a0b842dd85c50a6234c2170c5bb187653b45a6425fa99a097a053c3cd081208cc11a819501fe07ec057809b014e0fcc97a91c084bf01cc28542178c8623648a4842108aa2dca08cc25f0232325c31294cd1822183c1e6968711b2236c45f880310d610541ea821b192a057ca5c8dc9032a1e0c2ec96c32851046618f8c950c16533460883cd0812326c313947511b2236c46e81b7228a200c42987e70bb21e243e38fe707ba0f5410d815f1b924cac3ba82510f561d0c39f82f28223050400881110232097c10b88ef0b8a16ec69882e10a7657ca170c5bb0b8a34c42d182e1299a02c461d83c3036e08040af9131150a207c3d0953685c31acc5a6425f8b76325208cc01104be0b840a08119299a01ca08cc4ed0282533420c886b0c52190c46d880329c2106417d805d11b205040e38c3d08021eec88282e5023113b6694950311b2289c69342e1991e325c20d886b0c16325212fc1110282004412f814105c2533429b84ed00e7183c03944ed883218a41048141038e190ca7082fb11b2236c472805d228a200c442815309da10043dd910505ca21da276c94116190b8631494cd186a14dc1704033880e59fc06a821b00661c4a170d4ef168d097e1a68c8f0822325420d860b0c4e5aec5b991e111b61e2438d834b078606dc40183a3299a304449a91310772057c63d837f2ab2097c13e827f0f06009c09d82e100c5085e2d782168223004427681410222) (q (ReplayFast.packedGroup 6 0x1134313899d1981069e29596330b461aa431484190c86239444292110b4658cc32188e5110a236c40194c3014a069c22946a98a56168ca6186cb0d521abc32346cb814a32a4229887919411ad660a8c9d089a32ba357c8db11ca200c4429243199a0ce43ff46a9a986306c6108449144e232c60e85d3182d112619c84488d47530c34fc50b0bf70ff4313841b1c8108ee0528c130a16189c20d823b0a7a17ec8f0469b8d123082304c0a50d1232a2229c0a5189e31242298c128bf70cc4019871b29ae31f21c7cc15248632ba099c4190266222c1c74585988a53c45ab4505a9da183c5ac8b5501ce53a43b9424f961e0b9c58841a7ad4a387c6b4415d883e5122034ce8500d2069c35a824e80d310b425284f702f601a42fd815c897b5a446d3445ba5ca006a226d2431006236c2dd896d0a4111261d79656887f14a443a4417886e22bc44143cd879253121cfd4fd01b10c1e3e987bd0f7e0ac634b89b882670c8418340a7814e51d208bc709056218fa053d69f0e9d02961aa80a5014e004408b8417022202bca6681331835045e1aa80a5014e04440578117299a0e7c4a696452cea21ea18fc1092889045e1aa80a50822105c053856f015e53341e68117063e0d2c21194a3087e182430584550d3630ac3ba878f23da1b5448a87aa887f0d540538423069615bc08b80af079a189422d44178c1e0d5405280a710aa04421cfc355014a029c1cf8110879f0c8c2c2439f883a21aa1c7d56d2d4a0cc46184383879e103c1a581a90426532c0c3802686ff18a432242838c4251a4387850482fb10641ff86290c861fec4b788d882f30d2c6f240a5815e533411e838f0a160e0c0529679047a02bc0bc8c150476592c1988789082d02961c1823d071e142c22480a5047a112420d91cd2bea150caf68e1f1bde207c8a287a12cc1029611e8283014a189c32188db1006387c20d886b198502960578411078605f41bf87830696556499594cb085206dc4c880a51d150a0e20880af087e54f43c18145270604541a583c308520a0c1cf4449815e05e41f680af02f2189ca778643164a236c4018e1f0a8632b21c1c23d071e142c1c18c21089a305419c967904750ede2dc8ccd0c4e0ce48f94383847a0e3c057863d076e10bc22485a32c620e0c43c95ed0c3a1f4c3bd87110d3e1412224c3b7085e08f41c7850b082202bc31e87d306960f0c214817d06fe55643c18449050639747454449815e0d2c1e18429073f22c41cf43b7847a0e3c05784bd047a0e3c28580af0c4e190c46c88db117e200c70f83b7292232ba1dbc0af047a189c21483c30696104431e94910fa632b4224861d0e221414141839d2c7e0654a5c8cb082331a8420c84070c1e18a4104864311b6218c08c417988220f341db410f8d42183c20c862906725a94758887b10fa45244018649046a59fc02e815101c203540bc810f0fee201a1c7c57f071d039638480e48d130ce411dc627047519f6ad0804f1d59197e400814289730cdc923438f815e0e3c208834b078612e225ed49107d912e60be959e8477106c11d438f815e0f0c057838f040a10440be444da92202ba1dbc7cd262105f61a594cb042605f21c7c3b7015e18f4214834b29961044109817d071e1e0c0fd81b70bae12348c5834b015e532c109817d2af600a4aac932b08520bf40e3863d014a3a2c35182830fa63bfc81f891b20350ede31e80af0696532c208821302fa07ec0db852f0bad084e10983b686db55d43de428b8b763602116c339066a2cda0aac0790b5e1132057c0af097204bc1aa807702aa01e47f684bd05160db44fc841b09da08b42ecd1e116e654c443282fa89db01e4226825510d512f625c80791fda0d5403b80af139e0db625c815506d90a2e0aa8ba917d6108414544b98a5202ba25ac42905022342257c28311a1105e5128c0e815f105c03c93fd015d0db6097836d0c4e190c09788d911b64514401844b2d1a11c603c824d1c3e2e72225cbad1c3e2e3220bc52b082d10fe32e865f0d51105e31e93fd0fa640bc20b88e7066e57aa20bc63d27fa1f4c83284098a4a17821b6c60f0c1a2e621a6cf0311b50cb6b3484b91e7236fc79d429d865a0a74a17432da1ce26c479440b780da02da154c4070c1e086a0d8c1b10e821d0c88e41b1a2461d1488f415586aa08f403b41278b4a2fea03bc1b1024e029c0198011089615bc21183bf069a01dc0aa8fed055223645138dd1173501de1df834b041a113c3108471233652cc34d9323065a01da0aacbb502aa26b4a378bac869b0d2c1a691ed11b2289c6039147160105565da8b8d0b5e05521a6cbb50b5e5a4c9bb41b1814e049c01980112a7206c2196c667256906c6097969702660db2093c033014e049c0d8832d00220d34456860d0c162fec2a1878f27ce2c021a6c41710d6182c5d7432d806606c40088ba9014e1074145c1dd17d109265f382178c1a21aa0eec60b10d506c60d88126830732bc099c60b10a9049e05380ed8ade02be31e8860814f049c22580330022049c0768133014e02bca6689ad18ee387c0a0c80308f902be2748013135a302a053c0110066049c07681330282029c6d783cd08125334634885d015d029e0a9841d0c52060c63b860f03ba029c45e41dd8c1e1f6c0674183879a10240c1860f015f1fb406784070c1e18a410487251382) (ReplayFast.packedGroup 6 0x189c20d87fa805f15342a793e10c6e0362003c007009e04cc04a80e5298600bc07f80a50d5e4b5440f40e5812a04cc027800701fe047c07286290c1e02940a486ae812b14a404a40e5809e0392077cd51084204aa04ac133009e029404a8d57089a363204ac1330c1e013c00380ff2986029447f8165012a530c003804f026603fc08f80ee8293207c401914911b608d4321841d11dd03be31380ef084208d441688311006217c0a4816281df323c39280ee82cb03fc5aa8c9d1aa2047c019841d0255058e01992431a4d03be12f80ee8267013ca618c15000e03fc210894d11d5013e00380ff014a013c103860f080204cc0b1862908321a8411a882d2292200c43d9131220a246421b8e1f05ca05949398b5882cb058c099804f0c52001c07f8419046a452443d882d10061a845118529014a2d849218b8482c704cc027860f2986029420d91cd043904ce00381632986013c2958007023e059420d8133242105960528ca12dbe00ca099c87d1006099a08ccca9138200ca027c00701fe530c052804f023205bc07c835d1611046600380ff023218a40994119809e530c08c80a5182659e42fd404f800e03fc052804f02ca05be3148419046a452443d83ff1282548c1d78b0e82cb530c0278b09083619ac44188bb2d76306a027c007009e058e31480ff0267106411a914910f6047cb2294d30065016ea4e871b0731013ea6180a51826306c34d86a2805f029464e8b25070a32b2003c02f009e001c02d862929da02945aa8095889a2d9a02dc04f2986001c02d8b24805f013ca61863d000e071c0528b1118863054314813301f2314c30687ed01be191461a8f4d1ed6236c46f810510a622a440087e9005e1d843ad852f062e3b1cb5f8910805f2c4462980df1ed6100c4e48c5b0a960cec384887104b212340a185c11eca1d3c3a582f509e20b6c01780950f6a1a9483387f11ece1de43d241338a521374a61804f182a02940038c5b0c3a04cc4a68b11228e30d421086290c8a2bf446c8789229256840ca83cc8267316c6218c2501ab1434524404f834e2254003804f047618a40d3860f014a0354087c4490c8903563148504809f14a411d81a7000e071c052810f009e17cc198833916860f241db404f883218a4200860f040e491c758843701aa05bc0b1887b10fa452412288030c9208d40279104821f18a42008b610af604cc08785b902c908ee0d380070475069e154889f034d0d76b0889e4834f001ca618b0907fe069a154c35d0552250444188bb0a4a25521aec5292986189c20d82a907fe30842858a908553001c15485291639069e31496230c8a5adc0d388d906622c3408d8b0a8553588c19c965c8477530c052821d9646113459541a7abee27ecb5b41338c52183c32189ab01c323648a495a111b6200c3078407055259fc07081512292082421082450cf90466307860d1831001e29b800681cb530c05286b4800f001ca6180e50a5604cc314811918aa14246c041198b760462099cc15196a32b45658c8e823314ac0728007129a530c0528563041218a432188db10061abc6218c5b18a630d419282d7083a0d7408c40e5800e530c29580e50b7632bc62a8a451b0103962958007129a530c05285630c52190c46d880301ca1abc62a40e5800e2534a61852b0ac618a432188db10060bf405286af18a6001c62d894d0c52190c46d89c9014a310c45a88a9100623648a481311d5a568407281198a6224da072c70908ba526c07285ef02ce1592003c23b000e04cc0d3811881ab100430784190c520824b2283210dce21ec758821d22924514122816f02c6035432482350f8e15d4086889b2585069e30781a684670eac52041198266029429481191ac65b7c33c8032823316ec314853d023104ce29496330266069e224837e8267106431480a5189204cc0ca82332292069a099c0a5189218a422988e502662214b22803288a747bc2988c4482670294099444988321b3a0d3c8d928e904ce20c88e5110a55b4198888b1845001e0d3823b0a5658cc0998007083211242298dab075e37ba229c1332c661134003444986723f52003c629000e1912099c1332c660dfa1dbd21f07e629920b2c4010c1e10643148a23067221ec43e8eb12292200c0b281710c9208d410e804f0a4a29c2003c4010c1e106405288d911b623948a48803110a192410d95232ada06540af83a9000e0ce45264133883223644729149110a1924ab68195026508eea6183b70892182411d845329861a2466096df083632540a389eb19091a262268453a98602942dd8ca28477142c229823a8c13530cb3c94c3014a1a7c6094449876e530c05284490d121824a6196788d1332a46508879182511261db94c30d961124304c44d199a21e46604449a98630842248646876f150c30494c30d120ff428586a9089a106c1db852519711aa660d869b8b721a6a344c0a5194616e42928c9e8c13530c34486088d37149460b4689a986142c34d844d0d123332304c50b0c11069e29b81a70a5658cc2d194c3014a158c314864311b6200c35486af9c3e0aa46c081731a9d1aa62d1852b2c66530c0d3856318b61aa44d58c3486bb1c2445a88a906b91aa60d3852b2c6618a462986a9184a168c43686428ac73054b758cac86bb526c22e85ef06ba158a354c5a3022d069e29b81a688a7))) (q (ReplayFast.packedGroup 6 0x6d64fc8036835700cc68f4183838e02ba03bc35500ed04461aa8110802713a4009412f838e04ba0bac60b0ab505be31e8704803b084400e4167897e15b209fc29122ae009a017c405005d01562dc8054827b0eccaff40efa9f603ba095c40b21f103be262919881af2cac2858c1b217253c204dc33b204502561b0835f1441022e8a2914904120cec20184212d6659ccad08ead2d1a09143c5878d0e3a017408081a3101e1d643d280d704b100be3058173005d01866098a0b1645015604586d7095100be314834d0c85006e21081dc800f45dc00d809b012a530c0e380a52c92001c46b83ed091a18a414585bb16ce354432288db11be214c40087e9005e14bc4be402f81be1c2419d89b30256050c09f825900aa419a003c02f014a530c003809b00360254b248061043a071c2b786270a5e190c46f880111b623648a4813d01de32bc6bc87ed12f2349c08d8cee81df037c45a816701de1dfc089954f08c6117454595a11d5a040408288a281df1fb46a6803301de25e421091e101fe294c6704167993a32ac3bf845d2a9d04f645a8b5516ce2d8c3bf845d2d4205dcaa741138efe154c0b38e3280c3026c04a9649298604f432188d9228a006c06c802f014a018410e968d027a190c46e87e701b23274657877f0306323c3c78e730f5e0ecc63f407d872e0c72030d649027a190c46d88b511b2451406c968d193a32ac0ba8cae805f025404d801b298632b43148d8128ea236c45a80070826188404a809b1b0202946a7877f2c9252cc8cd8de902be05ec065802e8037006c003809b012a583c03e88d6803706ac04d80952c92001ca6180a5009652cc8cd815f01a20aec00d807d022618a432188db11ba21a445488b50fce01840b78d511af238a467783b30db2094c8048447200105be0da8d4d0efe52547148cea80c305bc6c68d511af2100c030416f836a35fc6a687090efe545200dc007012a06ac04d96492986029409e864311b622d429894b302be05bc6a68d7b003635e20d5c00701360254a6180a5195a353c6c086290efe51d446d804b2966466c434815f057652547148cec805f00bc2b340618c1a18fc46f87e90e12045c42b86d30e8e33bc0308d2682eb1dfcac7416f827a18340ba863f11b24514a59919b02be03440da81132d1a362209ec6250c5232c2095c6fd1071044e65781b51955043e24f82a511ed026e089862902de183404d80a5021e25ec30683ff0bf218a45b0813d110622ec095413d883259147998033166a39cc13b8b570b8a1762089c09b02de530c05281130536534a089c60d0d662c8a074c1b722cd026e003816f027a0254052804b296654348cd815f01a203a415d81ab0136106403e81132422122404c887a82271064314860d07fe044c6ad85c529c2491c3fd80ff06620c841d48ce52b7200ca089c60d07fe06d42dd9247066238a4671409b800e52cc8cd82bb027a543407481ab01a205ec0af816f012a530c052807d0226328c65c83af0b8a026c32341138c1a0ffc0da8c9f075e16ec027409b91b223948a2888513ae3254089841b138e1b44b30407da966466c15d809b2a1a03a40d5817b08e6174c11c8547035a1214269925f09ea0af403e41b58c1a11742dc818511b618fc2f685eb0d05061645488b52dc905be0c2816f083204f404a80a5046a484443d8099090206d211ac3ff1ac62d6430585bb0971087604a8007014a18f44784185800e52cc8cd82bb012a05bc05283ff0c7a23c42a385df030a06d62ef899e830b10646b1860b0cea00cc14085d882df0254a6180a5194205bc5948337075e10e444188bb2d7633020b7c095298602946508007009652cc8cd8cc102be0aec1d7877f02de324c0c294951c52320a0b7c09529860294003813d2966466c15d81b519423304af6919b29660aec04d804b0c4e52ec3c483cd03660a0464181f720fd04f609e813101b20cdca6183ff012a02940b789412d46220c45d8a27097a358a0b7c2550d6504f60b780d9012a590409e416fa9860ffc04a80a502de08d404a88b9000e189c052863d11e252cc8cd82bb013608742a385bb0b8a367211ac0a5012a08eca61800702de189c31e88f12966466c15d809b046908ee305860d05ce358a11ac3ff0b5e087620c863d05f61fec0ca83a90a8e233a0b7c62704aa58c432188e5110a04f4a698ca482cb1dfc3ee40958a5218f43e980950a56001c05294691c0205bc38b861f041a191c0b2856f2c1d05be0b788d9000e18f43e994690e2e3804052852b0c3e0834a818164834f0f244fe416f82de530c04a8627000e029431e8c9d196a0cec02587d328d2380437f877513da323c0d39475195d069e46d88df10a621a43f494990e9e31fc36686d3079206a413b82cf095a32aa0b7d4c3012a189c29580070c3e0834052863d164a1f4ca348e010e2e05bc49888bb28ea2d9a0b7d68d02cb0364099c4dd137104aea3a8b5a812b001c2958095025605944a0887b110622ec32385a30266286a0b2c0d902932504a81887a8257025429580070c3e0834052863d025613742098529060d04ce31b83de82570364a8188d9144e0b9c5ad40e58072090415387d6812b14ac00394c3014a039404a83370a52104c26e861f041a18f4183894b01b1039604a833707fe328c313841b082d025659195f516560ebc1ff860b009f) (q (ReplayFast.packedGroup 6 0x49c0e38013025e00bc008812900ee191a094c8d911b623948a28803110a2704749952518b5004e093812f0a52049c09781c7005e004400980778a4a189cb3b81550c81004e3238127025e14a4313841f11b245143e487270e5200bc008812711ca2214a9289c111ba206446d88b510a604bc30f84dd0c7601dc0e38013041e2aa46c6860b0b7a05b430383230a9a0b5c20185670aca1dd43bc8781215e1edc37f888d05e60d841bd8e1c80ef01dc093811d8a5204ba03bc1270c4e00bc0088ded024e04bc0178077053e33644604077824e107c017811d025253f403b4129805e00441aa8d9b049d047631e87d3024e04bc0e3802f023a239c2f9840921c1049e10b81b502fe049c20f802f002208740b7838502525a5c115416f9736182c435816f1739087610b8127005e004413389b50c1e112210bd4c3005d06d60bf8127005e004466c800715e21014b1183550d862c0410d82f5103e033c8a2841713825a5c583417f82fe001c10b81b5005e0044158887d1006189c1fe857b024e08e4921821c847314a415441b5805e00440bf80070369085e093817f000e00bc0088b950c1e0e144da8be70a522fba0bfc00702fe085c2958627005e00441fe857b0a522c1a10bc52b15f505fe20f8117082e05fc0674127805e15a410b802f000e049c313801104720ff42bd8951110622ec2928529180e47bc5fc4239800e2fa4294860b136a2fba10ec529180d085e0178007024e00440dac131082e036420f82e7049104ce6fc821c824f00bc2b4802f050204cc0938175888605be29484168267107c0178d9b024e001c294817e824f189c0178011000e2bec0aa8b06823322d4b134111825e187c0e3863d0fa63804a34816f0e2e04ca03bcc77141231ba017c29100ee0444590802f000e2e941108c8f083619ac44188bb2d763252088c077000e044420f84ec80ef01dc088c529005d01de09784170222001c03b81270066343408c822a806704bc0198bcd070a2e42093cb01019e2be42258af0823304bc0da8d0d024e59c2088c41708861084088831f2be621aa088c4212c8221aa017c02f022233343058c9b0232001c47e82568233046430e802f022233343058c9b09ba107c313820d014a001c6548bb51342236c45a886b19a218dc2284119805e105c0888c9b083e334410b8cc68223044411c802f000e189c08c8033192a2e9430585bd13421acc0ba88db11ba323c4bf886910321f9c0b684030efe0ed41b581e10f5e0d1421183c527f1046600389c1126222ec32385250b1d0446088800704bd04463138239005e095432288d9228a04644da8110823304647168c93192a0e14608862105ce111c9998c8e85630ff44a842398c4e00bc5988b211c5a24c445d800715e62684595402f814a11344b3802f0472001c31482b1031a53b4019863d18762e4429285bd02da17847dc42b1800e0b842214189841a187426e86370a4a286418d86071206014c0c480f105624742170c61d09d508e6017914705c208e2182c403079d0b8630595692292236400396ad180d08e63f6802f889a08e42c182e1000e2bdc0678b4d0c6e137421080330c5216f40b689a1005e47845b9953105f6236c586861d0e361e2407f8195116a083450c860703121534a6442e18b060b8211cc44d0c5208e45b08e2d126222ec292800716ae0cac57c4239889a114c00380cf08b2100c16b82390c162e1211cc4dd160e187420e862904122e142de89a1005e543cb6e953105f6105446c8b1d0f121c6c07f8305032a2db43568099041a28642118b7700a64e7433685990e1a08e41e2839088b318a4716893111761494b02864688a7114c0039539160d114e2b7841d0c5208247168725125624bc499920f10be22140ca819b000e0c9416b881b2c8a0c241a28afb04d6108c1d386c120511146303854d10e511362268451082e114c4b38d3a88a700cc20b83852a22110c61e4451882e042468691471c361e3c6d7444d882e259c067444b8b4a00ba224c60b1735111e305845b28e9105e003807887db244c5b343b786160f1413b83b687bf45f401a43b78e3e42ca0b2cb1702ca2c2a1d5c08928361b4ca8e8756873351bc08b437f971a11345d74367815e2be21aec6bf07450d3606d8f6c863b0b5c22c4227a4924fec1134239a15a42a424f8f12828f0cc40a3825307ba08e2183c3e72cf90bd62a785af0a410b9622f82cf13bd0b6e0b98fb8859f05a40b68c5482c7058c61a42bba96a04ba11dc6ff04750aa65d0857b1721074e2d886250c8623944428ebd03a6549460a42a78c4a2684305877f25ca5342152d4b5022d0a6e1739539195d0a4629581168503047408b4267974211346034117850214dc08b8629000e01e409782670456302c41c88d911be45248a287e914a226cc13b8bc0851713d484442818a6e001c12f826792ce045a0aac3fd0af5045e003812f1b362eb403c8bb10c4a0a045da883911b6200c133860d0896055408b428184ce56bc0038d9b025e2eb430680791762128c4354267800e366c09780af174e2ea403c82e71761097e03c812f17a2302c4d6822a84b30b9c5e44117800e113c08b8ba2849b15bc0d1423b8642198a04fc3b5013d08e62038366846b1cf42284221838e0882115c0790499038e30880e2843b102c11542118c5652e20eeca332b2d) (ReplayFast.packedGroup 6 0xcc274801105fa01f46378c73000630aca5f81d90382035a03ec16d08f2189c0098011076a027c3bf8873051a044c1bd81e103ca1ebc35386810aa206540408083233e076447089bd1112223c3e8840306761e6c38180d280f3001c313801317362e7404286270c8623743f388db116a214c46c9145002600443bf811301161f745c68827171d01de313864311ba206446d8803000e004c00880d9172a53f4167838f08f210842ec8277184901ae46d8803000e189c019801300220fb457886c32d2e100c58e8b1711ba1f9c46d886902ca24841da84a700f901461738050809f106c1fe80130022592c02791e10f120ea41d6865b0e650146313800700a23af417a94ef1601014600980070c4e00cc028969700d6182c22a96231736277432388d911be23748a288bf114220643f385e5076a12cc469878f06b60eac3bb877d0e421c742be8065112e11ea035c0332d2e004c0c686270c3a190c46d88b500d6189c32188dd0fce237c3f4840d0ade004c008863d0bb601dc5cd8c73076a1e3c19d87570882317c1db8c2a80ef01dc0b68fb880ef189c32188dd0fce236c42988d9228a15bc00980850e6a21ac469877f0f5e1eac201833b07ba1cfc04a82f280d72bc458b892129a101460098011129a2e5411e81d28067004cb1986270c86236c4018033025e004c00384708067001c00996330c4e190c46c9145003604bc009968d06fd004e00982bb003601dc009812f0c3e060c0e38051083600cc03584eb088501ce26e922680d7004c2d888c30c8d00ce0098183006600445918b5b0c1616f40be4051802604bc26e80510c3e060c0e384df0026071c31e84430b62191c2ed80130b62060c01988d9229239ac04d8ca880a300cc0098183025e2d545918b5b0842182c2de96d505f654c4b39806b16e500ce152801300a200cc1738442806700cc0398221002501ce00985c9002208f4039807880fb237440c88d9228a0f140ec8277032a077c164407980fa00cc03c83990886004c1538ccc80f301e419d80130c7a071c2f8407d8066004c09789f702a627cc31b8013025e137430f80990912240c3f54079802208f403c406b80d6054a03cc013025e187c26e8033073201e40a986371206071c0c1891c80f30a9ca9c8b2a806700cc03bc11d002501ce0098051825e187c0c181c709d500ce019801302620144221919b002604bc30f8183041a18f43e98e0128d21c5c27f89b880a3071c07640338066004c0088051038e0bc439880ce80a3004c097863d0fa614ac0e395eb030600445928b670842182c4d482770bb100ce009803305020a9c5b3403380260a6c1538012805f0ccc2cf4013802600bc19b8033000e00bc20d956d110622ec3858646806700bc2178032805f00bc294802f00a201c6ad7801080a3004c0038be70c1a04c420b844311da1c6c008842902620c42017c007005e01445f78007015e2f8c3108627002604c40388bb5260604cc0af8443088e301a038c0130262259c2218421000e02bc603860b0b7601c2028c02f000e02bc008805117ae01cc11e8ba680e7001c057801109d252fc5db84dd000e02bc009842104120cec4c586210c4e04c410689670daa110c166863717ba1c8438e86070c1616ec053854d11d65acc383932f02021e2c26d4051802210a4009802f08261884003863d006601449818133234e543406880eb04c2129411b8351130603fc186830f1fda176c1d394e70a0e113c27a81b080a3004c09880510886001c057804b089e01cc5248ba280e7001c057804b1492004c2108007015e24ec4cd807191d65acc8f182fb00d703fc3c4871b032a0622028c013000e02bc025856f067601ac02882530c7a3fb42ed8ffe80d7001c009813100220f1413b82c9118e50748728627002207641e2827705920b2c2d7806b2046134405c405192ce2e8a019c02f0c7a224a017c007015e004c0988011082e110c017823d12ce2e9a017c0130262105c2218007082618841068011085200bc600878f0c1a23b438d8501052e01f401a402f802208f40098131082e110c0038967283a2eb446d860d10d6100c4298180803708f40084013854a004c003836680270a441aa8011047a004c00380cf1602239c57980790c1659cc210953105f61c6c5b980ff032a1e240c44013800e2c0400d8af2802301c40088051002600bc0398cd900ee530cb4b803280e70044009802f02aa049a008c01100e304bc2948050802300bc2b4802f0502001c0288175005e0044009825880a300bc31d862700a204bc26e8071025e004c0178011041e01cc32288db10063a4c088861d22d904460098073005e004461d85bd02da268408c88da80e300bc107801106aa0144097829f00e2272c0884071805e0144097829f0502189c0098011168e549444188bb13422d32028c627005e004c028812902c6530c0384163805e336400994c315ed04a60288129024d0556a618b91112a2f22094c0130252001c5ea4129802601cc313802f0022191446d880302c6189c20d9080824f0a4403bc013000e2bda028c013005e001c5ea8569002600bc003828100222f2411a80510c162f3a009c013024e088409396ad005e049c0978013053e137431d81c70022083c46c88db228a200c45a89c11d26263c22a8c7302da1874303854d2c4d004e093812f0a52))))) (q (q (q (ReplayFast.packedGroup 6 0x473c196407b804a110ca59817b00aa014ca86804b2336188410681eb025201a409783810b124e74065802700f60e8a097c007249633f2094c04b05a502f605e883b0f0d015601284430ba652cc8cd812900a904ae81281278f3a00d202ac04b004a110c09380b500d2015406b409780d21dd41ff843510fa220404b8801066e050a06bc0d71ff1049e8cd950d296605ec0d680cb0ba6188410682030a2a049a094c1f30902049e26084d280ab015419b901c80ab001c02a8b5e823b001c1348d8a82330dcc70084130c420094221820d29f64e9c08bc0bd0bfa26e200cc11707fe106c21a887d1102214c43488010032025c19b84b70286128424f90be812f001c04b8331168100660038d5f16ea33f419b8018822f001c5b58d8b1afa3cbc67941138b3246544b24111800e35543bf8d8a81db1e1c2aa876b25cd03ae05a848281c301a4adc82cb00a20e5c85a40d7800e57446aa40d380a209dc165405180a202be0039548814f001c3384097800e21a44298b5f00322d02045c0072b0a2daa034c007048e35541d98cf280a3001c5b5832116a1011e0038b5f075e2daa019c5bf20b50096019805107060092019c051011600cc00fc0970116011c0288069003e466c265804b014e02bc19b83ff22b60ee40698c7c815f022c023809709960524053c04b0116466c00f8b6107fe0ce48ad83b901a62cd204bc01f00a2011c0348c9d01163a142b794b32336132c0258d5102f6355c2d4878f01e2379c49687e701a6338436a88a701ad011e023808b0c3615bc10684132966466c14b8de902f655cc06586330c0e58342ac95e90cc21db404b82c2808f14b4045401f803e014404580338b361f3c70187372d55007e028808b006610a430d820d0826132c3e58501003e3804023946880670b9c0459421006632d40538d8c8067022ca108033195e52cc8cd804b0efe16a40af80d3057231fa019c08b0066029c19d919b00961e3c0698cef04a60a2c8cc40a78efe16a48cd94b302f65434028856f015e03c406b862d014d035e21494cb03660fcc1a992ed12b502be04594b302f6104c057805081a701442b781a90792034c07880a1299606cc2d381a681a701440d48413015f10a430d856f041a14046f491d701961564b6940338c5a50845b3878f084252cca86919b0efe16a40af817b08ca521c0198b63075203ac2ea813e814f0ea4052408b800e022c8a58d55000e022c028823d194e05245af408ba296022a052c78f0842521a04dc41b0495022e173800700a22dac72294b32a1a05ec33b406188360c62028c08b294e0294028808b296e01848cd94b302f6345464682091a36106c315856f0f1e00d43b886330a4e4f8468c84d5039d0186045806101360296a10808a8137026c04594b700a20c7c65185330a4e32a4ab28ca08137022ca5b805116462d54b468a0f12650256003839a8117001c028808b035602145a8408ba9860144a66800716be0c7c6534085800e09ea03ec007170501e60038d8a80ef001c6b64071800e53346aa4051a9860142035c0071c8901561198b4080a30b9c028812b00aa149c0288055000e3a1430f930302f6469c075802702be0d54025806b1a9632646a1878f0b521dfcb468465057224b469a8cdd078e1f9c256827d2a121eaa035c007083e187c981815f234e0344315806b19962cbc669832f1c5a16a43bf9449080624ac0e285e90d3246f2035c209063e001c3158b83171638b420183250b521dfc49591bd0d32071202ac05100aa01863e787ac80ab014400394b302be01540308d3d1932249c6a14061800e52cc0af841f00c233143dc8cca80c3001ca67841f2966057c3dc80071b6e19fc36a844f1a1501560038b8316a201545be40518c56014403084cb000e18ac028806119662dac69582090842104c8cd953d0646362c068968d0eea16a40e2892b10a60a8a030c527000e17cc6598b6b1a5620bc6c9405180a214cc00394b302be32cc6c289271b150146a59815f00a232b46578c8f00ab18440ae40518066108402891471a4a1ee469340519b0e1ee46c6403396ce2c944938b6480370cc40de40138a020e1a008c4b3122a245c8a2886928ce1f1a003c0a50522001c0388010800f0044009801b0066001c08e889517ad006e009800700660d9c22b8b54802700cc0098c430c4e106c0198013000e2e4c587866b110622ec4d08c488023189c01980510022006ca768b5a803700cc2de800700a9004601980130022006c030401180a2183c313864329de004417e80e080ab53b41b340518066004c6248c4f000e01440098033002201543988c1280ab004c019860b161e1acc62186270c8a237c45088db1006236400886ad0132161423a94bf00aa308a028c03300262e4c3138c490c16191446c9149189639ac00d8c12806700cc03b80070066189c028806b0a76105ca7680ce80ef045c003853a80d7001c01980130b8d01462d78032809f176c7dc40338522189c0198013000e01ac028804f0c16588c5cd83ad127e10fa035c0070026183c32188db10065a14a7786c280a301440038033002601ac305894d2c462e6cb4b864711b2236c46f88dd228a214c45a8801109e1fa440c87e700f901ae02886270066190c46c88db11be23748a28853116a200442787e910321f9c03580772d2e01e403ec0130c4e) (q (ReplayFast.packedGroup 6 0xaa414294c304690aa60a981b1051a091c73e882d10060a9e921807880e3004c1aa8070850b0eec1da82170002021414642818936221c464828083d742bc20993372335056e2088e65085618d41078619069619bc33386f70df61e54b31860702b615641d088d1002e0f04142412388521e4c257401f83d6007c65481232de6355a091c1eb003e32a4091942117c5048e0918d73054e44ec62742a7803e32a432b81ea8247007ca7e8ca88233071c10a929c803f35bc01981231aae106400f8c4f0232509c5f1412383d6048c29a8b60800f001c9984037800e00da14ac00705290a9600395aa8343001c0d042a3800e2eca14fc00712e10a6e0038b508533001c64c4297800e2f4a148c00717150a360038b6a8517001c5be4281800e173213dc0071b3d09a60038da884cf001c6654261800e301212fc0071b4509660038c7484af001c6dc4255800e32f2127c007183d092e0038cc48493001c6534247800e32ca11cc00719a508de0038b2e846b001c5f64233800e35f2115c0071acd088e0038b5e8443001c5f0421d800e35c210bc0071aa907ae0038d7483d3001c60441df800e30320eac007173d074e0038bf6839f001c5e141c5800e339a0dec00719b906d60038c888367001c67941b1800e31620d6c00718c5069e0038c6a8313001c6264183800e31c20c0c007163505fe0038d0a82fb001c617417b800e344a0bbc007168105d60038cfc82df001c5824165800e34f20b1c007187d05760038d4682ab001c6a54153800e34aa0a4c0071b6104fe0038c788273001c6db4133800e3692097c0071b3104ae0038b748253001c6af4127800e34d2091c0071aea048ca538be28247007c627812302d635ba091c62f003e313c08b881f1046452440c8ec11a4235bca5f85c3232633a208bc4072545007e0038d7502462f8c0938b61003e045c6ab840b0a5a3584044830b0e5a33a208bc12716c2048c5f183bb2a7235cc08b843910f6220443f86ad100220646b0872f02ee4d6a08bc127066e2d8200fc117003d049e00385351ae9048e0038d75024635cc29a80248247001c6ba861b0c62174432a84c3003d045e00387cf1ae9007e00f8d5707fe2f8c7538d73000e2f8c2108d6f0776299c6278d750c621864515919b2a1a135430080cb23ce001c6ba8619082608a40af919b01a218c4afe8d6907fe548c43d887d1bee22a445a85cf1ac25a5433296a0803f35bc00f8d73022e04666ab842116c2004c62786132399045e0038d6f1aea17442a08d690a8a358422e85bf036e1bac089c90108d9007e21094350066355c49888332cde2f8c00f8b61189e184cb6d405587be015207bceff03923f0a00ac01523f903c630d916b002503b630a80dd226503ae20092e329e5038616886ec81af407409c8f5a81a701bc24540bd8eb64ba204bca0d05d60bb47b7407b8c363982000c0070001018e7db8939006900ce00385350001004e01284432a1a048c00c8527004a110c00c85d12966004c0f980630dde009422180190c62174429994b30026079c0f98297233655cca8680630c3614b405d807b0caa1ed403f820d23d2034485a87890b26148c38d8033017a106c04b87c4817b025c6f38cab196a32b465786d30e1216fc88e40978cbe24ba019c0190a6652cc00981e703e60a5c8cd95732a1a018c29680bb00f647a4019407bab7217ca019c02508861744019841b07fe186c318820d216a1e242c985230e3644f43e2403396c62db45b386d30065004e0128443041a0064318861b233654348f486070aaa14cc209807b00260dcc3c382c30a0e5b44296859880f7508400c4013812e00648cd861b0826009422180130586141c6f480c90ba20a5c03d820d07920e2cb33838701c1025e04b80250886006431885330826004c161919b0c3601ec106950d23d2181c2aa89a5296605ec025861b004a110c28396d10ba20f2406986f501790156830812720d1004e00c807b29f64e9c06b94b303d20094221950d02f6174429984130792004c293950d233652cc14b9667142a0154070cb330255035e04b8019274e53ec01284430c62186ca59807b0826466c106950d23d2181c2aa89a502f6012c29980d38c36009422185d10792004c29380bd841a37a40648a15071a2ccc14c8b3916861b4c25b40138c36083439d852703aa004a04bc52d003101ee00c8025088617449494063804a110ca5981f503ce04641b980630eba03b4857406386e603ac089401980320094221820d0c42466c1b9806300f63804a7d93a701a6166203dc01900f642bc3ae87d280f7006403194fb0ec61662031c01906e6104c31080250886174c0318e0129f64e9c05e4063804a110c2e9801906e61f4c3ae86dd087642bc03185550ed6494a02ac20d044655cc91480f7107e032c2c94019804a110c1068621082652cc03d81f703d20064700946929f64e9c34b811680331f4ca59807b03e607dc1d4805500a6466c06884130c420f241b68775003101eea5980250886025c70094690d2e01ec0fa81e701d9034e4bb8abd052e032c243409780aa466c068950d0096104c03d807f0fa6034c03480bb01ae55cc20d80972a79034ea59807b03ce07d40bd950d0096466c209820d014203c401382970192038402580d3203901ee02a8053009618840128443041a01ec10182d3025e) (ReplayFast.packedGroup 6 0x1f41df8423069606541ce83a10d92184c843821b02be05c40a88dc900124ad4408824c803b060400e828d0802006409f80610f1e0e7a0c5c6d501fb0cfc812401da712007205bd3af016d007611c807d027e00bc00e892b122e38b414d80fd27fa088a07ec5c3076a1dfc3ee87af106a05da00ec18102d6184c0e388b5003a088c1eb80b6803b0604309801d0eea45d405b401d877e0d2c20684271b92568c1be80fd03165bbc73186c929fa0c443ca82650cde09dc00e4239a98605ba0efc181051a05dc1b4828a83b3071c7c78f931f223e540f982811f0d05563098356828b051410b8401031105161fe8405036104fe31580b6827b0cdc10b408b866e022a09cc0f905e63d62099c2490ad2062208cc2f301be15a4125402f800201ec0d087d3000200bc0ef8119229604fa08cc07b028a08e40ec801f023239f4152882c823305540a2823903b2007c09995b1103e04f2017c1d90266007c03d81a1076a04e40178305023204fa0a2c1452986077a0a2c2571b3601eca7e814484af366c03d856900d50766042831882f70ed400f4145827e021400f8257028a0ed40ca8085003e10143118138828b05140bd813f00d6021400f825703b20a9449541d98c564ebc0ec8154828b04fc042801f02d204c40e38133050e0ec40438144826704cc18cc00100f504ce03583c7078a077c0bd800100f604cc0d042a5900604f69218138826704e4017c07b010a007c0b6807b010a007c3bf87d3005e077c2e19193102a205c40e8803123e490c259813d027e110c09985690d5a08e2017c7d3081a01ec042801f07660c6420f82a5005e04fa152c7d300f6021400f8207080a2014aee924301220f8440f8df908460a9218cc7d3081a01ec042801f07660554212802f027e081c20288052bba490c04883e107b6207c6fc82a5878e1c3411c402f80f6021414382a5005d0c160bd85690472021400f8423297e0f1418281548623198455a430f861e0ed41d981ce861f07141de8220861b096c00042fb8c32000204bc0972af90bd63bf818285e7069c14580e70301069e06f80db034d0b861708b6f01b63172178c6b125bd0bb62e18d3085cb037c06d8c52859f0b941678c42831f007c0b4818e85c3037c5b742d388d6385c8a842d18c0228aa166c1d302520eb411942cb82d601da15dc28d00fa0a9c0c0817304450ac63098d94850315741404291a48601f2134c5290522184c13442a78032060472b807c85231004932821b045605cc1344201a3d611b4021820085131bfc39f92e1215d09f639e806a84e3457c4a741cd8daa41541e541c9a73a58320ccc673033207240eb8fe283333bd40e68ee282931a7416140838292020c6c3808d0292020c5168d86810709fc6368199006e09f403d81491b560eec20980c7198e18bc0418289003d020e20d85c3077605b41fe94d30efe52ec45282711d2a21fc3c6808701061f9c8cf87b2851309f403d827f18da052420980c7198e18bc4228d3f0c36084c6f4427f8836066401b94271b5509f629a81488333052413e8535033109f6a538148833301ec0cc8daf1b0e106ca1a88b31265066603d81491b0e0664a108cc6833305240cc801f296e31b4200862f1d5206dc1a583c31a7e4d8c6f287891a0e0ee4030419986aa06640a494a71b0d066600f81490a6a052421780f118da534c43e8803248636aa0c7c01f02da31ca03dc29100f62cc40b08657163905860c7862b052201ec59896f316da106c5c28635080205848ad878f286a24b48d49463032a13dc21685f2831f01ec05b8b3082c301ec59882910776508458340b7a9fa033a03dc07b016e2c1ca53829080f701ec5b6818f163a0ebc0b08b84831f02dc583807b06aa004a0c3c557031d041e2148106816f01ec05b8b6d170a043e2e1816d0efe0eb420c83fd0c5e534ca5d943d10fa21fc4528e950f1a066443487e700620dbc04f868d021d02de144829080f701ec5b68423227e007a046c7cf0ea901ee03d8b1d003e0a4405b8b430afe2d4cb6f808c816f01ec58e842105223e64046c52716fd01ee00f807b2a3602dc148801f296e2c1c03d9539019e108431782a7032a023205bc01f0782061a046cb430eea0a44a5b8b0707762e142e194870f120e8c9b180b71bea2d4c2ce8327011a3c5a0c3c291003e52dc58382a7032a01ec3ba834b2a72033c1dd861b041a108431781870a5a2ddc2e594870f120e8c13e827f22c602e408a859909c60e049ce903480f70a4400f94b7160e54e40678b850b86186cb31834b0776103c210807b27de057c158837d07822d0c21782912d7a0ffc8118e95011b173c0468b768563034437f801f1cd215fc4e18b5285531864a1b42a78c5e0eec1ff8a1c850b18ac2fa945482f30f040bc41af847a08da0a2cfb51dde36f48df41218b6e12ca08dce0305161c2414840b7918e02da038c5a904c101a60008018808f201403c401980d20a1400c816f075e0214110401980d201c4023801902360ebc20d91cd0c2601da08dc3af031101c6a668069010a060420083b902ee530c11b862f0afe0a6c2bd82912dbe14a41454069851a01c4042806880e30a340358285046a0ea41548071085209dc0d795cb2b7214441a9812128f61fd40a2407180e206c41468085042e091c317811b103e0a9a154c285046a0a340388085042e))) (q (ReplayFast.packedGroup 6 0x14cc0d685690326102c30d811f197e2ddc7408a3104b634da0d6c5350327000402982330816047c01786210f9a0c2c132411f823e1cf40c0c0010a95047e20993ef01a2014c0c087cf1aee064c08f8d230b2206b208fc61b082608a40af818100a61f3c6bb84ef195610846bc8611023e52dc6a6828b289235ea08fc1810f9e014c2778cab1af218bc210861b082608a40af950d006e54e42e18d7b040e37a40e182391a9a0ed43bf82b9290e33ac3c4811f086508e639e80530afe33ac37682ae840f084c746419383021f3c02987091aed06068cd80d128d21bfc29a861b284a54342d1820d00a643bc6bb8b6301e2164401b85dd1a464e7c0c990591956026413a87fd102a213448289152036000c8b740eb877603aa049cdf107ba0aaa029c3ff00a60a7c20d8093040e0a945bb8cbf0c5e3aa46d08d3703022fe41dd85c3284e10d450e80612b06058443d887f032a1e2438d9149103239bc07f95bb19fe550c8c9418184be0a7c21780f10301024e12f8657053e097c0b0820701f20b8404987cb1ed5024e029829f0836460cadf827e80a7014c19f82870e7a1bb494d4053853e106c12f809316720d0c1038cf725e2014c0b086571901024e04982078a4e097a049c25f04720a7c2178207085209dc12b8161041a03c42098467006e2c9c65b83bb068610e443e888110a620043f4828907fe21c404982d507110a2614f842904be119c5938343077610e443f87e710fa22a4434887b228a09dc20d851f193e0ff4153878900c21f142f685e30512037c27942a7874e32e41a282d884af08e414f841b04ae2c9c2bc8cb684af0a7c12f842f284200dc89d873101b1081e11c829f085e467415380371bc6036410394fd164d081e12f829f233a08e415380371b9e22043f4887d1006081c0b08413018e32dc648872513a1081e20d821525e2081c12b42a7853e106c12f842f01e250840b08b2725e232da11cc29f0c5e243411c8b4900a634ba152c53304bd0a7e29a825e84f7149c01b425f80020a5413d82e704bd09ee0008295085e04ac042827b0026074c20d89d510f645148a482cd04aa39f4ad08ead293a379c093819501fe1c6c3c495bb02ea02fc04383d31ddd09ee0b08001052a09eca694293885e01aa13dc87d1006490c13d425fa9fa097a148c29322560a44897429385261e5c3d19128852744b43cc912085231e74893428b851614d4009428b9af2353454585d10c62058449b881f104622dc02ed1491d5a568402e914502e61dfc308862f084237dc38c87c70a9a136426b878d0f16589c2b584610f420d1c73d4265881a0a541aa812b02ea51cc34542578262085412b4207856205820c0c1610836184c0c082e12c4906060b086130802106c1d48207086e060440f825785c24412126c34301ba09fa0c0c3952b622d240c08d2e840f184c2008207083621ec43e9149228a09144018ead2b4250d4882821b018a01740a8817111363d420efcd59248636520e6c15f28160a4a0d6c03316c5066658780df188d065e06d92c88317037c06d8c668137066401b4007800e0754110817304c1001e00382cb0311014e20c873d0af205841a1842f026201ac0788037077610e443d91492b4218bc8a2945500a61e340cb8ead020204143c5949d0e3a451ca8b84130136293c69882ed08c21baa04dc4190af20584106862f068610641ff87091446026c8a6919710fa03fc38d885327ca0b544384181866e3d520b0c1ad03be305c0e687cf0f963144632862f02c2060462283fd075e1ce450e8061186e06543c4818b079a2c4c61386ed067a4a6a0c0c16103be305c0d681cd0c5e1f2c63287cf18a20f0c0c0857f186e08e61ff857a830306b40e687cb18ca1f3c6288c270dda0ee4b45416183be305c0d681cd0c5e1f2c63287cf18a22e5c1dd915f186e060443d9149228a39bcad0949d28aa03fc0ca871b0f1256ec0b08c268303077c60b81ad039a1f2c63287cf18a20eec8af8c37084227541e58180839b073462881ad294e1d5411c41cd839a06b430c8c4505ce3184a15823985260e4a0e6c239207e06b430c841105520f0c1e087bf0eea0dd462f8b97184e170c0e6906518ca552c2a480bf053908e60ef8c17035a18641dd83b9075e2e5c6138c45285615fc6308c370f1e386c08485351625077e0d69421035a00ccb798c5116262e5c0ef87cb18ca0d0c6f194fd18c1077e0d686350c323bec32a418b8a6a06b20c0cc450afe309a0b0c6ed031504362e18b668217000409540e3810a002200ecdd900ed002600e800901c61034111830b0b0205da071c01d00121d5200ec07d00320a340c08eb910fa200c004903f29e60aec1e1816e8013007411b8009051a106400c81810802043414d843510fa200c43d914522920a7ca638ead051601f4153810b01c653cc371410d821a088c0048019003a08dc14684190302100421a887b228a45243e9862f2d1a560cad080d90e360654091857f03be1c541f1410d8012006400e8237051a10640c08401086a043443e400983020074004829b27fa088c11b87cd005e52fc0bb86d502c205bc0b48a49066a4fec355416184460f1cad8881f052100260c0801d046e002411187cd005e18bc716892b021b200c1484009830200243e681608013060400e8237080e0a7c392847d2832483c401810d0216) (q (ReplayFast.packedGroup 6 0x6d420c811d100621f46f0411d838a490c0bf407787860f1c000801303f207cc03b82170362047416d807880ef0f0c1e38001002606141d480770312060c103877f024d01de1e1822b03e653f40fc80770492099c0b982071f7101de0008009067a0f0c0fc823700ee081c8114237875201fc1e183c7000200240098185067a051420c84311102213c12982b2846737fcb09828e84570f1c00080d90786004c11582318362011c10b422b87520514114c62b0f1e0182113c48d0db5000e255800284471274001421d893e000a107c49b0005081e2df8002840b172c00141eb8b6a000a0efc5b30005074e24c8002839b125c00141c3892a000a0d7c493000506b624880028333123c001419788ee000a0c9c4a10005061636c800282ef1b4c001411b8dfe046a052c0a508bd022e098808a8193133c064405f80be0bc20bac13101e105be0988012819b033413c4161855203aa0adc0cd2cc5055e1fe84cc8293186c90c803f1215050613787be827f0244a5280d8827b0684004406380c64212097c95f18b502260448002825718440c24129832e0662093d05529a5047e102898d006d026e0fe809a821718e480f40eda4ce052423740eb800201f2066c2fb0c3201f2064c2c724e102de001894720990256000800880a7021404a83d50842107c12481ab29fa375c10e81950c561e3c0298076812b02dc04281c7012a0924213840d01925a5c3e6822b061618540e2830f010e53f431d821d0b6e101ca6d8333104603b440c80ff26e6078a064c085016e025412494fd043a18aca1a85b70f1e24ac4968803235203240d58dd7032a15f42f294da81930214a7e821d286a24bc3f4885f100224b48d4892b10061e3c315802f065e1c94064822b01ba238c194874d02860f640e286cd00fe0c241e29540819318ec213820f0c3a1374303854d21fd025604a8973016d025610a8131038e02dc042802f01b60cec04a81ab297e3d640e293df121102de042813d010a02dc1248217083203ac03b40b7810a085c89d94fd043902960e382ce80fb0214004401b88ba000a004c01b021605bc004807d019a0a3420d8019016e1dd405294fd088502de03e80090036103c732842b019a0d2c70087d32a7a1884106850103d501f6066828d083602dc0b780190012006c2078237023e057c03e85c3287a065431080c908520a6c8af802f06da033411b811f02de002400d807d0b860a3420d8019016e057ca1e8195019210a414d915f005e466ca9c84430eea0ddc3c28783290e40d4118878924d21f0497440c98012466c066828d083602dc00c801b0696103c10683f90192049c3ba837715de521a093c0090c42033400d840f1c0238ec6f4411fa9660022085d4cd001103369fe801a816f18bc06640a58c561e3c2db94868037029414682230012004c0b783ad07fa02dc00d80cf209206ba00dc0a5051a088c004801302de0eb41fe841b016e10d443e885310f645148a48413041a53f411b8de7293a3ab4272891d233652cc3c4871b01fe055c06884292b760fe40bb82d5003502de052828d04460024009816f075a0a6c4eb887b228a02dc0178e2d293e033609f8236816f1cf4052828d04460024009816f075a0a6c4eb887b228a02dc11b810f00f902960528973005d0296111807d0efe02940b785c302da108c00482b9069205da052d14b0011023631680a480bb03448d3811880a7144c8434011876a16dc3c7862b0021000e0468053000632ac08f81611af2042c119942100ba35ec4028d4d082239941a58be50b5605ac21586350c262d8ca6d881f104622fc40c821123260654675823f07823794066815b05c501760468053000653f46554003811a014c119852700a60234119853300a6047c046810b16c625240938d7b02c235e41198d7f228e348c02e85a30ba22f9454d881f104a208c8a491450132200442787e910321f9c756949d0b12162c00180ff0e3656ec675405d811a014c08f816102162d8c0938d7b1af2184ca6d8053011a35dc08f816102162d8c6bf91471a4608cc3188a8b103e208c8a48df7013222dc756858d00ba03fc6a6857f107a02fc7684127824e24acb464127811a014c6bc811f02c2042c5b186131421042e04680530a6a08ca046c129021604bc0468127023e05840ef86151c4a04ac5ab410b821602340939177023e05840e68116825f45dc0468bd922ee047c0b0812724862fca093c10b024e04bcb798c9f011b0234085412f881a042cb5587cf024e207c8a2914922ee04bc186814117b23ab4ad08de7293a39ac07f81950f121c6c6ae95bb1432338ca0080bf24c20a72097c127103e4524095814116ae39f468b412b8a6a042a094c5270215049e08587cf06aa45dc08f818d021607347e1410b824e1d54093810b22ee074c08f8161025205a420680012d2e0c2c095812f02ea02fc06e80871d9e3b84ac595b6824f1f34085c10b005e1034098917703a6528c0ba80bf231d047e08f8193024e1f3ca584127844e047c0c9946f0256081c0178569052a09540e19147024e52fc0d641c3844e064c1e281c2844f452c0c9420783265a5c08f41c3823e064ca37812b02ea074c04380bf010a0a5430f822704a63ba20d6c1d3025605d405f8341010e0ec478b419380a6047c2938232823f06b4029811f1afe14cc0c941ad8326) (ReplayFast.packedGroup 6 0x92c08c87090b2206120c5c3c5030506163b7829883070d540da92491491038e86490d5035e3ca2046c27b0002023206ac0d502fd023613d81e901c615a4151862d04c200242d480eb04421dfcb46808d12620c3c4198ec1297e0a5a071c27b04c200240f481d501b60084071822082ff09ec017414b9e3a06bc85f413b8306052c0d6820f219504d61f292a481ab073c11080d5006d03f600480fd010e3b249a58f6c824b3d241078f368207083c77840f59e8e3d240e18f4081cb3bcc0cc8ef0806b00d48c0903b0f424182070c0352dd21e843cf905a811707644b9808a815f0ccc0be408b815e04c4a61807d01c20cdc1238079042e490c40f868701150386098807d02de0cdc0d84047808e06c206bc17f297e024a065c17d297e093a061c18b01950196061853300ea01944e583c904ee544c07086bb0d720dc2065cef11dee06b477940c380ea019419d802f026201f40288019079209dca8980d705921b7c36240ad830a3bda03ac0ad0115019603a8065015b14cc0cf40758116019603a80ad026200642b7828703f207bc0fa81c71fba3ed40a880c30f2616243c8903300d6019409d81a32072204c424923f201a0adc07240c382620f3402840ad8bae01d605480a103f207bc0fa81310ba205d406c80750c9e194c32581250a4e02b406180cb026a3e72065cf6b01ea562c06590592c1a181a061c0ad026206b40e4813501863d8c7f280f52b1615dc06587e30069030e09a828702624c0416280c301f23d4a061c1970aee00d415a80c3207203961758ff8818704d480480c305d63ef2061c151026203943eb80c3020620dc94a88411c323d5a0e4c1ad050e3e1c7c78f9526020b147c58f89264245843eb4125814201d4325864f0262174406c8175015207bc2938131015a4d3c7c88fdf026a3d7407a958b0196181c0e4877111a901d60ee812500e9077629989ca83b7316c1978c3483b30cec017419f86660cec19b8cf4833b042c026880a8317062c82281af20a1062e0e9821d208100ae7fb802b03160b1c15e819f03b20734111819d217a4e6486a87b51ebd07661038f0f1e363c9c0ed87991e323ca479293991d920bbc3da8f20833f3fdc15a819f1e363c840cc8f1927320bbc764419f8d76073411190bd24a21d8c86a418b840a1bb40c58013017e150c01b418b8316073493890d4833b43443cc90d2805700ac376928f033a062c1119271219106760098537017d062e9388f2880571af47fb8287058e0af40158f0f03163c6401d868d0a323b540ce86e50d1e1a447908f2500be145c791405f84821ac402f86f31086212c3ec9346833b0b1c3b18f2883174a1c9cc875f1d920bbc790402b857a0a1c111818b00560674850402b850e0af40c582230d7a08147fb819d0a321d8c7d086e50d1e067c7b985170055067e35e8763271643143cc90c71d12081c10281df079200dc0ee8c0309f61634406419d8ec64a1a0c5c223040a3fdc86490a7250e4e6428c93c50ebe3dec7d2802b80561fbc42082ef00be43a20a3c52b001104ce6ff83a282570f143e9411d87fa180a07ec0530265037e203831c81bb186c012942b0885024e06e8caf04ce1f3c206830b0125037606f8ccd0256330438480dc81df05dc2f340dd81ba2ebc0198b2b01be33341a183bb087222043f482670a5a03f206fc03316560cdc1bc826681bb10bc0198b2b04ce05d460d80dd01de037c80b8cc081df10bc0198b2b023a099a06fc53f04cd037601983371655024e0c58267012614fc6604093990a03bc657818b0772099c3e5861900662cac19e80dd1836024c0a386ff235e328a06ec26700662cac06f8c8501de32bc1dc8175175e021c06e418b80662cac0778caf04ce062c5d7811d82ea04720c5c0ef195e32140198b2b199a0d94150888081df321413396ab0f9e0674666818b28164eec060956f01de328a0c5c26700662cac642818b175e021c19987cf033a333436a8c1b080e4ffc66085392b9d067629982668317529c133415d8e1203f208ec11d183504ae2938266823b333413388790a4e330207ec1770e9d02c614c874902b9008e00d800302562272009c023002607e487e4023802614cc00ac0b10472008c00a81f903e608ac7dd905b045604746578ccd01fa321208ec55f0aba41a47f0904481bb17fc19e84e08053305406e8cac8047133c3764015847200540098527269d005611c81f90046042c1fb8014804708fc11c86ec802b005411c801303da07e429a810b074a00d406c82370a32008c2ba820f1fbd008e03780bb00520e9401a8dff1fc63e4c80882331ec206740cf80c504862314011410b84aa414482d81992089005612d8131038e07cc0fc856f047e08e437680130a4e4d3c08e83a9002a097c12a851903b2042c7a78f6105023d72085c1350216062a12fc131002a3eec82d90451ec615740c5425b83e6004c11c81f90a4e4d3c11f86ed023a0ea429a807b02ee3eec82d90450aba2c5c5b3827116f1095e832904d041e41b212ac2550386083c8204255a09e06b4821423f8a66004a11cc52d002508de82d85751fc908ae0c281771915060e86090cd0332435a0a5d0bf038642f208ec01301e207cc0a592188163508400940778452085a009c01301620f1c004852f00d5004e1e383c3075200040048013045653f403b81b302fa)))) (q (q (ReplayFast.packedGroup 6 0x16401c8031026e3be2018c03900b200c401582bd0d1e145c01d830305fe42c201dc0310a320af428b831700761b8402f803300362d3202fc05f0a4e14d45a5405f801214ac0b2403980560b1c34a805f00ca016401586950dbe1b8409b80392012194c0a3818080cb00ec01586950dc2019411182eb1ffd019601582c70d2a017e1758ee880b300c402c851900561a541758f8880b314643478f96807700ac34a86930d1e411c1758ffa806300ec3498031208100ee3498031058e3bc437081cd00761a4c01886eb00561b7c01780010676002201dc68f0d2600c488680310d2a1a4c848803985d600aa018c02b057a1a5434786e1007206bc018907d05d642aa018c05f0dc200e40d7802b0d2a1a3c03380310ca6038a018c03900b2017c01886e100560a1c04e87f10076071c1e88065011d027636f802f00be00e437081af00561a543478691050e471c07e9117212a00ec04e81f71fad03f61758741212d019e02f803900621b840d7802b0d2a0a1c28e806710921fcc07e865302560bac08d8f9e8257017c01c80310dc206bc015868f050e3e9c08dc03b038e4f8a07ec0390dc206bc01586950d1e038e84d82eb2231019e28e86e1007206bc015828700ce09b47d4406780be1b7c329812a80bf1b8401c81af044600ac16386950d1e03f41759092807300ac16386950d1e00e478282eb1e7900ee37085e0807300e415e82c70dc2066401d805f1e2607dc2f082c7057a194c78a403b80720b1c34a86e1106e00ec78381f701c6178201dc02b058e1a3c370867b050e00ec175825d05d23d141aa8ecb03ee178402285350a4e26ba02fc2872dd900e601582c70d2a1a3c34886e100be00e409f82eb1e95017e76d82eb1dbd00e602f83c90071017e01582bd058e1a5434782871e0a3c4479e809d106e210447d805f1e7e14741368ed680bf1d0437983010d621caa01cc561007200ac15e82c70d2a19ec143805f08d2222444788410fca027478080670d6e38849378ed30a3a3c2202fc6e103321b7c27480330a96017c16386951e0e038e3298f0c80bf13a436f86e10066152c01582c70d1e0a1c04e88372402017c17580fc80bf0af416386e10ca617742b78f1500ce11fa015c695058e1a4c36f86e100be1464015811b01c61f4c1e885e082371b843498695058e017c28c802b0ca6038a015c02b0296432a02fc6951fee0af416386930d1e1a4436f86e10cf60a1c0b083d102c6017c29380370a6a193c08d90c31e4206bc72a8157219d046e08d80891dd9058e0b0868f0d221b7c3708163087a015e00080570a95058636f8161010d058e0d0809482c30584329902e82c31a547fb82bd058e1a4c34786910dc219ec143805f8056437485190d91e3a42fc01881af21963e8c02f851721b5055e9cf85dc81fb03f479e81991e8904fe84c81af1e1504e6329810a82670f0c0fd412d8eea0582090c3a5026503a62e880e882331e3ca1a940f0f55040e77f904d035e416207ec223035e444206bcef702063bd2065cd9b001102c60bb81df0f6102be752891880a705a402940418002010203ac08903c5010602081b100120cdc03a802f0a5204e203ac04100e9021e00080b080eb000413e800880bb03fc8aa40418082093c0008973001200bc02e91470196058a02ec9730002002401786d501d606241a08287204a4fcc5244041800208bc020817d00124ff4a6181d500ba02bc00481a701f203f202ec009008205f402e83410a5200ba02ec04102fa0024a6181d5010e53f412c93fd03121e3c1298ff704c64d2c1888f268083530c0ea94fd04b20f1402e8163025a375c13b914326ae29940df81b9062e1e240c482dd004e1c6c020862b0d9a1f0c49685b7076a58ba02ed58d29fa096431594c303aa1f340178e2d125a1f9c075818905ea0482028c00901d6188420990af28d21dd4028805d0f9a00640b794b302be01d408c833701d6188420990af0eea51a4028805d0f9a00240b794b302be006403a80d7023310a400c820d048e085c201868710ce04641b540d781d600240b794b302be10a42098621041a106c06b82490546055c08cc34507f214a428040d781d60ffc004801902de0c4c03ac3d300ea4072058c06b001101768ae804b805e014485780eb00120cec0258249297e02c40e2404b805e452c075804b0826292402e94a3039d017601790af28d2002402e800901d6012c0178a490676452c3ba86210c5e1084a5f830f2a72024431b94fb01ae13140b685c3204a521ca1e81770f12065424082d10b4102c636a88ab20490146075804b28d2104c028802f016206ac52494a3037902c6004946900a2076401780eb0356100c310820d02de054c14b9027075a5434a598709016218dc0b28187257d014607581ab08060a6400487cd003205bc0a98051052e2504058862f2a1a52cc43d818700c2287435686370f120654a28405d86aa0cec39e81a1023210f40c5805d1eee1c24125861d23360f141279473069a06d202ec13101b60174127411982320cec2068057027e0d5426e852523464e5c6fe89b7012e0d7c7fb413f8232103402b8355067604c40688183030a0bf416b841f0e4a04fc716892f10be1fa4184826b1c5e1b343a6413f89ba18741aa85e30c5604fc0cb89b9041a3a1c1ac824e832f1cf491986910a4a05dc87141198262) (q (ReplayFast.packedGroup 6 0x1a054c0c7000d029e16180068143380c003409fa84a001a04ed241000d025e3188006812b192c003408f8ba2001a045c5cf000d021e3198006810b175400340738f9e001a036c539000d01ae32a800680c3194c00340578c9e001a029c64d000d012e30c80068093185c00340478f1e011a020c527000d00ee2968006805f28f401793f71dcd00be0eb81d11f5d00763758006801b1bb401586e4801300ec77a904f035e410a003c095000e25cc00381310019001e0358007078e108c3b4806a800f00bc01b84dd00d600bc003803706aa103430e94a301a9001e149802f0342021410b8221001201042038007078e108c12483cf035656c440f801c805f071c0178053005e02140ec95c0805f04c409e87d3004f102caf0800982621f3c3e685690012012c01782fd215e1c94197902901d648cc2c340098f9e1f340ec81310f9a1f3c0758621234a381ca868621260604f42b4841301d608348a594a31fee015c05395390122061c31b80732af2181a000c001294e0024030800101d202a41e481b70a6601f403680270ca20124836406d800206dc2e8852700c20f24100810a804f143c2c98e0507e10026000800901e2018407480a90ba20f244c380a10a4e18dc0db859d0bfa23a428c8903004d01260368001009201840db85d10a4e0f241008086804f009c8ee83ef2ac1021e3d4903080db000402481b70ba2149c03083c90402410a024c1b700c20f2403682f70a220fc400080e9015217444c385270012021c99c80f1009206a44ae8190810f14cc000406d80c20004293800904ee529c0788533009305dc03d8083003631cc6c680491a89018600085d10a4e00240db806107864c9cb1e82030a6652a403e848900da5174b778b330275018600085d10a4e00240db80610406261caef94a90c3603c42058d0080c300042e88009036e0f1c00981fd0ba2149c8f580610a6602060cf822d00f5002629a8001a2ee0004004407d8dda0f24015807080f3064c111910a80ef04947a3407180ca0d7437240698792004a032c6ed00564652004c009001a01aa030d0231dda088c80f405980ca2d64030805916c901860348b290c5e01c458a840100ca2d64004841100c20ea41dc8b3b0afe2de45a586130af61b9c10d807b02be1f2c99591b104a208ea030c071162a01a4594806516b218bc200841912c201841149523015e1e24067887b10fa45248a2880316f2184c8438a852c4a00dc0b880c5107a1b8c5a5407180ca2d6400494b7006e01a459483bb00e221ec27e407180ca2d6400494b7006e01a4594834b2a72033c317840f041a45248a295a11d5a5154a4e819501fe1e2438d834f00e2084c4ae84b505be048c0838273022a4c34066407180d22ca48a2949d0e3618bca2a878922923ab407f95a1032a01945ac8009296e00dc1dd9539019e2d2c8af8a1900f61f2c141406596f2017c0048071162a03c401b8b6500d22ca43bf852d00c901c602f8b65029a2de2034c00900d25bcc5b24069801201a4215842f29fa0364004846722762c52034d421006d019e7f88575223501962e183bb024e05dc087405f88461034222800880b31d543e7800880a300ac376404f92e614cc29b800c80331f3c0784007800e006404340478c56106c89e9454800f530c000807d0ad2063400394fd00b2013a00cc0cb02624e2400640038ac2000a006c00d00fa011c00c821729fa03641ff8076808f0144006804704160032028c00d05ce0e7a023c047073d003603e800d028a0104004801900be022c032821700f201440dd81b280cb106c218887d10064994134405f8082001c0c68fb507a6014420d805f01260a8c0aa824880bf208408b4051842e01e412392430c5e207c8a486871d82054a006c05f01b200240b7806500f2091c11a84210c5e52cc272811100323a342e18abd00ce0144a4382fd02121e2400680bd24d23e4a032c00902de017ca59891d0032057c746814f00ce01440328249044218bc44c406588360ff421a887b229239f403240678826188438a8de880cb106c1fe843510fe1f9c40c873d01260a8c3bf88a50b86464c04f8e9503c21ebc340808901021e3411392eb0349017e02f802500ca52cc0af82e704921324110406580f2091c17c823480bf08c40a2801905ce01da02cc65900e207c202bc1cf04a60882029c053008100ae02b802b0182015c02c80690d1e1a4498a405980ae00ac34a868f21f6017c85d40578d1e1a4436f86e100b2194c02b40598d1e1a4436f8067011e14d4293815b06e60b0c3e780f9012e04a402c80650be63de43d38f7480b3149c04b8535025203e434986910dbe1b8402c8f811efe088c76640598a6a149c09480f90f4e01642f98f7480b30fa41f2805880cb0afc03240978dbe1a4434a85350a4e0fa41f286930dc2025c04e85f300b346ec02c409d9fee0d8486e8f250446431204bc6df0d221a54015809707ca0f9c37082bf15720e72032c3e907ca019204bc3e907ca047c15f80970be601960328314812f574c7fb408f8d1e1a4436f86e100ad019e34786910dbe1b8403380578fa6103402b40678a4e14d401586950d1e0dcc07c809680cb147409a405f85d6423a02cc03b1dea1bc40d7904e8077039411181cd208100e601c81cd0446440a01ccf4103323cda018c1af222500ae34782c70056) (ReplayFast.packedGroup 6 0x2f606f80248173013c0c740b7908a009205ac04f09ce0092059c04f13960092058c96b004902460198090815f00cc06c40aba3260092053c7530049028e8418024813b49940124087810e027204fc1010049026e0828024812b00cc05c408f806602fa046c0db004902160848024810700cc07c407d8286009203dc04f1b1901e60278c7280ef013c65a4075809e34b200fc04f003d01ae0278c5a80d3013c620405f809e308202cc343004901360278082808f00ec01fc225003500e60128033007e003c8ff4035806603640f5803480130024030905c806b00940198089045e066c77a80351fc5009602f8033008e01040128037021a2d9c02c80390826104407c83f5162100e60198047008201645b3803b009a01a2012c04f010e00cc01c804100b2011c038802516221854005807b009601ac3c7803b0012077c0bb9435023224ac496877510061f9c053815b01620fec5aa83630062087a01cd4c3007101c6019807080bf00cc02f40658076081200dc01b040a02ba023c033009e01d40208047006e0eec03d80590836019203ac04f00660ce403d4047809e00cc217807b07fe0ce402380718056036202dd14500b501a600d80ae80cb0ab444087e90076057202bc06d0009015606a80b6809b012c1694013802607f2024c04f1861010e0278cf4803b45dc00e400d80d2003201fd1770179001e0198007019d00f61d6811c80731084019841b164900c601982e501ae0162017c03300b203e4911402b8076000200ec03b000200cc0e38055006600ec02c80bd0016077c07c82e51ec10066b138567025a007a006c0330e45000e1dd8439110221fc45088190fce170c044817703ca000c3d94005805600340198019000a00bc00e81c7016e01bc56c902f20120ba47b5402f838e00340198019000a00bc01f8605016d00be0178fea801b00cc0028feb001a00ac0e380bf058e00ba015c00500260322006c0050066003405f82c70056013c038402fa07e072c7e1401d80d20b0405f4019800a010c0514005800a002c00c804f003a039c836401d800a015c00585a30d9a00740188dd502ad007610e80ae8033013406480f71fd5001600c8039003a44840028f4703a6026c889401d8032007401780f50326073488a402f813600e200ec0190072001600282908033012423a801d0032248c01740198092013c01980750032015401e806522510066027801880eb012402780331fd615cc00c805580ce0362024c04f00663fac02a80fd1e82074400c806701b201940244067a2ee023202ac04f00aa444a022c0452d0203ca01ec5770ae23fca007c00f007a032a031c16d02e62e32028c20500e9005ead292aa801b079c009400b80c20104006800b0096021402881670186019c03c400d8096021402786ed001a00ac02a866900c205045348051010a040a005c0850016013c02a804123be014403081028017021403180510016005c033cdc11ca60874724401780ae0184047808500c6005c3df87bd0d2e143c04a805123f202ac9d481330f0d005e6ff805707d61c0400b80aa80170214047800a80c70184028808500c63bfa028c1ef00a1005e36380170ee1018e83681d320b1004e01d8012802b10049a94013802a004c6ff83a500d20e8a00ac04f002a0194019805122ee167403180d8802b0054028804102260352028c061002b00ec02080148093019c889401581da00540248077016d01260898256802b004c00a868501a50056019809f009245dc027807d0026036402b80150a2e018c028803b01c1005603e94c3013e015c8bb804f002a07fc01d94a91fea01bc2fb409f8166027a028c4cf0d76014437440b3809e01f400980850dda02cc25d83112416021405b40b3809e01f404281f522ee005418383a32d5e5afc334865d26561e1c062407d802602d41e48121009e02d403e80b3079207fc08593970ddd02ce8bb80d9016a038c1d280b281c702d407680e3016d03b6027807c81cf003435e810281c7010403b40e1a69e042a06bc0e7162101368fd804c8177018477f404d80ae02548f5804d0a0613e49d186070cc202ec0ac808f0ab103260208036817701340ac890b2ca5001602080048137010496091eb013502ae043850f0c0d002e020800a80f3015c04a925d0a1e3df203bc4c7269d015635e800c80a71ae4006403980ee01e4890821d220d00c682c8031035a074c79b40319e9206bc885401d8072441c0188f46801301840278009015600dc70b8205003a014c82d821d1de9014e05d850f00a6385c06480e30f6a01bc363805481933924728820f1ca502ee70b810a8157385c08580bb1c2e02aa05dc7b500260e9402a4009801a1af45348008806b16b48ff400980c200d40648008806b01843da868f232a00d2055c0bb0156035a05dc06101ae064c10e801c8157416c111904481470104236402382ee008a009c013016a0002009c01301460002009c08f002602ec01f81ff015603b42ca80e101fb1af4027800c81db02ac07680f1809e1bb2076c0130156023c0ce40bb806600ec05d40eb81b6316a074c3ff26a5025e04b800d00ca165a072c40127e90066006806512c9001e00c800681c75b8c00340dda362001a06ac139000d033e06e8006819b43f400340cb8292001a063c0ed000d0316a1d8006817b05d400340af8de2))) (q (ReplayFast.packedGroup 5 0x2e020804c800b000410a807700f6036c2e1816b1536101c4118819001600347e48a03000a01fc0ca800f0122022c6eb81c7016603ec0198f74801f01ec0b585c31536208c40c80ab0086207c8a28021275e007c0bc8074801b01ec0b585c3042a036c54d8823103202ac021881f117e216c8a286130752033c1a5800d015e08449d781951bca01d2006c00100ee10ac72c8dcd038209dc07f80750166107c53180bc8017000403d816b0b86085406d8a9b104620640558043116e184c03b80190a9e02bc00583a9019e39647df8dcd01ba09dc7b8400b842a0014017808b01063e0a002c2050059000601d8001000e0324000802700090006007800b000200ec102801d008254e40578cdf0141000601d800b001e0004102808900360074039800d1dfd00760bb801c803708140bb801b003b0074836401b808203f48ef8031003600ac02c8c528063315404c80592ad500ae001801b18a500760bb806120b5002e005802b0191002e007803b00ce02bc0ef80c9001305dc005804120b64194029800920be1d04811400f8002003c06a9177000e00ac057801d00d20214a22401da2ee00ac057800700d65a341738933003e22142bf80b10091003e00081c7001e00c401d80890a360072018c06b077610640e3803b040a022403c803d003e18bc05b80690afe00760188048801f009c01d8005811201940e38035001e00e404a80bf000a01bc0208413018e015436680532bd2018400e403581763bd2018c08f01e202b2017c06d00a2015a016c08903c900761028035012e416a000c03b00820854041800122ee004e04680371ed5000610a80830002004c0188f6a8027000420c8013042a56fc0174013842a020c0618f6a8003007405980810002100402d809c8003085401880b5006e1854000800b0025007610a802d006200dc005801d0c2a0004009c92b1262200c41982192b42057c0094001ad1a0004057402d88420824200809d01ca013c8a49145048a21f4440804d1d5a5684a4e8de7100620043f4808d0196027c04d81510e3a1c843c5807d01ae00b43f04013832a004a01bc037011208140308f6101b23bd2051c0611f71027640f887b013a028c0264051832a0142022c04501a5003600680c0809f106cadf404580b20312012c3370049006602780188007000c012403380660112028c0510049005e019801681b7013c0758024812f013c04b4053809e014a014c0290049009e013802481b300cc4c040818066013c04040d781de009206ac04f02fd034e02781db0049033e027817a8197045c01240c5809e04bc01240c3809e093401240bf80665ad2044c0890049) (q (ReplayFast.packedGroup 4 0xc0644001800e00ec0018005000201dc5d48093040e0022003c0030192001c005805901d2001443d914528b201c2005c00100be1004006887d100637cc005400d804a0052002c00322ee0322001c03b0006168c00280890069000e0668002800b000c002804b00e6021a002c1c7011e146c001c00d08220014054803b0002000c020800d000a024c6568411007d000e00080930082001400684110006011c026400580020034002800f182a01ac00880af0c5610ac7df82d5047a461c022805d186900460078001000a53f460a400f801e0014009807900b2378c0084013801e53f4057878f09620a12007c001000a024c001805e801b000400281c7001a024c2e1800f031a304c03180a31f85003e000800f001a024c009801f0007016401d800280270004007800d0126106c2e1803d00760222007c001001a024c64e816d008232b403b85c32336034401d8089004500361058065001a001462a85c3001e0042006c00d002353f4057400d89620eec0068de303c2016405c400f800a071c62a8c43014a18ac3c783b50efe00441ea9486801b596440a40058076001405785b7011200d40e38041042a036410a8012800b53f40008005007602241028041042a071c049816b006a000406c80171f663d3c02c8028800b00141dd80a70c2a) (ReplayFast.packedGroup 0 0xca6180008007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40933 : (runProg 6 (evenMask 217) (s40933,get4 s40933 0) p40933).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6249 := (m.poolC false [10, 27] [12] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h22 h60 h63 h64 h80 h88 h91 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s40933 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3395,(R (R Z7405 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z615,Z4212,Z615,Z615⟩,⟨(R u29 Z1503 29),Z5025,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2322 109),(R Z6122 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z146,Z3617,(R Z7500 u64 64),Z146⟩,⟨(R u91 Z979 91),Z4450,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u103 Z1796 103),Z5198,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2525 49),Z6438,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z302,Z3824,Z7738,Z302⟩,⟨Z1155,(R Z4744 u106 106),Z1155,Z1155⟩,⟨(R u104 Z1962 104),(R Z5383 u106 106),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2737,Z6793,Z2737,Z2737⟩⟩,⟨⟨Z496,Z4052,Z496,Z496⟩,⟨Z1357,(R Z4883 u106 106),Z1357,Z1357⟩,⟨Z2217,(R Z5718 u106 106),Z2217,Z2217⟩,⟨Z2966,Z7019,Z2966,Z2966⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3452,(R (R (R Z7425 u16 16) u80 80) u88 88),(R u65 Z30 65)⟩,⟨Z714,Z4239,Z714,Z714⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5069,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u126 (R u109 Z2365 109) 126),Z6206,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨Z175,Z3656,(R Z7568 u88 88),Z175⟩,⟨Z1003,Z4532,Z1003,Z1003⟩,⟨Z1838,Z5238,Z1838,Z1838⟩,⟨(R u113 Z2558 113),Z6541,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z340,Z3866,(R Z7822 u64 64),Z340⟩,⟨(R u22 Z1203 22),Z4770,(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨(R u103 Z2022 103),Z5517,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u63 Z2792 63),(R Z6824 u88 88),(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨(R Z533 u27 27),(R Z4094 u106 106),(R Z533 u27 27),(R Z533 u27 27)⟩,⟨(R u91 Z1409 91),Z4917,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨Z2241,(R Z5770 u106 106),Z2241,Z2241⟩,⟨(R u60 Z3062 60),(R Z7108 u88 88),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3498,(R (R Z7444 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4296,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1654 u88 88),Z5111,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R (R Z2457 u16 16) u40 40),(R (R (R Z6301 u16 16) u80 80) u88 88),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨Z193,Z3718,(R Z7646 u88 88),Z193⟩,⟨Z1029,Z4576,Z1029,Z1029⟩,⟨(R u104 Z1856 104),(R Z5278 u106 106),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u113 Z2612 113),Z6690,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z3982,(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1220,Z4794,Z1220,Z1220⟩,⟨(R u104 Z2071 104),(R Z5566 u106 106),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z2844,(R Z6855 u64 64),Z2844,Z2844⟩⟩,⟨⟨(R u91 Z557 91),Z4128,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1441 91),Z4946,(R u91 Z1441 91),(R u91 Z1441 91)⟩,⟨Z2257,(R (R Z5970 u16 16) u80 80),Z2257,Z2257⟩,⟨(R u126 (R Z3209 u125 125) 126),(R (R Z7200 u16 16) u80 80),(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3555,(R (R Z7471 u16 16) u80 80),(R u1 Z101 1)⟩,⟨(R Z930 u86 86),Z4403,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1729,Z5151,Z1729,Z1729⟩,⟨(R u113 Z2508 113),(R Z6354 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u22 Z264 22),Z3762,(R (R Z7672 u64 64) u88 88),(R u22 Z264 22)⟩,⟨(R u93 Z1088 93),Z4675,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 Z1906 109),Z5341,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2670,(R Z6763 u64 64),Z2670,Z2670⟩⟩,⟨⟨Z463,Z4013,Z463,Z463⟩,⟨Z1322,Z4834,Z1322,Z1322⟩,⟨Z2156,Z5613,Z2156,Z2156⟩,⟨(R u104 Z2880 104),(R (R Z6939 u16 16) u80 80),(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4163 u106 106),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1477 29),Z4986,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2294 u106 106) u124 124),Z6050,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3325,(R (R Z7298 u16 16) u80 80),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3413,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u1 Z18 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4219,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1527 93),Z5042,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2329,Z6142,Z2329,Z2329⟩⟩,⟨⟨Z159,Z3632,(R Z7510 u88 88),Z159⟩,⟨Z990,Z4455,Z990,Z990⟩,⟨(R u103 Z1809 103),Z5203,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2530 49),(R Z6454 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z308,Z3829,Z7755,Z308⟩,⟨Z1170,Z4751,Z1170,Z1170⟩,⟨Z1968,(R Z5397 u106 106),Z1968,Z1968⟩,⟨(R u22 Z2750 22),Z6802,(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨Z506,Z4066,Z506,Z506⟩,⟨(R u91 Z1389 91),Z4890,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2223,(R Z5732 u106 106),Z2223,Z2223⟩,⟨Z2999,(R (R Z7068 u16 16) u80 80),Z2999,Z2999⟩⟩⟩,⟨⟨⟨Z35,Z3458,(R (R (R Z7430 u16 16) u80 80) u88 88),Z35⟩,⟨(R Z720 u80 80),Z4270,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 (R u91 Z1590 91) 93),Z5079,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u45 Z2386 45),Z6238,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z181,Z3672,Z7590,Z181⟩,⟨Z1007,Z4537,Z1007,Z1007⟩,⟨(R Z1843 u40 40),Z5243,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u49 Z2578 49),Z6558,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u103 Z344 103),Z3881,(R Z7832 u64 64),(R u103 Z344 103)⟩,⟨Z1208,Z4775,Z1208,Z1208⟩,⟨(R u104 (R u103 Z2059 103) 104),Z5536,(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨(R u63 Z2805 63),(R (R Z6828 u64 64) u88 88),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u91 Z541 91),Z4100,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1413,Z4926,Z1413,Z1413⟩,⟨(R u60 Z2245 60),(R Z5797 u106 106),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z3072 60),(R Z7144 u64 64),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3505,(R (R Z7450 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4370,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5120 u106 106),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R Z6310 u16 16) u80 80),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z226 65),Z3726,(R (R Z7651 u64 64) u88 88),(R u65 Z226 65)⟩,⟨(R Z1036 u88 88),Z4599,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1860,(R Z5292 u106 106),Z1860,Z1860⟩,⟨(R u113 Z2616 113),(R Z6719 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u104 Z386 104),Z3988,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R Z1278 u27 27),Z4816,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u104 Z2076 104),Z5573,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R Z2862 u64 64),(R Z6873 u64 64),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z567,Z4145,Z567,Z567⟩,⟨(R u91 Z1447 91),Z4968,(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨(R u60 Z2261 60),Z5986,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7224,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3564,(R (R Z7476 u16 16) u80 80),(R u65 Z115 65)⟩,⟨(R Z934 u86 86),Z4407,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1737,Z5159,Z1737,Z1737⟩,⟨(R u113 Z2512 113),Z6374,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z275,Z3767,(R Z7678 u88 88),Z275⟩,⟨(R u22 Z1107 22),Z4680,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1924,Z5348,Z1924,Z1924⟩,⟨Z2677,(R (R Z6779 u16 16) u80 80),Z2677,Z2677⟩⟩,⟨⟨Z471,(R Z4023 u106 106),Z471,Z471⟩,⟨Z1329,Z4853,Z1329,Z1329⟩,⟨Z2160,Z5621,Z2160,Z2160⟩,⟨(R Z2916 u61 61),(R (R Z6944 u16 16) u80 80),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z594,Z4170,Z594,Z594⟩,⟨(R u93 Z1486 93),(R Z5005 u106 106),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2301 45),Z6066,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3335,(R (R Z7305 u16 16) u80 80),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3427,(R (R Z7416 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R Z4228 u106 106),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5059,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u45 Z2334 45),(R Z6166 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z163,Z3642,(R Z7530 u64 64),Z163⟩,⟨Z994,Z4516,Z994,Z994⟩,⟨Z1821,Z5225,Z1821,Z1821⟩,⟨(R u113 Z2550 113),(R Z6478 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z328,Z3835,Z7777,Z328⟩,⟨Z1193,Z4757,Z1193,Z1193⟩,⟨(R u104 (R u103 Z2006 103) 104),Z5404,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨(R u126 Z2768 126),Z6809,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R Z510 u106 106),Z4079,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u91 Z1394 91),Z4907,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨Z2231,Z5739,Z2231,Z2231⟩,⟨(R u91 Z3041 91),(R (R Z7072 u16 16) u80 80),(R u91 Z3041 91),(R u91 Z3041 91)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3464,(R (R Z7434 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R Z745 u16 16),Z4278,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1627 u16 16),Z5084,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u109 Z2409 109),Z6254,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z185,Z3679,Z7623,Z185⟩,⟨Z1014,Z4556,Z1014,Z1014⟩,⟨Z1847,Z5262,Z1847,Z1847⟩,⟨(R u49 Z2588 49),Z6586,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z353,Z3885,Z353,Z353⟩,⟨(R u22 Z1212 22),Z4780,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R u104 (R u103 Z2063 103) 104),(R Z5544 u106 106),(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,⟨(R u103 Z2819 103),Z6839,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z545,Z4106,Z545,Z545⟩,⟨Z1427,Z4931,Z1427,Z1427⟩,⟨Z2249,Z5807,Z2249,Z2249⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7188 u16 16) u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3527,(R (R Z7455 u16 16) u80 80),Z87⟩,⟨Z883,Z4382,Z883,Z883⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5138,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u104 Z2475 104),(R (R Z6322 u16 16) u80 80),(R u104 Z2475 104),(R u104 Z2475 104)⟩⟩,⟨⟨Z247,Z3738,(R Z7657 u88 88),Z247⟩,⟨(R Z1040 u88 88),Z4604,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1864,Z5299,Z1864,Z1864⟩,⟨(R u60 Z2639 60),(R (R Z6733 u16 16) u80 80),(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R u1 Z408 1),Z3998,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 (R u91 Z1292 91) 93),Z4821,(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨(R u45 Z2089 45),(R Z5601 u106 106),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2867,(R Z6905 u88 88),Z2867,Z2867⟩⟩,⟨⟨Z574,Z4150,Z574,Z574⟩,⟨Z1456,Z4973,Z1456,Z1456⟩,⟨Z2275,Z6018,Z2275,Z2275⟩,⟨Z3310,(R Z7235 u88 88),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3591,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u65 Z125 65)⟩,⟨Z959,Z4429,Z959,Z959⟩,⟨(R Z1762 u106 106),(R Z5173 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2516 113),(R Z6398 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z291,Z3793,(R (R Z7687 u64 64) u88 88),Z291⟩,⟨(R u22 Z1116 22),Z4733,(R u22 Z1116 22),(R u22 Z1116 22)⟩,⟨(R Z1947 u40 40),Z5367,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2681,(R (R Z6783 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨Z477,Z4029,Z477,Z477⟩,⟨Z1336,(R Z4861 u106 106),Z1336,Z1336⟩,⟨Z2197,Z5638,Z2197,Z2197⟩,⟨(R u113 Z2933 113),(R Z6971 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z601,Z4175,Z601,Z601⟩,⟨(R u93 Z1491 93),Z5012,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6090,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3352,(R Z7369 u64 64),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3434,(R (R Z7421 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R Z693 u16 16),Z4232,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1556 29),Z5064,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z6186 u88 88),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z167,Z3651,Z7536,Z167⟩,⟨Z999,(R Z4527 u106 106),Z999,Z999⟩,⟨Z1828,Z5230,Z1828,Z1828⟩,⟨(R u113 Z2554 113),Z6510,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z332,Z3860,(R Z7790 u64 64),Z332⟩,⟨(R Z1198 u88 88),Z4762,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u104 (R u103 Z2010 103) 104),Z5512,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R Z2783 u86 86),(R Z6819 u88 88),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨Z517,Z4085,Z517,Z517⟩,⟨(R u91 Z1404 91),Z4912,(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨Z2237,Z5756,Z2237,Z2237⟩,⟨(R u60 Z3055 60),(R (R Z7079 u16 16) u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3489,(R (R Z7439 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R Z772 u80 80),(R Z4288 u106 106),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1631 u16 16) u64 64),Z5106,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u109 Z2421 109),Z6278,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z189,Z3712,(R Z7641 u88 88),Z189⟩,⟨Z1019,Z4568,Z1019,Z1019⟩,⟨Z1852,(R Z5270 u106 106),Z1852,Z1852⟩,⟨(R u113 Z2602 113),Z6630,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z365,Z3976,Z365,Z365⟩,⟨(R u22 Z1216 22),Z4789,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R u104 Z2067 104),(R Z5552 u106 106),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u103 Z2832 103),Z6849,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u91 Z550 91),Z4123,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u60 Z1431 60),Z4941,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2253,Z5853,Z2253,Z2253⟩,⟨(R u126 (R Z3205 u125 125) 126),(R (R Z7195 u16 16) u80 80),(R u126 (R Z3205 u125 125) 126),(R u126 (R Z3205 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3534,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u1 Z91 1)⟩,⟨(R u22 Z901 22),Z4397,(R u22 Z901 22),(R u22 Z901 22)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5143,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2500 49),(R (R Z6338 u16 16) u80 80),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z260,Z3758,(R Z7668 u88 88),Z260⟩,⟨(R u29 (R u22 Z1050 22) 29),(R Z4652 u106 106),(R u29 (R u22 Z1050 22) 29),(R u29 (R u22 Z1050 22) 29)⟩,⟨(R u45 Z1880 45),Z5330,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u60 Z2648 60),(R (R Z6749 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u65 Z441 65),Z4008,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1310,Z4829,Z1310,Z1310⟩,⟨(R Z2133 u106 106),Z5608,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u104 Z2872 104),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨Z581,Z4155,Z581,Z581⟩,⟨(R u29 Z1470 29),Z4981,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2290 u106 106),Z6034,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3319,(R Z7277 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3613,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u65 Z129 65)⟩,⟨Z968,Z4434,Z968,Z968⟩,⟨(R Z1787 u39 39),Z5183,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2521 113),Z6414,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z297 u86 86),Z3811,Z7699,(R Z297 u86 86)⟩,⟨(R u22 Z1120 22),Z4738,(R u22 Z1120 22),(R u22 Z1120 22)⟩,⟨(R u104 Z1951 104),(R Z5375 u106 106),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u113 Z2720 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z483,Z4034,Z483,Z483⟩,⟨Z1353,(R Z4869 u106 106),Z1353,Z1353⟩,⟨Z2210,(R Z5710 u106 106),Z2210,Z2210⟩,⟨Z2956,(R Z6979 u88 88),Z2956,Z2956⟩⟩,⟨⟨Z611,Z4202,Z611,Z611⟩,⟨(R (R u93 Z1499 93) u125 125),Z5017,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2317 109),Z6106,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3384,(R (R Z7400 u16 16) u80 80),Z3384,Z3384⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3397,(R (R Z7406 u16 16) u80 80),(R u1 Z7 1)⟩,⟨(R Z616 u80 80),Z4214,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 (R u22 Z1505 22) 29),(R Z5036 u106 106),(R u29 (R u22 Z1505 22) 29),(R u29 (R u22 Z1505 22) 29)⟩,⟨(R u109 Z2324 109),Z6126,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z152,Z3618,(R Z7501 u88 88),Z152⟩,⟨(R u91 Z980 91),Z4451,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1799,Z5199,Z1799,Z1799⟩,⟨(R u49 Z2526 49),(R Z6446 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z303,Z3825,(R Z7740 u64 64),Z303⟩,⟨Z1158,Z4745,Z1158,Z1158⟩,⟨(R u104 Z1963 104),Z5384,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u22 Z2738 22),(R Z6794 u88 88),(R u22 Z2738 22),(R u22 Z2738 22)⟩⟩,⟨⟨Z497,Z4055,Z497,Z497⟩,⟨Z1358,(R Z4884 u106 106),Z1358,Z1358⟩,⟨Z2219,Z5719,Z2219,Z2219⟩,⟨(R u126 Z2979 126),(R Z7021 u64 64),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3454,(R (R (R Z7427 u16 16) u80 80) u88 88),(R u65 Z31 65)⟩,⟨Z715,Z4240,Z715,Z715⟩,⟨(R u93 (R u91 Z1580 91) 93),Z5075,(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨Z2382,Z6210,Z2382,Z2382⟩⟩,⟨⟨Z176,Z3660,(R Z7571 u88 88),Z176⟩,⟨Z1004,Z4534,Z1004,Z1004⟩,⟨(R Z1839 u40 40),(R Z5240 u106 106),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2575,Z6542,Z2575,Z2575⟩⟩,⟨⟨(R u103 Z341 103),Z3868,Z7823,(R u103 Z341 103)⟩,⟨(R u22 Z1204 22),Z4771,(R u22 Z1204 22),(R u22 Z1204 22)⟩,⟨(R u103 Z2029 103),Z5532,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2794,(R Z6825 u88 88),Z2794,Z2794⟩⟩,⟨⟨(R Z536 u27 27),(R Z4095 u106 106),(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u91 Z1410 91),Z4921,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨Z2242,Z5774,Z2242,Z2242⟩,⟨(R u60 Z3066 60),(R Z7111 u88 88),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3500,(R (R Z7446 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4298,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1655 u80 80),Z5116,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z6302 u16 16) u80 80) u88 88),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z194,Z3719,(R Z7647 u88 88),Z194⟩,⟨Z1030,(R Z4595 u106 106),Z1030,Z1030⟩,⟨(R u104 Z1857 104),Z5279,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u113 Z2613 113),(R Z6698 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z3983,(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1221,Z4795,Z1221,Z1221⟩,⟨(R u104 Z2072 104),(R Z5567 u106 106),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z2847,Z6863,Z2847,Z2847⟩⟩,⟨⟨(R u91 Z558 91),Z4134,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1442 91),Z4947,(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u60 Z2258 60),Z5974,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R (R Z7201 u16 16) u64 64) u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3559,(R (R Z7472 u16 16) u80 80),(R u1 Z102 1)⟩,⟨(R Z931 u86 86),Z4404,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1730,Z5152,Z1730,Z1730⟩,⟨(R u113 Z2509 113),Z6358,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z265,Z3763,(R Z7674 u88 88),Z265⟩,⟨(R Z1091 u86 86),Z4676,(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5342,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2673,(R (R Z6764 u16 16) u80 80),Z2673,Z2673⟩⟩,⟨⟨Z465,Z4015,Z465,Z465⟩,⟨Z1323,Z4849,Z1323,Z1323⟩,⟨Z2157,(R Z5618 u106 106),Z2157,Z2157⟩,⟨(R u104 Z2883 104),(R (R Z6940 u16 16) u80 80),(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4164 u106 106),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R u29 Z1483 29) u61 61),Z4987,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2297 45),(R Z6054 u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3327,(R (R Z7300 u16 16) u80 80),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3417,(R (R (R Z7411 u16 16) u80 80) u88 88),(R u65 Z19 65)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4220,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1529 93),Z5043,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2330 45),Z6146,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z160,Z3633,(R (R Z7511 u64 64) u88 88),Z160⟩,⟨Z991,Z4513,Z991,Z991⟩,⟨Z1815,Z5204,Z1815,Z1815⟩,⟨(R u49 Z2531 49),(R Z6458 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z314,Z3830,(R Z7758 u64 64),Z314⟩,⟨Z1172,Z4752,Z1172,Z1172⟩,⟨Z1969,(R Z5398 u106 106),Z1969,Z1969⟩,⟨(R u22 Z2753 22),Z6803,(R u22 Z2753 22),(R u22 Z2753 22)⟩⟩,⟨⟨(R Z507 u106 106),Z4069,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u91 Z1390 91),Z4894,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2224,(R Z5733 u106 106),Z2224,Z2224⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R Z7069 u16 16) u80 80),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3460,(R (R (R Z7431 u16 16) u80 80) u88 88),(R u1 Z36 1)⟩,⟨(R Z721 u80 80),Z4272,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 (R u91 Z1591 91) 93),(R Z5081 u106 106),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6242,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨Z182,Z3674,Z7600,Z182⟩,⟨Z1008,Z4538,Z1008,Z1008⟩,⟨(R Z1844 u40 40),Z5258,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u49 Z2579 49),(R Z6566 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3882,(R Z7841 u64 64),(R u103 Z345 103)⟩,⟨Z1209,(R Z4777 u106 106),Z1209,Z1209⟩,⟨(R u104 (R u103 Z2060 103) 104),Z5537,(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,⟨(R Z2810 u39 39),Z6829,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z542,Z4102,Z542,Z542⟩,⟨Z1424,Z4927,Z1424,Z1424⟩,⟨Z2246,(R Z5798 u106 106),Z2246,Z2246⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z7173 u16 16) u80 80),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3506,(R (R Z7451 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4377,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5121,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u104 Z2466 104),(R (R Z6313 u16 16) u80 80),(R u104 Z2466 104),(R u104 Z2466 104)⟩⟩,⟨⟨(R u65 Z227 65),Z3733,(R Z7653 u88 88),(R u65 Z227 65)⟩,⟨(R Z1037 u88 88),Z4600,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u104 Z1861 104),(R Z5293 u106 106),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u113 Z2617 113),Z6726,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u104 Z392 104),Z3994,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u93 (R u91 Z1281 91) 93),Z4817,(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨(R u104 Z2082 104),Z5577,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R (R Z2864 u40 40) u64 64),Z6875,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨Z568,Z4146,Z568,Z568⟩,⟨Z1450,Z4969,Z1450,Z1450⟩,⟨(R u60 Z2262 60),Z5990,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u126 Z3304 126),(R Z7231 u88 88),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3566,(R (R Z7477 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z936,Z4408,Z936,Z936⟩,⟨(R Z1759 u106 106),Z5160,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2513 113),Z6378,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z282,Z3771,(R (R Z7681 u64 64) u88 88),Z282⟩,⟨(R u22 Z1108 22),Z4694,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1943,Z5363,Z1943,Z1943⟩,⟨(R Z2678 u124 124),(R (R Z6780 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z472,(R Z4024 u106 106),Z472,Z472⟩,⟨Z1330,Z4854,Z1330,Z1330⟩,⟨Z2161,(R Z5632 u106 106),Z2161,Z2161⟩,⟨(R u113 Z2921 113),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z595,Z4171,Z595,Z595⟩,⟨(R u93 Z1487 93),Z5006,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2302 45),Z6074,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3337,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3428,(R (R Z7417 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4229,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5060,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u45 Z2336 45),Z6170,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z164,Z3644,Z7532,Z164⟩,⟨Z995,Z4518,Z995,Z995⟩,⟨Z1822,Z5226,Z1822,Z1822⟩,⟨(R u113 Z2551 113),(R (R Z6490 u64 64) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z329,Z3854,(R Z7781 u64 64),Z329⟩,⟨(R Z1195 u88 88),Z4758,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u104 (R u103 Z2007 103) 104),Z5408,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨(R u126 Z2771 126),Z6811,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R Z511 u106 106),Z4080,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R u91 Z1395 91),Z4908,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨Z2232,Z5743,Z2232,Z2232⟩,⟨(R u91 Z3045 91),(R (R Z7075 u16 16) u80 80),(R u91 Z3045 91),(R u91 Z3045 91)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3465,(R (R Z7435 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R Z747 u16 16),Z4280,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1628 u64 64),Z5102,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6258,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z186,Z3707,(R Z7636 u88 88),Z186⟩,⟨Z1015,(R Z4563 u106 106),Z1015,Z1015⟩,⟨(R u104 Z1849 104),Z5263,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u49 Z2589 49),Z6590,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z354,Z3886,Z354,Z354⟩,⟨(R u22 Z1213 22),Z4785,(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨(R u104 (R u103 Z2064 103) 104),Z5545,(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨Z2820,Z6841,Z2820,Z2820⟩⟩,⟨⟨(R u91 Z546 91),Z4107,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u60 Z1428 60),Z4932,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u60 Z2250 60),(R Z5838 u106 106),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R (R Z7190 u16 16) u80 80) u88 88),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3528,(R (R Z7456 u16 16) u80 80),Z88⟩,⟨(R u22 Z894 22),Z4386,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5139,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u104 Z2478 104),(R (R Z6326 u16 16) u80 80),(R u104 Z2478 104),(R u104 Z2478 104)⟩⟩,⟨⟨(R u22 Z250 22),Z3739,(R Z7658 u88 88),(R u22 Z250 22)⟩,⟨(R Z1041 u88 88),Z4607,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1868,Z5303,Z1868,Z1868⟩,⟨(R u60 Z2645 60),Z6734,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u1 Z420 1),Z4005,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 (R u91 Z1293 91) 93),Z4822,(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨(R u45 Z2090 45),Z5602,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2868,(R (R Z6917 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨Z575,Z4151,Z575,Z575⟩,⟨(R Z1465 u124 124),Z4974,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2277,Z6022,Z2277,Z2277⟩,⟨(R (R Z3315 u124 124) u127 127),(R (R Z7237 u64 64) u88 88),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3594,(R (R Z7484 u16 16) u80 80),(R u65 Z126 65)⟩,⟨(R Z960 u27 27),Z4431,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R Z1763 u106 106),(R Z5174 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2517 113),(R Z6402 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3794,Z7688,(R Z294 u86 86)⟩,⟨(R u22 Z1117 22),Z4734,(R u22 Z1117 22),(R u22 Z1117 22)⟩,⟨(R Z1948 u40 40),Z5368,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u49 Z2682 49),(R (R Z6784 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z478,Z4030,Z478,Z478⟩,⟨Z1347,Z4862,Z1347,Z1347⟩,⟨Z2198,Z5639,Z2198,Z2198⟩,⟨(R Z2942 u125 125),(R Z6972 u88 88),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z605,Z4176,Z605,Z605⟩,⟨(R u93 Z1493 93),(R Z5014 u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2313 109),Z6094,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3357,(R Z7382 u64 64),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3437,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u65 Z27 65)⟩,⟨(R Z694 u16 16),Z4235,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5066 u106 106),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u109 Z2359 109),Z6190,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z172,Z3652,(R Z7538 u64 64),Z172⟩,⟨Z1000,(R Z4528 u106 106),Z1000,Z1000⟩,⟨Z1832,Z5231,Z1832,Z1832⟩,⟨(R u113 Z2555 113),Z6518,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z334,Z3861,(R Z7796 u64 64),Z334⟩,⟨(R Z1199 u88 88),Z4763,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u104 (R u103 Z2011 103) 104),(R Z5514 u106 106),(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨Z2787,(R Z6820 u88 88),Z2787,Z2787⟩⟩,⟨⟨Z519,Z4086,Z519,Z519⟩,⟨(R u91 Z1406 91),(R Z4914 u106 106),(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨Z2238,Z5757,Z2238,Z2238⟩,⟨(R u60 Z3056 60),(R (R Z7080 u16 16) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3493,(R (R Z7441 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R Z773 u80 80),Z4293,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z5108 u106 106),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6282,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z190,Z3713,(R (R Z7642 u64 64) u88 88),Z190⟩,⟨Z1023,Z4571,Z1023,Z1023⟩,⟨Z1853,Z5271,Z1853,Z1853⟩,⟨(R u113 Z2603 113),Z6638,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z374 u16 16),Z3978,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u22 Z1217 22),Z4790,(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨(R u104 Z2068 104),Z5553,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R Z2835 u127 127),Z6850,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z551,Z4124,Z551,Z551⟩,⟨(R u60 Z1432 60),Z4942,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u60 Z2254 60),Z5954,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u126 (R Z3206 u125 125) 126),(R (R Z7196 u16 16) u80 80),(R u126 (R Z3206 u125 125) 126),(R u126 (R Z3206 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3536,(R (R Z7468 u16 16) u80 80),(R u1 Z92 1)⟩,⟨(R u22 Z902 22),Z4398,(R u22 Z902 22),(R u22 Z902 22)⟩,⟨Z1712,Z5144,Z1712,Z1712⟩,⟨(R u49 Z2505 49),(R (R Z6342 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u22 Z261 22),Z3759,(R Z7669 u88 88),(R u22 Z261 22)⟩,⟨(R u29 (R u22 Z1051 22) 29),(R Z4655 u106 106),(R u29 (R u22 Z1051 22) 29),(R u29 (R u22 Z1051 22) 29)⟩,⟨(R Z1894 u39 39),(R Z5333 u106 106),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2651,Z6750,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z447 65),Z4010,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1315,(R Z4831 u106 106),Z1315,Z1315⟩,⟨Z2150,(R Z5610 u106 106),Z2150,Z2150⟩,⟨(R u104 Z2874 104),(R (R Z6935 u16 16) u80 80),(R u104 Z2874 104),(R u104 Z2874 104)⟩⟩,⟨⟨Z585,Z4156,Z585,Z585⟩,⟨(R u29 Z1473 29),Z4982,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2291 u106 106) u124 124),Z6038,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3320,(R (R (R Z7295 u16 16) u80 80) u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3614,(R Z7489 u88 88),(R u65 Z130 65)⟩,⟨Z969,(R Z4442 u106 106),Z969,Z969⟩,⟨(R Z1788 u39 39),Z5194,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2522,Z6422,Z2522,Z2522⟩⟩,⟨⟨(R Z298 u86 86),Z3818,(R Z7726 u64 64),(R Z298 u86 86)⟩,⟨(R u22 Z1121 22),Z4740,(R u22 Z1121 22),(R u22 Z1121 22)⟩,⟨(R u104 Z1954 104),Z5376,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u113 Z2726 113),(R (R Z6790 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z486,Z4035,Z486,Z486⟩,⟨Z1354,Z4870,Z1354,Z1354⟩,⟨Z2211,Z5711,Z2211,Z2211⟩,⟨(R u60 Z2960 60),(R (R Z6981 u64 64) u88 88),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨(R Z612 u80 80),Z4203,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1500,(R Z5022 u106 106),Z1500,Z1500⟩,⟨(R u109 Z2318 109),(R (R Z6110 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3385,(R (R Z7401 u16 16) u80 80),Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3399,(R (R Z7408 u16 16) u80 80),(R u1 Z11 1)⟩,⟨(R Z617 u80 80),Z4215,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1506 29),(R Z5037 u106 106),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2326 109),Z6130,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z156,Z3619,(R Z7505 u88 88),Z156⟩,⟨Z985,Z4452,Z985,Z985⟩,⟨Z1800,(R Z5201 u106 106),Z1800,Z1800⟩,⟨(R u49 Z2528 49),(R Z6449 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z305,Z3826,Z7748,Z305⟩,⟨Z1167,Z4746,Z1167,Z1167⟩,⟨(R u104 Z1965 104),Z5385,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2746,Z6797,Z2746,Z2746⟩⟩,⟨⟨Z499,Z4058,Z499,Z499⟩,⟨Z1359,(R Z4885 u106 106),Z1359,Z1359⟩,⟨Z2220,Z5720,Z2220,Z2220⟩,⟨(R u126 Z2990 126),(R Z7030 u64 64),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3455,(R (R (R Z7428 u16 16) u80 80) u88 88),(R u65 Z32 65)⟩,⟨(R Z718 u80 80),Z4258,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1581 93),Z5077,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2383 45),Z6218,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z177,Z3668,(R Z7572 u88 88),Z177⟩,⟨Z1005,Z4535,Z1005,Z1005⟩,⟨(R Z1840 u40 40),Z5241,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u49 Z2576 49),Z6546,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3875,(R Z7826 u64 64),(R u103 Z342 103)⟩,⟨(R u22 Z1205 22),Z4773,(R u22 Z1205 22),(R u22 Z1205 22)⟩,⟨(R u104 (R u103 Z2057 103) 104),Z5533,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨(R u63 Z2796 63),(R Z6826 u88 88),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R Z538 u27 27),(R Z4096 u106 106),(R Z538 u27 27),(R Z538 u27 27)⟩,⟨(R u91 Z1411 91),Z4923,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨Z2243,Z5779,Z2243,Z2243⟩,⟨(R u60 Z3067 60),(R (R Z7117 u64 64) u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3501,(R (R Z7447 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4300,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5117,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R Z6306 u16 16) u80 80),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩⟩,⟨⟨(R u1 Z195 1),Z3721,(R Z7649 u88 88),(R u1 Z195 1)⟩,⟨Z1031,(R Z4596 u106 106),Z1031,Z1031⟩,⟨Z1858,Z5280,Z1858,Z1858⟩,⟨(R u113 Z2614 113),(R Z6710 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z380,Z3984,Z380,Z380⟩,⟨Z1254,Z4813,Z1254,Z1254⟩,⟨(R u104 Z2074 104),(R Z5568 u106 106),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z2853,Z6864,Z2853,Z2853⟩⟩,⟨⟨Z560,Z4135,Z560,Z560⟩,⟨(R u91 Z1444 91),Z4948,(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨(R u60 Z2259 60),Z5978,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7203 u88 88),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3560,(R (R (R Z7473 u16 16) u64 64) u80 80),(R u1 Z103 1)⟩,⟨(R Z932 u86 86),Z4405,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1735,Z5153,Z1735,Z1735⟩,⟨(R u113 Z2510 113),Z6362,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u22 Z266 22),Z3764,(R Z7676 u88 88),(R u22 Z266 22)⟩,⟨(R u22 Z1098 22),Z4677,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5345 u106 106),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2675 u124 124),(R Z6767 u88 88),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z466,Z4016,Z466,Z466⟩,⟨Z1327,Z4850,Z1327,Z1327⟩,⟨Z2158,Z5619,Z2158,Z2158⟩,⟨(R u49 Z2895 49),(R (R Z6941 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z591 u16 16),Z4166,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1484 93),Z5002,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2298 45),Z6058,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3328,(R (R Z7301 u16 16) u80 80),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3422,(R (R Z7412 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R u109 (R u93 Z654 93) 109),(R Z4226 u106 106),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5047,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u45 Z2331 45),Z6154,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z161,Z3639,Z7517,Z161⟩,⟨Z992,Z4514,Z992,Z992⟩,⟨Z1818,Z5222,Z1818,Z1818⟩,⟨(R u49 Z2532 49),(R Z6466 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z317,Z3831,(R Z7762 u64 64),Z317⟩,⟨Z1186,Z4754,Z1186,Z1186⟩,⟨Z1975,(R Z5399 u106 106),Z1975,Z1975⟩,⟨(R Z2755 u62 62),(R Z6805 u64 64),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R Z508 u106 106),Z4070,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R u91 Z1391 91),Z4904,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2229,(R Z5734 u106 106),Z2229,Z2229⟩,⟨(R u63 (R u60 Z3004 60) 63),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3462,(R (R (R Z7432 u16 16) u80 80) u88 88),(R u1 Z37 1)⟩,⟨Z722,Z4274,Z722,Z722⟩,⟨(R u93 Z1593 93),Z5082,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2395 45),(R Z6246 u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z183,Z3675,Z7612,Z183⟩,⟨Z1009,Z4539,Z1009,Z1009⟩,⟨(R u104 Z1845 104),Z5259,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u49 Z2586 49),Z6574,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u103 Z346 103),Z3883,(R Z7842 u64 64),(R u103 Z346 103)⟩,⟨Z1210,Z4778,Z1210,Z1210⟩,⟨(R u104 (R u103 Z2061 103) 104),Z5538,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨(R u103 Z2816 103),Z6830,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z543,Z4103,Z543,Z543⟩,⟨Z1425,Z4928,Z1425,Z1425⟩,⟨Z2247,Z5802,Z2247,Z2247⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7176 u88 88),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3508,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4378,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5122,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u104 Z2469 104),(R (R Z6314 u16 16) u80 80),(R u104 Z2469 104),(R u104 Z2469 104)⟩⟩,⟨⟨(R u65 Z232 65),Z3735,(R Z7654 u88 88),(R u65 Z232 65)⟩,⟨(R Z1038 u88 88),Z4602,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u104 Z1862 104),(R Z5294 u106 106),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2628,Z6728,Z2628,Z2628⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3995,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u93 Z1286 93),(R Z4819 u106 106),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2083,Z5598,Z2083,Z2083⟩,⟨(R (R Z2865 u40 40) u64 64),(R (R Z6886 u16 16) u80 80),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨Z569,Z4147,Z569,Z569⟩,⟨Z1451,Z4970,Z1451,Z1451⟩,⟨Z2264,Z5994,Z2264,Z2264⟩,⟨(R u126 Z3305 126),(R Z7232 u88 88),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3570,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u65 Z117 65)⟩,⟨(R Z957 u27 27),Z4426,(R Z957 u27 27),(R Z957 u27 27)⟩,⟨(R Z1760 u106 106),Z5161,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2514 113),Z6386,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z284,Z3773,(R Z7682 u88 88),Z284⟩,⟨(R u22 Z1111 22),Z4695,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨(R Z1945 u40 40),Z5364,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z2679 u124 124),(R (R (R Z6781 u16 16) u80 80) u88 88),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z475,Z4025,Z475,Z475⟩,⟨Z1332,Z4855,Z1332,Z1332⟩,⟨Z2162,(R Z5633 u106 106),Z2162,Z2162⟩,⟨(R u113 Z2927 113),(R Z6947 u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z599,Z4172,Z599,Z599⟩,⟨(R u93 Z1489 93),Z5007,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2303 45),Z6078,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3339,(R Z7336 u88 88),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3432,(R (R Z7419 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z671,Z4230,Z671,Z671⟩,⟨Z1553,Z5062,Z1553,Z1553⟩,⟨(R u45 Z2338 45),Z6178,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z165,Z3645,Z7534,Z165⟩,⟨Z996,Z4519,Z996,Z996⟩,⟨Z1826,(R Z5228 u106 106),Z1826,Z1826⟩,⟨(R u113 Z2552 113),Z6494,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u103 Z330 103),Z3858,(R Z7786 u64 64),(R u103 Z330 103)⟩,⟨(R Z1196 u88 88),Z4759,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u104 (R u103 Z2008 103) 104),Z5510,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨(R u126 Z2774 126),(R Z6817 u64 64),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨Z512,Z4083,Z512,Z512⟩,⟨(R u91 Z1396 91),Z4910,(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨Z2235,(R Z5754 u106 106),Z2235,Z2235⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7076 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3467,(R (R Z7437 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R Z748 u16 16),(R Z4286 u106 106),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5104,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2412 109),Z6266,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z187,Z3708,(R Z7637 u88 88),Z187⟩,⟨Z1017,(R Z4564 u106 106),Z1017,Z1017⟩,⟨(R u104 Z1850 104),Z5264,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u49 Z2590 49),Z6594,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z356,Z3974,Z356,Z356⟩,⟨(R u22 Z1214 22),Z4786,(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨(R u104 (R u103 Z2065 103) 104),Z5546,(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,⟨(R u103 Z2823 103),Z6842,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z547,Z4108,Z547,Z547⟩,⟨(R u60 Z1429 60),Z4933,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2251,(R Z5839 u106 106),Z2251,Z2251⟩,⟨(R u126 Z3195 126),(R (R Z7191 u16 16) u80 80),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3531,(R (R Z7458 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z898,(R Z4394 u106 106),Z898,Z898⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5141 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2484 u80 80),(R (R Z6330 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u22 Z255 22),Z3741,(R (R Z7659 u64 64) u88 88),(R u22 Z255 22)⟩,⟨Z1042,(R Z4649 u106 106),Z1042,Z1042⟩,⟨Z1871,Z5327,Z1871,Z1871⟩,⟨(R u60 Z2646 60),(R Z6736 u88 88),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u65 Z434 65),Z4006,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1307,Z4827,Z1307,Z1307⟩,⟨(R u109 Z2121 109),Z5603,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u104 Z2869 104),(R (R Z6932 u16 16) u80 80),(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨Z579,Z4152,Z579,Z579⟩,⟨(R u29 Z1468 29),Z4975,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2286,(R Z6026 u64 64),Z2286,Z2286⟩,⟨Z3317,Z7244,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3595,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u65 Z127 65)⟩,⟨(R Z962 u27 27),Z4432,(R Z962 u27 27),(R Z962 u27 27)⟩,⟨Z1765,Z5178,Z1765,Z1765⟩,⟨(R u113 Z2518 113),Z6406,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z295,Z3799,Z7691,Z295⟩,⟨(R u22 Z1118 22),Z4735,(R u22 Z1118 22),(R u22 Z1118 22)⟩,⟨Z1949,Z5369,Z1949,Z1949⟩,⟨(R u113 Z2708 113),(R (R Z6786 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z479,Z4031,Z479,Z479⟩,⟨Z1348,Z4863,Z1348,Z1348⟩,⟨Z2199,Z5643,Z2199,Z2199⟩,⟨Z2946,(R Z6975 u88 88),Z2946,Z2946⟩⟩,⟨⟨Z606,Z4190,Z606,Z606⟩,⟨(R u93 Z1494 93),Z5015,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2314 109),(R Z6098 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3359,(R (R Z7398 u16 16) u80 80),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3439,(R (R (R Z7423 u16 16) u80 80) u88 88),(R u65 Z28 65)⟩,⟨(R Z695 u16 16),Z4236,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1567 29),Z5067,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6194,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z173,Z3653,(R Z7551 u64 64),Z173⟩,⟨Z1001,Z4530,Z1001,Z1001⟩,⟨Z1833,Z5236,Z1833,Z1833⟩,⟨(R u113 Z2556 113),Z6533,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u103 Z335 103),Z3863,Z7818,(R u103 Z335 103)⟩,⟨Z1200,Z4764,Z1200,Z1200⟩,⟨(R u104 (R u103 Z2013 103) 104),Z5515,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R u63 Z2789 63),(R Z6822 u88 88),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨Z525,Z4087,Z525,Z525⟩,⟨(R u91 Z1407 91),Z4915,(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨Z2239,(R Z5768 u106 106),Z2239,Z2239⟩,⟨(R u60 Z3060 60),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3495,(R (R Z7442 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R Z774 u80 80),Z4294,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1645,Z5109,Z1645,Z1645⟩,⟨Z2435,(R (R Z6294 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨Z191,Z3715,(R Z7643 u88 88),Z191⟩,⟨Z1024,Z4572,Z1024,Z1024⟩,⟨Z1854,Z5272,Z1854,Z1854⟩,⟨(R u113 Z2604 113),Z6658,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3979,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1218,(R Z4792 u106 106),Z1218,Z1218⟩,⟨(R u104 Z2069 104),Z5554,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z2840,Z6851,Z2840,Z2840⟩⟩,⟨⟨(R u91 Z554 91),Z4125,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u60 Z1433 60),Z4943,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2255,Z5958,Z2255,Z2255⟩,⟨(R u126 (R Z3207 u125 125) 126),(R (R Z7197 u16 16) u80 80),(R u126 (R Z3207 u125 125) 126),(R u126 (R Z3207 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3538,(R (R Z7469 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z907,Z4401,Z907,Z907⟩,⟨Z1723,Z5148,Z1723,Z1723⟩,⟨(R u113 Z2506 113),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z262,Z3760,(R Z7670 u88 88),Z262⟩,⟨(R u93 Z1082 93),(R Z4656 u106 106),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5335,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2660,(R Z6752 u88 88),Z2660,Z2660⟩⟩,⟨⟨Z455,Z4011,Z455,Z455⟩,⟨Z1316,Z4832,Z1316,Z1316⟩,⟨Z2151,Z5611,Z2151,Z2151⟩,⟨Z2877,(R (R Z6936 u16 16) u80 80),Z2877,Z2877⟩⟩,⟨⟨(R Z586 u16 16),(R Z4161 u106 106),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1474 29),(R Z4984 u106 106),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R Z2292 u106 106) u124 124),(R (R Z6042 u16 16) u80 80),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3321,(R (R Z7296 u16 16) u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z139,Z3615,Z7492,Z139⟩,⟨(R u91 Z970 91),(R Z4443 u106 106),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1789,Z5195,Z1789,Z1789⟩,⟨(R u49 Z2523 49),Z6426,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z299 u86 86),Z3821,Z7734,(R Z299 u86 86)⟩,⟨Z1148,Z4741,Z1148,Z1148⟩,⟨Z1957,Z5377,Z1957,Z1957⟩,⟨(R Z2731 u125 125),(R (R Z6791 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z488,Z4050,Z488,Z488⟩,⟨Z1355,Z4871,Z1355,Z1355⟩,⟨Z2212,Z5712,Z2212,Z2212⟩,⟨(R u60 Z2961 60),Z6987,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R Z613 u80 80),Z4210,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1501 29),Z5023,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2319 109),Z6114,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3392,(R (R Z7402 u16 16) u80 80),Z3392,Z3392⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3412,(R (R Z7409 u16 16) u80 80),(R u1 Z16 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4216,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 (R u22 Z1508 22) 29),(R Z5038 u106 106),(R u29 (R u22 Z1508 22) 29),(R u29 (R u22 Z1508 22) 29)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6134,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z158,Z3620,(R Z7506 u88 88),Z158⟩,⟨Z989,Z4454,Z989,Z989⟩,⟨(R u103 Z1808 103),Z5202,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2529 49),(R Z6450 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z306,Z3827,(R Z7753 u64 64),Z306⟩,⟨Z1169,Z4747,Z1169,Z1169⟩,⟨(R u104 Z1966 104),Z5386,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u22 Z2747 22),Z6799,(R u22 Z2747 22),(R u22 Z2747 22)⟩⟩,⟨⟨Z502,Z4060,Z502,Z502⟩,⟨(R u91 Z1388 91),Z4889,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2222,Z5721,Z2222,Z2222⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R Z7038 u16 16) u80 80),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3456,(R (R (R Z7429 u16 16) u80 80) u88 88),(R u65 Z34 65)⟩,⟨(R Z719 u80 80),Z4262,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1582 93),Z5078,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z6234 u16 16) u80 80),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩⟩,⟨⟨Z178,Z3671,(R (R Z7577 u64 64) u88 88),Z178⟩,⟨Z1006,Z4536,Z1006,Z1006⟩,⟨Z1842,Z5242,Z1842,Z1842⟩,⟨(R u49 Z2577 49),Z6554,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z343,Z3880,(R Z7831 u64 64),Z343⟩,⟨Z1206,Z4774,Z1206,Z1206⟩,⟨(R u104 (R u103 Z2058 103) 104),(R Z5535 u106 106),(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨(R u63 Z2802 63),(R Z6827 u88 88),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z539,Z4099,Z539,Z539⟩,⟨(R u91 Z1412 91),Z4924,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨Z2244,(R Z5796 u106 106),Z2244,Z2244⟩,⟨(R u60 Z3068 60),Z7140,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3503,(R (R Z7448 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4369,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5118,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R Z6309 u16 16) u80 80),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z221 65),Z3722,(R Z7650 u88 88),(R u65 Z221 65)⟩,⟨Z1035,Z4597,Z1035,Z1035⟩,⟨Z1859,Z5281,Z1859,Z1859⟩,⟨(R u113 Z2615 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u104 Z383 104),Z3986,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u29 Z1260 29),Z4815,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u104 Z2075 104),Z5572,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R (R Z2861 u40 40) u64 64),(R Z6868 u64 64),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨Z565,Z4138,Z565,Z565⟩,⟨(R u91 Z1445 91),Z4966,(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨Z2260,(R Z5982 u88 88),Z2260,Z2260⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7212,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3563,(R (R Z7475 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z933,Z4406,Z933,Z933⟩,⟨Z1736,(R Z5158 u106 106),Z1736,Z1736⟩,⟨(R u113 Z2511 113),Z6366,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u22 Z267 22),Z3765,(R (R Z7677 u64 64) u88 88),(R u22 Z267 22)⟩,⟨(R u22 Z1102 22),Z4679,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u109 Z1917 109),Z5347,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2676 u124 124),(R Z6778 u64 64),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z469,(R Z4022 u106 106),Z469,Z469⟩,⟨Z1328,(R Z4852 u106 106),Z1328,Z1328⟩,⟨Z2159,Z5620,Z2159,Z2159⟩,⟨(R u49 Z2908 49),(R (R Z6943 u16 16) u80 80),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z593,Z4167,Z593,Z593⟩,⟨(R u93 Z1485 93),Z5003,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2299 45),Z6062,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3333,(R (R Z7304 u16 16) u80 80),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3424,(R (R Z7413 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R Z4227 u106 106),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1532 93),Z5057,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2333 45),Z6158,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z162,Z3641,(R Z7521 u64 64),Z162⟩,⟨Z993,Z4515,Z993,Z993⟩,⟨Z1820,Z5224,Z1820,Z1820⟩,⟨(R u113 Z2549 113),(R Z6470 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3832,Z7776,(R Z323 u39 39)⟩,⟨Z1190,Z4755,Z1190,Z1190⟩,⟨(R u104 (R u103 Z2004 103) 104),Z5403,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨(R u126 Z2762 126),(R Z6806 u88 88),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R Z509 u106 106),Z4078,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u91 Z1393 91),Z4905,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2230,Z5738,Z2230,Z2230⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R Z7071 u16 16) u80 80),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3463,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R u1 Z38 1)⟩,⟨Z724,Z4276,Z724,Z724⟩,⟨Z1606,Z5083,Z1606,Z1606⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6249,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨Z184,Z3677,(R Z7622 u64 64),Z184⟩,⟨Z1011,Z4555,Z1011,Z1011⟩,⟨Z1846,(R Z5261 u106 106),Z1846,Z1846⟩,⟨(R u49 Z2587 49),Z6578,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z347,Z3884,(R Z7852 u64 64),Z347⟩,⟨Z1211,Z4779,Z1211,Z1211⟩,⟨(R u104 (R u103 Z2062 103) 104),Z5542,(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨Z2817,Z6833,Z2817,Z2817⟩⟩,⟨⟨(R u91 Z544 91),Z4104,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u60 Z1426 60),(R Z4930 u106 106),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 Z2248 60),Z5803,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7187 u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3512,(R (R Z7454 u16 16) u80 80),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4381,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5123,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u104 Z2472 104),(R (R Z6321 u16 16) u80 80),(R u104 Z2472 104),(R u104 Z2472 104)⟩⟩,⟨⟨Z244,Z3737,(R Z7655 u88 88),Z244⟩,⟨Z1039,Z4603,Z1039,Z1039⟩,⟨(R u104 Z1863 104),Z5298,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u60 Z2633 60),(R Z6730 u64 64),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z406,Z3996,Z406,Z406⟩,⟨(R u93 Z1287 93),Z4820,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2084 45),Z5599,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2866 u40 40) u64 64),(R (R Z6902 u16 16) u80 80),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨Z573,Z4148,Z573,Z573⟩,⟨Z1453,(R Z4972 u106 106),Z1453,Z1453⟩,⟨Z2273,Z6014,Z2273,Z2273⟩,⟨(R u126 Z3306 126),(R Z7233 u88 88),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3589,(R (R Z7481 u16 16) u80 80),(R u65 Z118 65)⟩,⟨(R Z958 u27 27),Z4427,(R Z958 u27 27),(R Z958 u27 27)⟩,⟨Z1761,(R Z5172 u106 106),Z1761,Z1761⟩,⟨(R u113 Z2515 113),Z6390,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z288,Z3774,(R (R Z7684 u64 64) u88 88),Z288⟩,⟨(R u22 Z1114 22),Z4696,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R Z1946 u40 40),(R Z5366 u106 106),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R Z2680 u124 124),(R (R Z6782 u16 16) u80 80),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z476,Z4028,Z476,Z476⟩,⟨Z1333,Z4859,Z1333,Z1333⟩,⟨Z2189,(R Z5634 u106 106),Z2189,Z2189⟩,⟨(R u113 Z2928 113),Z6948,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z600,Z4174,Z600,Z600⟩,⟨(R u93 Z1490 93),Z5008,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2306 45),Z6086,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3351,(R (R Z7342 u64 64) u88 88),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3433,(R (R Z7420 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R Z692 u16 16),Z4231,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1555 29),Z5063,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2357 109),Z6182,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z166,Z3649,Z7535,Z166⟩,⟨Z997,(R Z4526 u106 106),Z997,Z997⟩,⟨Z1827,Z5229,Z1827,Z1827⟩,⟨(R u113 Z2553 113),Z6498,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z331,Z3859,Z7788,Z331⟩,⟨(R Z1197 u88 88),(R Z4761 u106 106),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u104 (R u103 Z2009 103) 104),Z5511,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R u126 Z2777 126),(R Z6818 u88 88),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z513,Z4084,Z513,Z513⟩,⟨(R u91 Z1401 91),Z4911,(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨Z2236,Z5755,Z2236,Z2236⟩,⟨(R u60 Z3054 60),(R (R Z7077 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3488,(R (R Z7438 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R Z771 u80 80),(R Z4287 u106 106),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5105,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6270,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z188,Z3710,(R Z7638 u88 88),Z188⟩,⟨Z1018,Z4567,Z1018,Z1018⟩,⟨(R u104 Z1851 104),Z5268,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u49 Z2591 49),(R Z6598 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z359,Z3975,Z359,Z359⟩,⟨(R u22 Z1215 22),Z4788,(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨(R u104 (R u103 Z2066 103) 104),Z5547,(R u104 (R u103 Z2066 103) 104),(R u104 (R u103 Z2066 103) 104)⟩,⟨(R u103 Z2829 103),(R Z6847 u64 64),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u91 Z548 91),Z4122,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1430,Z4939,Z1430,Z1430⟩,⟨(R u60 Z2252 60),(R Z5843 u106 106),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u126 Z3199 126),(R (R Z7192 u16 16) u80 80),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3533,(R (R Z7459 u16 16) u80 80),(R u1 Z90 1)⟩,⟨(R u22 Z900 22),(R Z4395 u106 106),(R u22 Z900 22),(R u22 Z900 22)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5142,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2491 49),(R (R Z6334 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u22 Z259 22),Z3756,(R Z7667 u88 88),(R u22 Z259 22)⟩,⟨(R u29 (R u22 Z1044 22) 29),(R Z4651 u106 106),(R u29 (R u22 Z1044 22) 29),(R u29 (R u22 Z1044 22) 29)⟩,⟨(R u45 Z1879 45),Z5329,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2647,Z6739,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z440 65),Z4007,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1309,Z4828,Z1309,Z1309⟩,⟨(R u109 Z2122 109),Z5604,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2871,(R (R Z6933 u16 16) u80 80),Z2871,Z2871⟩⟩,⟨⟨Z580,Z4154,Z580,Z580⟩,⟨(R u29 Z1469 29),Z4980,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R Z2289 u106 106) u124 124),Z6030,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3318,Z7260,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3596,(R (R Z7486 u16 16) u80 80),(R u65 Z128 65)⟩,⟨(R u91 Z967 91),Z4433,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1774,Z5179,Z1774,Z1774⟩,⟨(R u113 Z2519 113),Z6410,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z296 u86 86),Z3800,(R Z7696 u64 64),(R Z296 u86 86)⟩,⟨(R u22 Z1119 22),Z4737,(R u22 Z1119 22),(R u22 Z1119 22)⟩,⟨(R Z1950 u40 40),Z5373,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 Z2714 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z480,Z4032,Z480,Z480⟩,⟨Z1349,Z4864,Z1349,Z1349⟩,⟨Z2209,Z5708,Z2209,Z2209⟩,⟨(R u60 Z2950 60),(R Z6977 u88 88),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z607,Z4192,Z607,Z607⟩,⟨(R u93 Z1496 93),Z5016,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2315 109),Z6102,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3382,(R (R (R Z7399 u16 16) u80 80) u88 88),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3451,(R (R (R Z7424 u16 16) u80 80) u88 88),(R u65 Z29 65)⟩,⟨Z696,Z4237,Z696,Z696⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5068,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u109 Z2364 109),Z6198,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z174,Z3654,(R Z7556 u64 64),Z174⟩,⟨Z1002,Z4531,Z1002,Z1002⟩,⟨Z1834,Z5237,Z1834,Z1834⟩,⟨(R u113 Z2557 113),Z6534,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u103 Z336 103),Z3864,Z7819,(R u103 Z336 103)⟩,⟨(R u22 Z1202 22),Z4768,(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨(R u103 Z2019 103),Z5516,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2791,(R Z6823 u88 88),Z2791,Z2791⟩⟩,⟨⟨Z530,Z4088,Z530,Z530⟩,⟨(R u91 Z1408 91),Z4916,(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨Z2240,(R Z5769 u106 106),Z2240,Z2240⟩,⟨(R u60 Z3061 60),Z7086,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3496,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u65 Z63 65)⟩,⟨Z776,Z4295,Z776,Z776⟩,⟨(R (R Z1653 u80 80) u88 88),Z5110,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R (R Z2456 u40 40) u64 64),(R (R Z6298 u16 16) u80 80),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩⟩,⟨⟨Z192,Z3716,(R Z7645 u88 88),Z192⟩,⟨Z1025,Z4575,Z1025,Z1025⟩,⟨(R u104 Z1855 104),Z5273,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u113 Z2605 113),(R Z6670 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z3980,(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1219,Z4793,Z1219,Z1219⟩,⟨(R u104 Z2070 104),Z5555,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z2841,Z6852,Z2841,Z2841⟩⟩,⟨⟨(R u91 Z555 91),Z4126,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1440 91),(R Z4945 u106 106),(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u60 Z2256 60),Z5962,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u126 (R Z3208 u125 125) 126),(R (R Z7199 u16 16) u80 80),(R u126 (R Z3208 u125 125) 126),(R u126 (R Z3208 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3540,(R (R Z7470 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z923,Z4402,Z923,Z923⟩,⟨Z1725,(R Z5150 u106 106),Z1725,Z1725⟩,⟨(R u113 Z2507 113),Z6350,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u22 Z263 22),Z3761,(R Z7671 u88 88),(R u22 Z263 22)⟩,⟨(R u93 Z1083 93),(R Z4659 u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1905 109),Z5336,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2667,Z6759,Z2667,Z2667⟩⟩,⟨⟨Z459,Z4012,Z459,Z459⟩,⟨Z1321,Z4833,Z1321,Z1321⟩,⟨Z2152,Z5612,Z2152,Z2152⟩,⟨(R u104 Z2878 104),(R (R Z6937 u16 16) u80 80),(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4162 u106 106),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u29 Z1475 29),Z4985,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R Z2293 u124 124),Z6046,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3323,(R (R Z7297 u16 16) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z141,Z3616,Z7494,Z141⟩,⟨(R u91 Z971 91),Z4445,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1791 u39 39),Z5197,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2524 49),Z6434,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z300,Z3823,Z7735,Z300⟩,⟨Z1154,Z4742,Z1154,Z1154⟩,⟨Z1960,Z5378,Z1960,Z1960⟩,⟨Z2734,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z491,Z4051,Z491,Z491⟩,⟨Z1356,Z4872,Z1356,Z1356⟩,⟨Z2215,Z5713,Z2215,Z2215⟩,⟨(R u60 Z2962 60),Z6998,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z614 u80 80),Z4211,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 (R u22 Z1502 22) 29),Z5024,(R u29 (R u22 Z1502 22) 29),(R u29 (R u22 Z1502 22) 29)⟩,⟨(R u109 Z2321 109),Z6118,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3393,(R (R Z7404 u16 16) u80 80),Z3393,Z3393⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40933 ok40933)
