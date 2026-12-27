import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1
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
private def s27187 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138549404860444) (lf 57349) (lf 57349)) (node (lf 846771849111306380) (lf 9371729710346070769708) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14027423944) (lf 140754334023716) (lf 14027423944) (lf 14027423944)) (node (lf 13724904574675183108148) (lf 8560226089090658467876) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1138699) (lf 100066497396790) (lf 1138699) (lf 1138699)) (node (lf 7986405399) (lf 7896107279136445759534) (lf 7986405399) (lf 7986405399)) (node (lf 48934106603593) (lf 140754334629998) (lf 48934106603593) (lf 48934106603593)) (node (lf 2072701) (lf 1108015258624950320) (lf 2072701) (lf 2072701))) (node (node (lf 116560313360516) (lf 774711497837576220) (lf 116560313360516) (lf 116560313360516)) (node (lf 8523341879) (lf 9371864823832450269238) (lf 8523341879) (lf 8523341879)) (node (lf 1990851) (lf 8707601870102859120652) (lf 1990851) (lf 1990851)) (node (lf 3309861) (lf 1153052360986968152) (lf 3309861) (lf 3309861))) (node (node (lf 96218610196615) (lf 139646433230876) (lf 96218610196615) (lf 96218610196615)) (node (lf 114912455614601) (lf 1130522262853320712) (lf 114912455614601) (lf 114912455614601)) (node (lf 8389501029) (lf 972858889278619668) (lf 8389501029) (lf 8389501029)) (lf 3178857))) (node (node (node (lf 1597587) (lf 963877533915988008) (lf 1597587) (lf 1597587)) (node (lf 131403384971407) (lf 9297978762848117375020) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327403610181) (lf 138004279394352) (lf 64327403610181) (lf 64327403610181)) (node (lf 2023543) (lf 891803990382477350) (lf 2023543) (lf 2023543))) (node (node (lf 11610988677) (lf 116561319460928) (lf 11610988677) (lf 11610988677)) (node (lf 4362526761) (lf 1144009971320225838) (lf 4362526761) (lf 4362526761)) (node (lf 680011) (lf 1153011673687425032) (lf 680011) (lf 680011)) (node (lf 14093884496544902529086) (lf 1098992666072973380) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 5972860937) (lf 954857684640038940) (lf 5972860937) (lf 5972860937)) (node (lf 1728707) (lf 1144026463994478656) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 7969930265536739541004) (lf 16443613413) (lf 16443613413)) (lf 3350935)) (node (node (lf 26940786663433) (lf 810740296198815784) (lf 26940786663433) (lf 26940786663433)) (node (lf 13758980235) (lf 1130533258238197772) (lf 13758980235) (lf 13758980235)) (node (lf 1067481769849749676) (lf 7674584207470803320854) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3162487))) (node (node (node (lf 11074117765) (lf 918841537910636588) (lf 11074117765) (lf 11074117765)) (node (lf 4362477613) (lf 954857685445673004) (lf 4362477613) (lf 4362477613)) (node (lf 1098997070630109332) (lf 1130522267014070342) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16577781975) (lf 1153040263003439142) (lf 16577781975) (lf 16577781975))) (node (node (lf 9597722761) (lf 109962102308936) (lf 9597722761) (lf 9597722761)) (node (lf 94905178124558540946620442) (lf 1144013269854847028) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 138553297895628) (lf 1044909887320522760) (lf 138553297895628) (lf 138553297895628)) (node (lf 3293443) (lf 9076734941847163109446) (lf 3293443) (lf 3293443))) (node (node (lf 1351843) (lf 954862082686615580) (lf 1351843) (lf 1351843)) (node (lf 127008023060679) (lf 9298113888429124780108) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257831) (lf 7305649321597894688782) (lf 15638257831) (lf 15638257831)) (lf 3457353)) (node (node (lf 128104447402149) (lf 954855485616947240) (lf 128104447402149) (lf 128104447402149)) (node (lf 121510062301325) (lf 137998641790996) (lf 121510062301325) (lf 121510062301325)) (node (lf 139654017630382) (lf 1153040261929697302) (lf 139654017630382) (lf 139654017630382)) (lf 3383707))) (node (node (node (lf 13355786375) (lf 1135014320159031342) (lf 13355786375) (lf 13355786375)) (node (lf 7852171285) (lf 9371756733043346669614) (lf 7852171285) (lf 7852171285)) (node (lf 119311441748167) (lf 1130534362850115672) (lf 119311441748167) (lf 119311441748167)) (node (lf 17248887001) (lf 1098987168514752560) (lf 17248887001) (lf 17248887001))) (node (node (lf 14161207443) (lf 116561319559252) (lf 14161207443) (lf 14161207443)) (node (lf 8389140541) (lf 1135006070466150452) (lf 8389140541) (lf 8389140541)) (node (lf 843877) (lf 8560262102494514708488) (lf 843877) (lf 843877)) (node (lf 3244301) (lf 8560262142076933308496) (lf 3244301) (lf 3244301))) (node (node (lf 99517413499013) (lf 6442975260) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933166964745) (lf 137999849668635) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638241481) (lf 1153040261392826382) (lf 15638241481) (lf 15638241481)) (lf 3440987)) (node (node (lf 15771984011) (lf 7896161319033439420456) (lf 15771984011) (lf 15771984011)) (node (lf 12322920488879407054918) (lf 1130517865746268182) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 1990771) (lf 1071946878650023972) (lf 1990771) (lf 1990771)) (lf 107214463729692)))) (node (node (node (node (lf 1106053) (lf 139651063988252) (lf 1106053) (lf 1106053)) (node (lf 8707709974640019669132) (lf 7527082324569524437036) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430150867) (lf 1130517866820010022) (lf 14430150867) (lf 14430150867)) (node (lf 16443662549) (lf 9076734923155465437220) (lf 16443662549) (lf 16443662549))) (node (node (lf 909820592747806859) (lf 963870386754863158) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 135801968418967) (lf 7822338317239982850094) (lf 135801968418967) (lf 135801968418967)) (node (lf 5973401673) (lf 7674476113383164837896) (lf 5973401673) (lf 5973401673)) (node (lf 1711436586065690684) (lf 936857579513495620) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 14429642899) (lf 900812289282998300) (lf 14429642899) (lf 14429642899)) (node (lf 17114325175) (lf 1144014369366736950) (lf 17114325175) (lf 17114325175)) (node (lf 7852597349) (lf 76970377740300) (lf 7852597349) (lf 7852597349)) (node (lf 3227943) (lf 1153052362060709992) (lf 3227943) (lf 3227943))) (node (node (lf 127004935774343) (lf 7527046293573482151976) (lf 127004935774343) (lf 127004935774343)) (node (lf 128107668971721) (lf 1130537656016338952) (lf 128107668971721) (lf 128107668971721)) (node (lf 7315497005) (lf 8560181044298291658772) (lf 7315497005) (lf 7315497005)) (lf 3457387))) (node (node (node (lf 2483101701) (lf 1134999476013858856) (lf 2483101701) (lf 2483101701)) (node (lf 1071961176664260774) (lf 954857684640202796) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12544182333624451366932) (lf 138005219033136) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 69826975031351) (lf 1062940778772693030) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 918828891447050372) (lf 10939531328) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 532533) (lf 7527091336166825705524) (lf 532533) (lf 532533)) (node (lf 1810635) (lf 1153012773199069192) (lf 1810635) (lf 1810635)) (node (lf 141304358953199) (lf 1062968266563715140) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 237595) (lf 1144008871808172060) (lf 237595) (lf 237595)) (node (lf 97926681115943860034904130) (lf 1144030862041055296) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892455) (lf 1153040261258608652) (lf 1892455) (lf 1892455)) (lf 3506497)) (node (node (lf 57727112241161) (lf 7896017203845363302440) (lf 57727112241161) (lf 57727112241161)) (node (lf 42336231399437) (lf 1130485979371716622) (lf 42336231399437) (lf 42336231399437)) (node (lf 1040495) (lf 1062931982679670806) (lf 1040495) (lf 1040495)) (lf 3342711))) (node (node (node (lf 1543577607) (lf 94564442988588) (lf 1543577607) (lf 1543577607)) (node (lf 7717969971) (lf 9371909854331165917228) (lf 7717969971) (lf 7717969971)) (node (lf 48934106587207) (lf 1130537660177088582) (lf 48934106587207) (lf 48934106587207)) (node (lf 140204310323383) (lf 1153052357631524902) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1712271) (lf 954875284275494988) (lf 1712271) (lf 1712271)) (node (lf 2056381) (lf 900818887963639860) (lf 2056381) (lf 2056381)) (node (lf 8523620447) (lf 140746615717896) (lf 8523620447) (lf 8523620447)) (node (lf 3416479) (lf 8781623065464292442182) (lf 3416479) (lf 3416479))) (node (node (lf 1351717) (lf 1144013269854748700) (lf 1351717) (lf 1351717)) (node (lf 1035937878814244998) (lf 1135019264605683788) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577781959) (lf 9002749776382260445198) (lf 16577781959) (lf 16577781959)) (lf 3359055)) (node (node (lf 127554691580068) (lf 1144006672785080360) (lf 127554691580068) (lf 127554691580068)) (node (lf 1062963875027697804) (lf 1130531059751780372) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7449976881) (lf 747687701318516772) (lf 7449976881) (lf 7449976881)) (lf 3506559))) (node (node (node (lf 11208417415) (lf 98960543318068) (lf 11208417415) (lf 11208417415)) (node (lf 134702859460773) (lf 7822239238048180518958) (lf 134702859460773) (lf 134702859460773)) (node (lf 135804250415255) (lf 140754334449752) (lf 135804250415255) (lf 135804250415255)) (node (lf 135256306680024) (lf 1044949469739221040) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 1946329093) (lf 117654187327523) (lf 1946329093) (lf 1946329093)) (node (lf 4094009373) (lf 918834384642506806) (lf 4094009373) (lf 4094009373)) (node (lf 1892581) (lf 9076770936559321677832) (lf 1892581) (lf 1892581)) (node (lf 3244303) (lf 1153040265822011472) (lf 3244303) (lf 3244303))) (node (node (lf 8412526037914533249156) (lf 109957605818396) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535120437257) (lf 17181925403) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449976939) (lf 7674521155976508391444) (lf 7449976939) (lf 7449976939)) (lf 3318163)) (node (node (lf 59926672416805) (lf 9298122875837170237480) (lf 59926672416805) (lf 59926672416805)) (node (lf 12322920488879004368910) (lf 1130534358420930582) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 16577896691) (lf 936838887815807012) (lf 16577896691) (lf 16577896691)) (lf 10939269148)))) (node (node (node (node (lf 1597573) (lf 810740302842593320) (lf 1597573) (lf 1597573)) (node (lf 61026184060967) (lf 9297969755648862617644) (lf 61026184060967) (lf 61026184060967)) (node (lf 14430134419) (lf 1130534359494672422) (lf 14430134419) (lf 14430134419)) (node (lf 16980549813) (lf 1153040262869221412) (lf 16980549813) (lf 16980549813))) (node (node (lf 24740957888517) (lf 1135007169977540662) (lf 24740957888517) (lf 24740957888517)) (node (lf 1107989974220161190) (lf 9371864819434403758126) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 119311441764553) (lf 1153002877594271752) (lf 119311441764553) (lf 119311441764553)) (node (lf 139104127525053) (lf 1071965570347876420) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 963870385950048390) (lf 92365419511836) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1441187619047702576) (lf 963880277192015936) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7315693637) (lf 936825693676273676) (lf 7315693637) (lf 7315693637)) (node (lf 3375405) (lf 1153055660864077932) (lf 3375405) (lf 3375405))) (node (node (lf 8486322021408760414342) (lf 6641611585233067819048) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1044953874766045382) (lf 1130485979237498892) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 139104127639725) (lf 1153035863748902932) (lf 139104127639725) (lf 139104127639725)) (lf 3457393))) (node (node (node (lf 4630618117) (lf 783720904101576748) (lf 4630618117) (lf 4630618117)) (node (lf 8781505959233624260750) (lf 1144008871808335916) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134704470319253) (lf 138003205521476) (lf 134704470319253) (lf 134704470319253)) (node (lf 13798700558169410289718) (lf 936839987327434790) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1215997189164187654) (lf 138546787147840) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 499755) (lf 9297978767246163886132) (lf 499755) (lf 499755)) (node (lf 2056415) (lf 972852292208689160) (lf 2056415) (lf 2056415)) (node (lf 9445881521099197104318) (lf 140753058463812) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1279055281468424212) (lf 918829986595848220) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 97926681115943859833552900) (lf 138546787385408) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274535) (lf 6051198666989325418510) (lf 7047274535) (lf 7047274535)) (lf 3195205)) (node (node (lf 2751766537) (lf 7379517376979811090472) (lf 2751766537) (lf 2751766537)) (node (lf 59928820162573) (lf 137998239301646) (lf 59928820162573) (lf 59928820162573)) (node (lf 8523735143) (lf 140747555242006) (lf 8523735143) (lf 8523735143)) (lf 3375485))) (node (node (node (lf 2617368583) (lf 1144008871808360492) (lf 2617368583) (lf 2617368583)) (node (lf 12282388627) (lf 6715425586424339398702) (lf 12282388627) (lf 12282388627)) (node (lf 65426781003847) (lf 1130531063778312272) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577896681) (lf 118753161936944) (lf 16577896681) (lf 16577896681))) (node (node (lf 1712265) (lf 112163273048140) (lf 1712265) (lf 1712265)) (node (lf 1466539) (lf 7896125296833490157620) (lf 1466539) (lf 1466539)) (node (lf 17114587351) (lf 8707754990291166740488) (lf 17114587351) (lf 17114587351)) (node (lf 3547567) (lf 8707908146763358076998) (lf 3547567) (lf 3547567))) (node (node (lf 88255274414891845003001860) (lf 963870381587218460) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 44535120453701) (lf 9371909876321398472788) (lf 44535120453701) (lf 44535120453701)) (node (lf 1908841) (lf 1062927584633323534) (lf 1908841) (lf 1908841)) (lf 3342675)) (node (node (lf 127554691563656) (lf 900812290893873192) (lf 127554691563656) (lf 127554691563656)) (node (lf 5436432455) (lf 1130538756333289492) (lf 5436432455) (lf 5436432455)) (node (lf 7315726417) (lf 8560036937906308562980) (lf 7315726417) (lf 7315726417)) (lf 139651063988259))) (node (node (node (lf 4899282953) (lf 954870335466537012) (lf 4899282953) (lf 4899282953)) (node (lf 1098981675319574692) (lf 9371765740242601426990) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 9076798002144061571270) (lf 1130538761970434152) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1024123) (lf 1107999865461932080) (lf 1024123) (lf 1024123))) (node (node (lf 46732801187861) (lf 1144031966183538774) (lf 46732801187861) (lf 46732801187861)) (node (lf 16980091061) (lf 1135007169977516086) (lf 16980091061) (lf 16980091061)) (node (lf 1876131) (lf 1153051256106614792) (lf 1876131) (lf 1876131)) (node (lf 3440925) (lf 1153051260938453072) (lf 3440925) (lf 3440925))) (node (node (lf 30239724199943) (lf 1135019264605519900) (lf 30239724199943) (lf 30239724199943)) (node (lf 57730333810761) (lf 1130485978969063432) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906726059) (lf 1153011674492731412) (lf 15906726059) (lf 15906726059)) (lf 3473761)) (node (node (lf 90673421238059478307651620) (lf 9372080988917983051816) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6510223433) (lf 137999715532836) (lf 6510223433) (lf 6510223433)) (node (lf 9224480056519836713138) (lf 7674737337554715590692) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 112163272884252)))) (node (node (node (node (lf 1597575) (lf 918826688060915747) (lf 1597575) (lf 1597575)) (node (lf 91277957880799342247591950) (lf 7527091331768779194412) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 48933972369477) (lf 16844881968) (lf 48933972369477) (lf 48933972369477)) (node (lf 139104664461525) (lf 1153051257985663012) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 9887797121270128132100) (lf 112155286855744) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 9076653868811560468630) (lf 9371900848231422787630) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311374647496) (lf 738665110243147784) (lf 119311374647496) (lf 119311374647496)) (node (lf 9445872513899808129212) (lf 972891874627551300) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 188425) (lf 810742494416699420) (lf 188425) (lf 188425)) (node (lf 614467) (lf 954875276826345536) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 7969885229540465754124) (lf 6778560549) (lf 6778560549)) (lf 3457327)) (node (node (lf 2751782949) (lf 7527055300772736909352) (lf 2751782949) (lf 2751782949)) (node (lf 1044953874766045320) (lf 1130512367516958732) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 130307497500845) (lf 9076861015148939018260) (lf 130307497500845) (lf 130307497500845)) (lf 3228021))) (node (node (node (lf 9463472261) (lf 94568939257900) (lf 9463472261) (lf 9463472261)) (node (lf 3288719401) (lf 918828888426643500) (lf 3288719401) (lf 3288719401)) (node (lf 134705007206549) (lf 138005084799044) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577880247) (lf 8560181054193896308774) (lf 16577880247) (lf 16577880247))) (node (node (lf 11745222791) (lf 139651063988288) (lf 11745222791) (lf 11745222791)) (node (lf 516139) (lf 954862082686713908) (lf 516139) (lf 516139)) (node (lf 1126021967398977738) (lf 140746615554056) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 3162371) (lf 7969930297422576746566) (lf 3162371) (lf 3162371))) (node (node (lf 1826967) (lf 1144009971319816220) (lf 1826967) (lf 1826967)) (node (lf 6912925767) (lf 9298113886230101524552) (lf 6912925767) (lf 6912925767)) (node (lf 6912794663) (lf 1153003977508569102) (lf 6912794663) (lf 6912794663)) (lf 3342661)) (node (node (lf 7046832169) (lf 9297978760649094119464) (lf 7046832169) (lf 7046832169)) (node (lf 12249124496039062568972) (lf 1130534357884059662) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 139654017663206) (lf 8781587010278994346006) (lf 139654017663206) (lf 139654017663206)) (lf 3473789))) (node (node (node (lf 4765048839) (lf 900827139535339566) (lf 4765048839) (lf 4765048839)) (node (lf 1482805) (lf 7822230230848925761582) (lf 1482805) (lf 1482805)) (node (lf 103366625961301253300994070) (lf 1130537660848177232) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577798361) (lf 936857579513495600) (lf 16577798361) (lf 16577798361))) (node (node (lf 10134659219) (lf 1144026468625399884) (lf 10134659219) (lf 10134659219)) (node (lf 1548349) (lf 7896161325630509187124) (lf 1548349) (lf 1548349)) (node (lf 1585320401457315920) (lf 7969930263337716285448) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3293449) (lf 9076861042636729712710) (lf 3293449) (lf 3293449))) (node (node (lf 125905692598437) (lf 109955995140124) (lf 125905692598437) (lf 125905692598437)) (node (lf 48933703852103) (lf 9372081014206750490710) (lf 48933703852103) (lf 48933703852103)) (node (lf 13282128667113555558440) (lf 1153030365788028942) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3424599)) (node (node (lf 11611234443) (lf 7896125290236420390952) (lf 11611234443) (lf 11611234443)) (node (lf 6376005647) (lf 1130494776001740822) (lf 6376005647) (lf 6376005647)) (node (lf 1657385143260479568) (lf 936838887815643172) (lf 1657385143260479568) (lf 1657385143260479568)) (lf 95668450738204))) (node (node (node (lf 11342520453) (lf 107214464090164) (lf 11342520453) (lf 11342520453)) (node (lf 1098981675319459988) (lf 95663954591790) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 9076798002144061472918) (lf 1130538762238869612) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2072827) (lf 1098997064119550000) (lf 2072827) (lf 2072827))) (node (node (lf 116558232961156) (lf 139646433230915) (lf 116558232961156) (lf 116558232961156)) (node (lf 4362592311) (lf 7822338321638029361206) (lf 4362592311) (lf 4362592311)) (node (lf 1892515) (lf 7305577262904345001996) (lf 1892515) (lf 1892515)) (node (lf 3178789) (lf 1153055658985029712) (lf 3178789) (lf 3178789))) (node (node (lf 88859811084653856798556166) (lf 117654187327516) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99135754527527676485877768) (lf 1130512367248523272) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1941613) (lf 1071938082557001748) (lf 1941613) (lf 1941613)) (lf 3162467)) (node (node (lf 130303739125925) (lf 7527055302971760164908) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436448841) (lf 936838887815544859) (lf 5436448841) (lf 5436448841)) (node (lf 68727329300533) (lf 8781541981979301953572) (lf 68727329300533) (lf 68727329300533)) (lf 117653516083228))))) (node (node (node (node (node (lf 548871) (lf 138551552344092) (lf 548871) (lf 548871)) (node (lf 1062952877763674276) (lf 6715425585324827770924) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 5839167571) (lf 137999849750566) (lf 5839167571) (lf 5839167571)) (node (lf 112434676543674628493180980) (lf 8707800041680603316260) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1006739467) (lf 107214598045750) (lf 1006739467) (lf 1006739467)) (node (lf 65424633258023) (lf 900815589428756526) (lf 65424633258023) (lf 65424633258023)) (node (lf 5973401685) (lf 1130538762775740532) (lf 5973401685) (lf 5973401685)) (node (lf 1711436586065756268) (lf 140753326932016) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1237015) (lf 810740295393411100) (lf 1237015) (lf 1237015)) (node (lf 8523341871) (lf 9371900852629469298742) (lf 8523341871) (lf 8523341871)) (node (lf 8929278100447367282850) (lf 9002749775282748817420) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326245) (lf 1153055659521900632) (lf 3326245) (lf 3326245))) (node (node (lf 127005338443943) (lf 1144052852273938460) (lf 127005338443943) (lf 127005338443943)) (node (lf 128107668906183) (lf 1130531058946473992) (lf 128107668906183) (lf 128107668906183)) (node (lf 7315693613) (lf 140747421024276) (lf 7315693613) (lf 7315693613)) (lf 3211625))) (node (node (node (lf 7158066364012550996100) (lf 92369916264488) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 131404458746023) (lf 9371765739143089799212) (lf 131404458746023) (lf 131404458746023)) (node (lf 48933972254741) (lf 138004547862576) (lf 48933972254741) (lf 48933972254741)) (node (lf 69826975260759) (lf 936839987327270950) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 13758472325) (lf 117658683621440) (lf 13758472325) (lf 13758472325)) (node (lf 532535) (lf 9372080992216517935150) (lf 532535) (lf 532535)) (node (lf 12765696389844098957338) (lf 747672308155727880) (lf 12765696389844098957338) (lf 12765696389844098957338)) (node (lf 14093884496544902398014) (lf 1107999865461932100) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 729109) (lf 963864884028997660) (lf 729109) (lf 729109)) (node (lf 46734412161093) (lf 963886874261880896) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676901) (lf 8560226075896518934540) (lf 15906676901) (lf 15906676901)) (lf 3375425)) (node (node (lf 57727649128487) (lf 7379508369780556333096) (lf 57727649128487) (lf 57727649128487)) (node (lf 15772246155) (lf 1130534357749841932) (lf 15772246155) (lf 15772246155)) (node (lf 9298226494919463764140) (lf 1153011674626949142) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3211639))) (node (node (node (lf 11074183301) (lf 954870334929666092) (lf 11074183301) (lf 11074183301)) (node (lf 4362477609) (lf 9371900847131911159852) (lf 4362477609) (lf 4362477609)) (node (lf 1098999269653364884) (lf 1130531063107223622) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577781943) (lf 1153049059096592422) (lf 16577781943) (lf 16577781943))) (node (node (lf 1171597) (lf 109964249792584) (lf 1171597) (lf 1171597)) (node (lf 1564861) (lf 7527172400960118521908) (lf 1564861) (lf 1564861)) (node (lf 1826911) (lf 1062924286098440200) (lf 1826911) (lf 1826911)) (node (lf 3318163) (lf 1153035867104346182) (lf 3318163) (lf 3318163))) (node (node (lf 1368227) (lf 963869282075574300) (lf 1368227) (lf 1368227)) (node (lf 127008023044231) (lf 9371900864724097204300) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577847527) (lf 7674584203072756809742) (lf 16577847527) (lf 16577847527)) (lf 3391821)) (node (node (lf 128104447402121) (lf 963862685005905960) (lf 128104447402121) (lf 128104447402121)) (node (lf 130306155323533) (lf 137998641954836) (lf 130306155323533) (lf 130306155323533)) (node (lf 1144045712696983726) (lf 9076861016248450646038) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3408255))) (node (node (node (lf 10134610055) (lf 819754099167117364) (lf 10134610055) (lf 10134610055)) (node (lf 64324987297813) (lf 819750793988456494) (lf 64324987297813) (lf 64324987297813)) (node (lf 122610110881991) (lf 1130537661385048152) (lf 122610110881991) (lf 122610110881991)) (node (lf 1153056760913527000) (lf 1107994367903711280) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 945853788350218387) (lf 1135023667417153620) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 4094074925) (lf 1144013269855109172) (lf 4094074925) (lf 4094074925)) (node (lf 942181) (lf 8707836055084459556872) (lf 942181) (lf 942181)) (node (lf 3293453) (lf 8707836094666878156880) (lf 3293453) (lf 3293453))) (node (node (lf 125906229502117) (lf 138546787123228) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259986953) (lf 138003205521435) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241449) (lf 1153049057485979662) (lf 15638241449) (lf 15638241449)) (lf 3473755)) (node (node (lf 8633859947400709554314) (lf 954855486422417448) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12322848423588385046542) (lf 1130522263792844822) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 7986913395) (lf 1098968476816900132) (lf 7986913395) (lf 7986913395)) (lf 100066497314844)))) (node (node (node (node (lf 1138821) (lf 774711505823563816) (lf 1138821) (lf 1138821)) (node (lf 1062952877763625100) (lf 7822230229749414133804) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16309199059) (lf 1130522264866586662) (lf 16309199059) (lf 16309199059)) (node (lf 16443662517) (lf 1153035864822644772) (lf 16443662517) (lf 16443662517))) (node (node (lf 1155085) (lf 100066497658934) (lf 1155085) (lf 1155085)) (node (lf 105015642742935) (lf 7896125293534955274286) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287332425) (lf 666607514862911496) (lf 53332287332425) (lf 53332287332425)) (node (lf 141304224719085) (lf 972886377069330500) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12282159239) (lf 918826688060915740) (lf 12282159239) (lf 12282159239)) (node (lf 1564847) (lf 9372080996614564446262) (lf 1564847) (lf 1564847)) (node (lf 7047258181) (lf 891789696731316236) (lf 7047258181) (lf 7047258181)) (node (lf 3260711) (lf 9076870070726705397868) (lf 3260711) (lf 3260711))) (node (node (lf 100617059360903) (lf 7822194198753371848744) (lf 100617059360903) (lf 100617059360903)) (node (lf 119311039013001) (lf 1130538755527983112) (lf 119311039013001) (lf 119311039013001)) (node (lf 68726792429645) (lf 9076689878363098628116) (lf 68726792429645) (lf 68726792429645)) (lf 3285391))) (node (node (node (lf 4630585349) (lf 1135014319756378152) (lf 4630585349) (lf 4630585349)) (node (lf 1071952929991475342) (lf 963864884029161516) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12544308436063486623764) (lf 17181925424) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 13798732086116386390102) (lf 1107976775717486630) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 1171471) (lf 6442999872) (lf 1171471) (lf 1171471)) (node (lf 434217) (lf 7822239241346715402292) (lf 434217) (lf 434217)) (node (lf 2056413) (lf 74771354484744) (lf 2056413) (lf 2056413)) (node (lf 141304358887647) (lf 1098997064119550020) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 221203) (lf 810743593928343580) (lf 221203) (lf 221203)) (node (lf 97926090784102505085681668) (lf 117654187327552) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7449944167) (lf 1153049057351761932) (lf 7449944167) (lf 7449944167)) (lf 3522881)) (node (node (lf 3288670245) (lf 810740298346299432) (lf 3288670245) (lf 3288670245)) (node (lf 59928551710733) (lf 1130493675953225742) (lf 59928551710733) (lf 59928551710733)) (node (lf 8523735087) (lf 1107967979624464406) (lf 8523735087) (lf 8523735087)) (lf 3449251))) (node (node (node (lf 2617319431) (lf 107213927219244) (lf 2617319431) (lf 2617319431)) (node (lf 12282405043) (lf 1135001672419639340) (lf 12282405043) (lf 12282405043)) (node (lf 65426915254343) (lf 1130538759688732742) (lf 65426915254343) (lf 65426915254343)) (node (lf 140204310192311) (lf 1153055656166457382) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1155209) (lf 963882483530252364) (lf 1155209) (lf 1155209)) (node (lf 1564851) (lf 9298059832039456702516) (lf 1564851) (lf 1564851)) (node (lf 778327) (lf 7674737322161552801800) (lf 778327) (lf 778327)) (node (lf 3449251) (lf 9002983994349209714758) (lf 3449251) (lf 3449251))) (node (node (lf 29140078370853) (lf 100059853537308) (lf 29140078370853) (lf 29140078370853)) (node (lf 8486466154191170060422) (lf 1144026463994642508) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781927) (lf 9076536752677232869390) (lf 16577781927) (lf 16577781927)) (lf 3457359)) (node (node (lf 1044928033423917192) (lf 7527172394363048755240) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8707854109071898132620) (lf 1130533258775068692) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449944145) (lf 7305658340891777351716) (lf 7449944145) (lf 7449944145)) (lf 3539327))) (node (node (node (lf 13355901063) (lf 900827139937992756) (lf 13355901063) (lf 13355901063)) (node (lf 134702859460757) (lf 7896026214343152943150) (lf 134702859460757) (lf 134702859460757)) (node (lf 118211661586583) (lf 1130533264412213352) (lf 118211661586583) (lf 118211661586583)) (node (lf 140753999036632) (lf 1062963868517138480) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 3557007381) (lf 117654187327555) (lf 3557007381) (lf 3557007381)) (node (lf 8389107757) (lf 954863182198341686) (lf 8389107757) (lf 8389107757)) (node (lf 1925349) (lf 1153040260990173192) (lf 1925349) (lf 1925349)) (node (lf 3424537) (lf 1153049061915164752) (lf 3424537) (lf 3424537))) (node (node (lf 8412526040113556504708) (lf 1135017065582231580) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57730333745221) (lf 1130480481410842632) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315742795) (lf 7305649324896429572116) (lf 7315742795) (lf 7315742795)) (lf 3375457)) (node (node (lf 33538393350157) (lf 9371909852132142661672) (lf 33538393350157) (lf 33538393350157)) (node (lf 1712209) (lf 1130537656955863062) (lf 1712209) (lf 1712209)) (node (lf 16443662547) (lf 972867685371641892) (lf 16443662547) (lf 16443662547)) (lf 4496818204)))) (node (node (node (node (lf 1138823) (lf 819747502097350696) (lf 1138823) (lf 1138823)) (node (lf 61026184060943) (lf 9371756731943835041836) (lf 61026184060943) (lf 61026184060943)) (node (lf 16309182611) (lf 1130537658029604902) (lf 16309182611) (lf 16309182611)) (node (lf 16443547861) (lf 8781695104366632828964) (lf 16443547861) (lf 16443547861))) (node (node (lf 42333143932933) (lf 1144014371850010678) (lf 42333143932933) (lf 42333143932933)) (node (lf 1107989974220161174) (lf 7896161322331974303790) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14564384981) (lf 7674521149379438624776) (lf 14564384981) (lf 14564384981)) (node (lf 9445872513900345131228) (lf 1098987168514752580) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1543675913) (lf 1134999473395925020) (lf 1543675913) (lf 1543675913)) (node (lf 1597507) (lf 109957605818432) (lf 1597507) (lf 1597507)) (node (lf 7315693605) (lf 972854491232108556) (lf 7315693605) (lf 7315693605)) (node (lf 3391789) (lf 1153056760375722092) (lf 3391789) (lf 3391789))) (node (node (lf 8486322024707295297670) (lf 6715398561528040243240) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 972891882211819656) (lf 1130493675819008012) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 130307900154029) (lf 8781623037976501747732) (lf 130307900154029) (lf 130307900154029)) (lf 3482023))) (node (node (node (lf 2483200005) (lf 810742501865848876) (lf 2483200005) (lf 2483200005)) (node (lf 26941189365801) (lf 7896107278036934131756) (lf 26941189365801) (lf 26941189365801)) (node (lf 134705007239381) (lf 138004279394372) (lf 134705007239381) (lf 134705007239381)) (node (lf 13798732086115580952630) (lf 972868784883269670) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 1171595) (lf 138551552344128) (lf 1171595) (lf 1171595)) (node (lf 499739) (lf 9371765743541136310324) (lf 499739) (lf 499739)) (node (lf 1728715) (lf 1044909887320358920) (lf 1728715) (lf 1728715)) (node (lf 9408965512754617893054) (lf 1108015258624950340) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1279055281468424204) (lf 963865983540641820) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 1630279) (lf 139646433230912) (lf 1630279) (lf 1630279)) (node (lf 7449927719) (lf 1153002877996924942) (lf 7449927719) (lf 7449927719)) (lf 3227973)) (node (node (lf 7046766629) (lf 7527091329569755938856) (lf 7046766629) (lf 7046766629)) (node (lf 59928551661581) (lf 1130512367651176462) (lf 59928551661581) (lf 59928551661581)) (node (lf 8523735087) (lf 7969885235038023893014) (lf 8523735087) (lf 8523735087)) (lf 3391869))) (node (node (node (lf 4764852231) (lf 819750800632234030) (lf 4764852231) (lf 4764852231)) (node (lf 16308953267) (lf 810743594733699118) (lf 16308953267) (lf 16308953267)) (node (lf 47834326425623) (lf 1130533262801600592) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577896665) (lf 127550328700976) (lf 16577896665) (lf 16577896665))) (node (node (lf 114358739894408) (lf 1135019267223158860) (lf 114358739894408) (lf 114358739894408)) (node (lf 2056371) (lf 918833286473154612) (lf 2056371) (lf 2056371)) (node (lf 1827031) (lf 9002902895471056437256) (lf 1827031) (lf 1827031)) (node (lf 3383707) (lf 9003056051943247773766) (lf 3383707) (lf 3383707))) (node (node (lf 88255274414894044026257412) (lf 100062001020956) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 48933166964805) (lf 1135023662652194900) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047274569) (lf 140747018371086) (lf 7047274569) (lf 7047274569)) (lf 3391829)) (node (node (lf 1400875) (lf 9298059825442386935848) (lf 1400875) (lf 1400875)) (node (lf 5436432399) (lf 140747420688404) (lf 5436432399) (lf 5436432399)) (node (lf 7315726385) (lf 1153012775078117412) (lf 7315726385) (lf 7315726385)) (lf 92369915805724))) (node (node (node (lf 9740205152082650513412) (lf 963869287243235380) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1098981675319574676) (lf 918829986595995694) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 8191327264458147414166) (lf 140754334580840) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1040507) (lf 140751447654448) (lf 1040507) (lf 1040507))) (node (node (lf 117110136283283) (lf 138549404860512) (lf 117110136283283) (lf 117110136283283)) (node (lf 16980091053) (lf 1144014369366474806) (lf 16980091053) (lf 16980091053)) (node (lf 1925351) (lf 1153052355618258952) (lf 1925351) (lf 1925351)) (node (lf 3473693) (lf 9003083079038570184784) (lf 3473693) (lf 3473693))) (node (node (lf 56628540203047) (lf 1144026463994478620) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933703852041) (lf 1130494775062216712) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040943819) (lf 936830091722620948) (lf 16040943819) (lf 16040943819)) (lf 3490145)) (node (node (lf 90673421184014633310388236) (lf 6641611587432091074604) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 663625) (lf 891802890870751259) (lf 663625) (lf 663625)) (node (lf 2007157) (lf 7969885242734605287460) (lf 2007157) (lf 2007157)) (lf 116559171977244)))) (node (node (node (node (lf 1204363) (lf 918841537642201128) (lf 1204363) (lf 1204363)) (node (lf 91277957943850287122169870) (lf 7822239236948668891180) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 64327135158341) (lf 138001997414448) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664330421) (lf 1153052357497307172) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 11610988683) (lf 112163272884288) (lf 11610988683) (lf 11610988683)) (node (lf 4362526773) (lf 963865984212058158) (lf 4362526773) (lf 4362526773)) (node (lf 778323) (lf 7305649318299359805448) (lf 778323) (lf 778323)) (node (lf 9335178535360133824700) (lf 1044949469739221060) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 5972877321) (lf 819749693805658140) (lf 5972877321) (lf 5972877321)) (node (lf 680003) (lf 963882476215304256) (lf 680003) (lf 680003)) (node (lf 15906709733) (lf 8560181039900245147660) (lf 15906709733) (lf 15906709733)) (lf 3506479)) (node (node (lf 22542605918217) (lf 783718700582027304) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663051) (lf 1130517865075179532) (lf 1663051) (lf 1663051)) (node (lf 139104127393965) (lf 1153051256911921172) (lf 139104127393965) (lf 139104127393965)) (lf 3277173))) (node (node (node (lf 10000343173) (lf 107213926957100) (lf 10000343173) (lf 10000343173)) (node (lf 4362477615) (lf 9298077842039919706156) (lf 4362477615) (lf 4362477615)) (node (lf 1098999269854716114) (lf 138005219033156) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 17114783975) (lf 1153030367398641702) (lf 17114783975) (lf 17114783975))) (node (node (lf 1433743) (lf 918844288233209928) (lf 1433743) (lf 1433743)) (node (lf 516123) (lf 963869282075672628) (lf 516123) (lf 516123)) (node (lf 14832804045) (lf 891787497708224520) (lf 14832804045) (lf 14832804045)) (node (lf 3187075) (lf 8560226107782356140102) (lf 3187075) (lf 3187075))) (node (node (lf 122058542596238) (lf 819754091852234780) (lf 122058542596238) (lf 122058542596238)) (node (lf 5839052807) (lf 9371900862525073948744) (lf 5839052807) (lf 5839052807)) (node (lf 16040927463) (lf 6125057700878335901710) (lf 16040927463) (lf 16040927463)) (lf 3162439)) (node (node (lf 57727649128457) (lf 9371765736944066543656) (lf 57727649128457) (lf 57727649128457)) (node (lf 130306155323595) (lf 1130538755930636302) (lf 130306155323595) (lf 130306155323595)) (node (lf 1144045712696983726) (lf 1153035863883120662) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3506557))) (node (node (node (lf 9597689991) (lf 95663954616366) (lf 9597689991) (lf 9597689991)) (node (lf 7852171315) (lf 7896017207143898185774) (lf 7852171315) (lf 7852171315)) (node (lf 103367511432038939215151126) (lf 140754334384208) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17248985321) (lf 972886377069330480) (lf 17248985321) (lf 17248985321))) (node (node (lf 12013707411) (lf 963886881576763476) (lf 12013707411) (lf 12013707411)) (node (lf 4362575925) (lf 963869282746941492) (lf 4362575925) (lf 4362575925)) (node (lf 193520556818520) (lf 8560226073697495678984) (lf 193520556818520) (lf 193520556818520)) (node (lf 3326217) (lf 1153051260267364422) (lf 3326217) (lf 3326217))) (node (node (lf 99517145063557) (lf 112155286831132) (lf 99517145063557) (lf 99517145063557)) (node (lf 57729796874311) (lf 1144052852273938528) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257865) (lf 7969930266636251168782) (lf 15638257865) (lf 15638257865)) (lf 3473751)) (node (node (lf 15772000427) (lf 918826689403387944) (lf 15772000427) (lf 15772000427)) (node (lf 7449747471) (lf 137998776008726) (lf 7449747471) (lf 7449747471)) (node (lf 1657385143260479536) (lf 972867685371478052) (lf 1657385143260479536) (lf 1657385143260479536)) (lf 107214061027356))) (node (node (node (lf 13490004101) (lf 1135006073083625524) (lf 13490004101) (lf 13490004101)) (node (lf 1499191) (lf 1135002771931004974) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 140754334613612) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2089211) (lf 140751984590896) (lf 2089211) (lf 2089211))) (node (node (lf 116560313360530) (lf 139651063988320) (lf 116560313360530) (lf 116560313360530)) (node (lf 4362592303) (lf 7896125297933001785398) (lf 4362592303) (lf 4362592303)) (node (lf 1990891) (lf 1153002877862707212) (lf 1990891) (lf 1990891)) (node (lf 3195173) (lf 9003074076237361938520) (lf 3195173) (lf 3195173))) (node (node (lf 88859811120682653817520134) (lf 1135024762163740700) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99135754527527676485861384) (lf 1130517864806744072) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 8389501035) (lf 1098959680723877908) (lf 8389501035) (lf 8389501035)) (lf 3195235)) (node (node (lf 130304812884133) (lf 7822203208151649861676) (lf 130304812884133) (lf 130304812884133)) (node (lf 6510223437) (lf 936838890701586468) (lf 6510223437) (lf 6510223437)) (node (lf 68727329169461) (lf 9076689887159191650340) (lf 68727329169461) (lf 68727329169461)) (lf 117660831105052))))) (node (node (node (node (node (lf 548875) (lf 139648916504604) (lf 548875) (lf 548875)) (node (lf 1062944631225090188) (lf 810742495222071340) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7718232147) (lf 137999849914406) (lf 7718232147) (lf 7718232147)) (node (lf 13724936101521842143284) (lf 8781587017975575740452) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 13624254603) (lf 900819991971561526) (lf 13624254603) (lf 13624254603)) (node (lf 65424633159703) (lf 9298059828740921819182) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287348809) (lf 140754334679156) (lf 53332287348809) (lf 53332287348809)) (node (lf 14020088513050675347516) (lf 1099009158747635760) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 5838921751) (lf 819747494782369820) (lf 5838921751) (lf 5838921751)) (node (lf 12819292335) (lf 9371909859828724056118) (lf 12819292335) (lf 12819292335)) (node (lf 1876069) (lf 1153011673955860492) (lf 1876069) (lf 1876069)) (node (lf 3162407) (lf 1153056759033544792) (lf 3162407) (lf 3162407))) (node (node (lf 100616656707719) (lf 774711499179786280) (lf 100616656707719) (lf 100616656707719)) (node (lf 119310502125705) (lf 1130533257969762312) (lf 119310502125705) (lf 119310502125705)) (node (lf 8389501005) (lf 7674737328758622568468) (lf 8389501005) (lf 8389501005)) (lf 3309929))) (node (node (node (lf 1089541) (lf 92365419733032) (lf 1089541) (lf 1089541)) (node (lf 131403384938639) (lf 900814488306450476) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327403610133) (lf 138004682096688) (lf 64327403610133) (lf 64327403610133)) (node (lf 69826975260727) (lf 972868784883105830) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 13758734477) (lf 117653516083264) (lf 13758734477) (lf 13758734477)) (node (lf 450601) (lf 819754092523339828) (lf 450601) (lf 450601)) (node (lf 1827037) (lf 7969741112153366380552) (lf 1827037) (lf 1827037)) (node (lf 14093884496544365527102) (lf 140751447654468) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 729097) (lf 94564442800156) (lf 729097) (lf 729097)) (node (lf 55531042086981) (lf 116554675683392) (lf 55531042086981) (lf 55531042086981)) (node (lf 16443547813) (lf 8707800028486463782924) (lf 16443547813) (lf 16443547813)) (lf 3408193)) (node (node (lf 2751782921) (lf 7527082322370501181480) (lf 2751782921) (lf 2751782921)) (node (lf 1679437) (lf 1130537656284774412) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 747680004737122326) (lf 1957999) (lf 1957999)) (lf 3252619))) (node (node (node (lf 1105927) (lf 94564442800163) (lf 1105927) (lf 1105927)) (node (lf 1466419) (lf 963864884700430380) (lf 1466419) (lf 1466419)) (node (lf 1098999269854716052) (lf 1130533262130511942) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 16577650871) (lf 9076861025044543668262) (lf 16577650871) (lf 16577650871))) (node (node (lf 1171593) (lf 1135017070347386952) (lf 1171593) (lf 1171593)) (node (lf 1548467) (lf 7822320306140008218676) (lf 1548467) (lf 1548467)) (node (lf 6510338135) (lf 1071931485487398920) (lf 6510338135) (lf 6510338135)) (node (lf 3326211) (lf 8560262136579375169606) (lf 3326211) (lf 3326211))) (node (node (lf 1400995) (lf 98962489376796) (lf 1400995) (lf 1400995)) (node (lf 1035945575462789314) (lf 9298122895628379537484) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040911047) (lf 7969732108252646506510) (lf 16040911047) (lf 16040911047)) (lf 3457357)) (node (node (lf 128104447385737) (lf 92365419708456) (lf 128104447385737) (lf 128104447385737)) (node (lf 1062970472298815690) (lf 1130517865612050452) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 7449976937) (lf 1153051257046138902) (lf 7449976937) (lf 7449976937)) (lf 3441023))) (node (node (node (lf 11208351879) (lf 98960341893155) (lf 11208351879) (lf 11208351879)) (node (lf 99517816152213) (lf 7379517380278345973806) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804250415303) (lf 1130538760896692312) (lf 135804250415303) (lf 135804250415303)) (node (lf 140753999134952) (lf 140750776483888) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 1220629) (lf 1144030862041055299) (lf 1220629) (lf 1220629)) (node (lf 4094074909) (lf 9372080995515052818484) (lf 4094074909) (lf 4094074909)) (node (lf 942183) (lf 8781623031379431981064) (lf 942183) (lf 942183)) (node (lf 3162383) (lf 9002983999846767853648) (lf 3162383) (lf 3162383))) (node (node (lf 125906229436549) (lf 139646432968732) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933703852101) (lf 138005084799003) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638012073) (lf 9076861011850404134926) (lf 15638012073) (lf 15638012073)) (lf 3490139)) (node (node (lf 1417261) (lf 9298113868637915480104) (lf 1417261) (lf 1417261)) (node (lf 12322920488879407054862) (lf 1130531059885998102) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 7852679251) (lf 140748494602276) (lf 7852679251) (lf 7852679251)) (lf 100060054863900)))) (node (node (node (node (lf 1204357) (lf 878296496611885096) (lf 1204357) (lf 1204357)) (node (lf 1433647) (lf 7896017206044386557996) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 1130531060959739942) (lf 14295916691) (lf 14295916691)) (node (lf 16980549861) (lf 8560262117887677497380) (lf 16980549861) (lf 16980549861))) (node (node (lf 24740957888523) (lf 100062001127478) (lf 24740957888523) (lf 24740957888523)) (node (lf 135801968320663) (lf 918829987938271278) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510288981) (lf 7674512142180183867400) (lf 6510288981) (lf 6510288981)) (node (lf 141304224719037) (lf 1044943972181000260) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14429642887) (lf 954855485616750620) (lf 14429642887) (lf 14429642887)) (node (lf 17114325167) (lf 918844280247222336) (lf 17114325167) (lf 17114325167)) (node (lf 7047258149) (lf 936825693676109836) (lf 7047258149) (lf 7047258149)) (node (lf 3309863) (lf 1153052362329145452) (lf 3309863) (lf 3309863))) (node (node (lf 127005875364007) (lf 774711501327269928) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107132035209) (lf 140754333794312) (lf 128107132035209) (lf 128107132035209)) (node (lf 68726792233005) (lf 1153030366190682132) (lf 68726792233005) (lf 68726792233005)) (lf 3375473))) (node (node (node (lf 1409392645) (lf 1144021519011135528) (lf 1409392645) (lf 1409392645)) (node (lf 1071961176664260750) (lf 94564442964012) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134704738771155) (lf 138001997414468) (lf 134704738771155) (lf 134704738771155)) (node (lf 13798732086116386390070) (lf 140748628820006) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 3154239499) (lf 13087014976) (lf 3154239499) (lf 3154239499)) (node (lf 532521) (lf 7896026217641687826484) (lf 532521) (lf 532521)) (node (lf 1827027) (lf 891787497708060680) (lf 1827027) (lf 1827027)) (node (lf 9445881521099734106302) (lf 1108004263508508740) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 221195) (lf 819750793317302300) (lf 221195) (lf 221195)) (node (lf 97926681079912863791333380) (lf 1135024762163740736) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986815079) (lf 9076861010750892507148) (lf 7986815079) (lf 7986815079)) (lf 3547567)) (node (node (lf 26940786647049) (lf 9297969753449839362088) (lf 26940786647049) (lf 26940786647049)) (node (lf 59928820162629) (lf 1130494775464869902) (lf 59928820162629) (lf 59928820162629)) (node (lf 909359) (lf 140747555078166) (lf 909359) (lf 909359)) (lf 3187075))) (node (node (node (lf 4764803079) (lf 1135014320024813612) (lf 4764803079) (lf 4764803079)) (node (lf 12148170899) (lf 1144008871808598060) (lf 12148170899) (lf 12148170899)) (node (lf 48934106488855) (lf 140754334302278) (lf 48934106488855) (lf 48934106488855)) (node (lf 9372058511608756486326) (lf 108856349327408) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 14026907785) (lf 112161125564492) (lf 14026907785) (lf 14026907785)) (node (lf 1564843) (lf 9371846808334429126708) (lf 1564843) (lf 1564843)) (node (lf 8523604055) (lf 7969885227341442498568) (lf 8523604055) (lf 8523604055)) (node (lf 3482023) (lf 9076770970644182138950) (lf 3482023) (lf 3482023))) (node (node (lf 24741763391493) (lf 900819985864507420) (lf 24741763391493) (lf 24741763391493)) (node (lf 1035945575395639430) (lf 9372081008709192351820) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15503777959) (lf 1153011674090078222) (lf 15503777959) (lf 15503777959)) (lf 3162451)) (node (node (lf 1044928033423917192) (lf 7822320299542938452008) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1062970472097464460) (lf 1130534358286712852) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7449944113) (lf 7674593222366639472676) (lf 7449944113) (lf 7449944113)) (lf 116561319460899))) (node (node (node (lf 13356032135) (lf 918841538447507508) (lf 13356032135) (lf 13356032135)) (node (lf 134702322458773) (lf 819750796135940142) (lf 134702322458773) (lf 134702322458773)) (node (lf 122609976533143) (lf 1130534363923857512) (lf 122609976533143) (lf 122609976533143)) (node (lf 140753864818904) (lf 1071971067906097200) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 5704491029) (lf 117660831187030) (lf 5704491029) (lf 5704491029)) (node (lf 8389107741) (lf 963870381587300406) (lf 8389107741) (lf 8389107741)) (node (lf 1990885) (lf 1153049057083326472) (lf 1990885) (lf 1990885)) (node (lf 3375389) (lf 8781713142954398154832) (lf 3375389) (lf 3375389))) (node (node (lf 1368103) (lf 1144024264971190300) (lf 1368103) (lf 1368103)) (node (lf 48933166948361) (lf 1130481580922486792) (lf 48933166948361) (lf 48933166948361)) (node (lf 109412288176133265261412394) (lf 7674584206371291693076) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3408225)) (node (node (lf 59926672416781) (lf 1134999473396383784) (lf 59926672416781) (lf 59926672416781)) (node (lf 6510223437) (lf 1130538756467507222) (lf 6510223437) (lf 6510223437)) (node (lf 16577880275) (lf 1062939679261229092) (lf 16577880275) (lf 16577880275)) (lf 13086752796)))) (node (node (node (node (lf 1204359) (lf 92369916002344) (lf 1204359) (lf 1204359)) (node (lf 61026049777679) (lf 819749694476828716) (lf 61026049777679) (lf 61026049777679)) (node (lf 8929188018558074372242) (lf 1130538757541249062) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443547829) (lf 1153049058962374692) (lf 16443547829) (lf 16443547829))) (node (node (lf 42334217805837) (lf 109955995164736) (lf 42334217805837) (lf 42334217805837)) (node (lf 1107986125593821334) (lf 954858784957300782) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14564384969) (lf 1153003977105915912) (lf 14564384969) (lf 14564384969)) (node (lf 9445872513900345131196) (lf 1107994367903711300) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 188437) (lf 1144006672784883740) (lf 188437) (lf 188437)) (node (lf 565315) (lf 1135017065582231616) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 140746884153356) (lf 7852564549) (lf 7852564549)) (node (lf 3457325) (lf 1153055660998295662) (lf 3457325) (lf 3457325))) (node (node (lf 1384489) (lf 783718698434543656) (lf 1384489) (lf 1384489)) (node (lf 1044949476249747592) (lf 1130494775330652172) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 139104127590605) (lf 1153040261795479572) (lf 139104127590605) (lf 139104127590605)) (lf 3178869))) (node (node (node (lf 4630683653) (lf 819749701120606252) (lf 4630683653) (lf 4630683653)) (node (lf 35737416622125) (lf 900814489917128748) (lf 35737416622125) (lf 35737416622125)) (node (lf 121510599237781) (lf 138004547862596) (lf 121510599237781) (lf 121510599237781)) (node (lf 17114783987) (lf 140748628983846) (lf 17114783987) (lf 17114783987))) (node (node (lf 11745222795) (lf 139648916504640) (lf 11745222795) (lf 11745222795)) (node (lf 1007677) (lf 900818886352961588) (lf 1007677) (lf 1007677)) (node (lf 2056403) (lf 1062924286098276360) (lf 2056403) (lf 2056403)) (node (lf 17249067261) (lf 140753326932036) (lf 17249067261) (lf 17249067261))) (node (node (lf 1237135) (lf 95663954444316) (lf 1237135) (lf 1237135)) (node (lf 5839069255) (lf 1144052852273938496) (lf 5839069255) (lf 5839069255)) (node (lf 7986798663) (lf 6051207674188580175886) (lf 7986798663) (lf 7986798663)) (lf 3260741)) (node (node (lf 57727112224777) (lf 7896026211044618059816) (lf 57727112224777) (lf 57727112224777)) (node (lf 12249124497688531386436) (lf 1130517865209397262) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 140203773485231) (lf 1153030366324899862) (lf 140203773485231) (lf 140203773485231)) (lf 3416479))) (node (node (node (lf 2617434119) (lf 95668450885678) (lf 2617434119) (lf 2617434119)) (node (lf 16308920467) (lf 7379508373079091216430) (lf 16308920467) (lf 16308920467)) (node (lf 65426780905495) (lf 1071971068778758224) (lf 65426780905495) (lf 65426780905495)) (node (lf 17249001705) (lf 129749620391984) (lf 17249001705) (lf 17249001705))) (node (node (lf 1204243) (lf 1135019269370642508) (lf 1204243) (lf 1204243)) (node (lf 2056363) (lf 9298077846437966217268) (lf 2056363) (lf 2056363)) (node (lf 2089183) (lf 9076689871766028861448) (lf 2089183) (lf 2089183)) (node (lf 3178761) (lf 9076843028238220197958) (lf 3178761) (lf 3178761))) (node (node (lf 99517413531813) (lf 1135007169977434140) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729259987013) (lf 1144030862041153620) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258185) (lf 7969885230639977381902) (lf 7047258185) (lf 7047258185)) (lf 3424597)) (node (node (lf 3154485291) (lf 9371846801737359360040) (lf 3154485291) (lf 3154485291)) (node (lf 7449747527) (lf 140747421474836) (lf 7449747527) (lf 7449747527)) (node (lf 7315529777) (lf 90164517273636) (lf 7315529777) (lf 7315529777)) (lf 107213658325020))) (node (node (node (lf 11342520455) (lf 98966986031156) (lf 11342520455) (lf 11342520455)) (node (lf 1098977826827436180) (lf 954858784151830574) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9076798002144061571222) (lf 1130534364192292972) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1007731) (lf 1044953867785797680) (lf 1007731) (lf 1007731))) (node (node (lf 117110136283269) (lf 138546787385411) (lf 117110136283269) (lf 117110136283269)) (node (lf 138551150149804) (lf 900819987475267638) (lf 138551150149804) (lf 138551150149804)) (node (lf 1990887) (lf 1153055654153191432) (lf 1990887) (lf 1990887)) (node (lf 3490077) (lf 9076870055333542608976) (lf 3490077) (lf 3490077))) (node (node (lf 88858040197222780681601030) (lf 1135023662652096540) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729796874249) (lf 137997836484616) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943787) (lf 972858889278455828) (lf 16040943787) (lf 16040943787)) (lf 3514795)) (node (node (lf 90673421238059478307651596) (lf 6715398563727063498796) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 794705) (lf 891802894427799588) (lf 794705) (lf 794705)) (node (lf 68727329415253) (lf 8560181053094384680996) (lf 68727329415253) (lf 68727329415253)) (lf 116561319460892)))) (node (node (node (node (lf 1597579) (lf 954855490918711336) (lf 1597579) (lf 1597579)) (node (lf 91277957943850287122137102) (lf 7896026213243641315372) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 46734814781461) (lf 138002668585008) (lf 46734814781461) (lf 46734814781461)) (node (lf 134705544077493) (lf 1153055656032239652) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 13758472331) (lf 116559171977280) (lf 13758472331) (lf 13758472331)) (node (lf 3691421737) (lf 9298122879135705120814) (lf 3691421737) (lf 3691421737)) (node (lf 778315) (lf 7674584199774221926408) (lf 778315) (lf 778315)) (node (lf 2089087) (lf 1062963868517138500) (lf 2089087) (lf 2089087))) (node (node (lf 729111) (lf 94562295316508) (lf 729111) (lf 729111)) (node (lf 1630403) (lf 112156629106752) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 8707754992490189996044) (lf 16443580645) (lf 16443580645)) (lf 3359035)) (node (node (lf 57727112241189) (lf 9297942731852075089960) (lf 57727112241189) (lf 57727112241189)) (node (lf 630859) (lf 1130522263121756172) (lf 630859) (lf 630859)) (node (lf 1135037413930598604) (lf 1153052356423565332) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3309941))) (node (node (node (lf 11074084997) (lf 900814494413422636) (lf 11074084997) (lf 11074084997)) (node (lf 35737416605737) (lf 9371864818334892130348) (lf 35737416605737) (lf 35737416605737)) (node (lf 990910679573217428) (lf 17181925444) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 17114783959) (lf 7969930279830390702118) (lf 17114783959) (lf 17114783959))) (node (node (lf 11745222795) (lf 954873085252239432) (lf 11745222795) (lf 11745222795)) (node (lf 1007679) (lf 98962489475124) (lf 1007679) (lf 1007679)) (node (lf 16980353237) (lf 936823494653018120) (lf 16980353237) (lf 16980353237)) (node (lf 3195139) (lf 8707800060372300988486) (lf 3195139) (lf 3195139))) (node (node (lf 303139) (lf 98960341893148) (lf 303139) (lf 303139)) (node (lf 6912794631) (lf 1135017065582428232) (lf 6912794631) (lf 6912794631)) (node (lf 16577798375) (lf 738668407435853838) (lf 16577798375) (lf 16577798375)) (lf 3211591)) (node (node (lf 7046766601) (lf 900812289283194920) (lf 7046766601) (lf 7046766601)) (node (lf 114912724082829) (lf 140754333843470) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407344877742) (lf 8560262110191096102934) (lf 131407344877742) (lf 131407344877742)) (lf 3539325))) (node (node (node (lf 10134560903) (lf 107214061436974) (lf 10134560903) (lf 10134560903)) (node (lf 3557072917) (lf 810743596881182766) (lf 3557072917) (lf 3557072917)) (node (lf 103367511432038939215052822) (lf 1130531064315183192) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 17248985305) (lf 1044943972181000240) (lf 17248985305) (lf 17248985305))) (node (node (lf 14161191059) (lf 116559172075604) (lf 14161191059) (lf 14161191059)) (node (lf 4362575917) (lf 9298122882434240004148) (lf 4362575917) (lf 4362575917)) (node (lf 193520556818512) (lf 8781587002582412951560) (lf 193520556818512) (lf 193520556818512)) (node (lf 3178765) (lf 1153052359779008582) (lf 3178765) (lf 3178765))) (node (node (lf 125906229469349) (lf 116553870213148) (lf 125906229469349) (lf 125906229469349)) (node (lf 44535120453641) (lf 137998641618964) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257833) (lf 8707836058382994440206) (lf 15638257833) (lf 15638257833)) (lf 3359067)) (node (node (lf 11745452171) (lf 9298077839840896450600) (lf 11745452171) (lf 11745452171)) (node (lf 7449698375) (lf 137998776172566) (lf 7449698375) (lf 7449698375)) (node (lf 1657385143260282928) (lf 1044925280483147812) (lf 1657385143260282928) (lf 1657385143260282928)) (lf 98966985670684))) (node (node (node (lf 13490266249) (lf 1135014320561684532) (lf 13490266249) (lf 13490266249)) (node (lf 3691307031) (lf 1144009971319963694) (lf 3691307031) (lf 3691307031)) (node (lf 1777753) (lf 1130537662861443182) (lf 1777753) (lf 1777753)) (node (lf 2056435) (lf 140753058463792) (lf 2056435) (lf 2056435))) (node (node (lf 954862087049461892) (lf 1144052852273938499) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8523358271) (lf 918834385984782390) (lf 8523358271) (lf 8523358271)) (node (lf 1925315) (lf 7305649320498383061004) (lf 1925315) (lf 1925315)) (node (lf 3227941) (lf 9076861052532334362712) (lf 3227941) (lf 3227941))) (node (node (lf 88859811120685952352403462) (lf 1144031961552699420) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119311039013063) (lf 972852292208517128) (lf 119311039013063) (lf 119311039013063)) (node (lf 7315742765) (lf 140747420860436) (lf 7315742765) (lf 7315742765)) (lf 3309923)) (node (node (lf 130303739076749) (lf 783720899605282860) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510223433) (lf 1130517866685792292) (lf 6510223433) (lf 6510223433)) (node (lf 13724936101522781798452) (lf 1153030367264423972) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 6442999836))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 139646432993308) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1062952877763674252) (lf 7379508371979579588652) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 102158438002440724053245970) (lf 1130512369261789222) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16980549875) (lf 9002947946860493013028) (lf 16980549875) (lf 16980549875))) (node (node (lf 11476787339) (lf 900827140072210486) (lf 11476787339) (lf 11476787339)) (node (lf 100617327796375) (lf 9371846805035894243374) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288983) (lf 140754334695542) (lf 6510288983) (lf 6510288983)) (node (lf 1711436586065756220) (lf 140753461166128) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 12282159251) (lf 92363272028188) (lf 12282159251) (lf 12282159251)) (node (lf 1564855) (lf 1135007169977778230) (lf 1564855) (lf 1564855)) (node (lf 7315726437) (lf 747674507178983436) (lf 7315726437) (lf 7315726437)) (node (lf 3211559) (lf 9076861061328427384936) (lf 3211559) (lf 3211559))) (node (node (lf 127005875314855) (lf 7379472340983537303592) (lf 127005875314855) (lf 127005875314855)) (node (lf 128106595147913) (lf 1130534357481406472) (lf 128106595147913) (lf 128106595147913)) (node (lf 8389500973) (lf 7969885233938512265236) (lf 8389500973) (lf 8389500973)) (lf 3342697))) (node (node (node (lf 872488965) (lf 107213658783784) (lf 872488965) (lf 872488965)) (node (lf 855780147877691534) (lf 918828887084367916) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327135043605) (lf 138005084799024) (lf 64327135043605) (lf 64327135043605)) (node (lf 69826975162455) (lf 1044926379994775590) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 112711552835717) (lf 117660831105088) (lf 112711552835717) (lf 112711552835717)) (node (lf 4362510377) (lf 7379517383576880857140) (lf 4362510377) (lf 4362510377)) (node (lf 1810643) (lf 8560036922513145774088) (lf 1810643) (lf 1810643)) (node (lf 115457101795695841518534718) (lf 1044953867785797700) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1261056275651919880) (lf 1135001672419213340) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 46734412128261) (lf 1135023662652096576) (lf 46734412128261) (lf 46734412128261)) (node (lf 1099008067021611172) (lf 8707836057283482812428) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3473729)) (node (node (lf 7046766631) (lf 7822230227550390878248) (lf 7046766631) (lf 7046766631)) (node (lf 59928551710789) (lf 140754333827084) (lf 59928551710789) (lf 59928551710789)) (node (lf 909419) (lf 1153012774138593302) (lf 909419) (lf 909419)) (lf 3277175))) (node (node (node (lf 1006706695) (lf 94568939520044) (lf 1006706695) (lf 1006706695)) (node (lf 3691405331) (lf 9298122878036193493036) (lf 3691405331) (lf 3691405331)) (node (lf 1761367) (lf 1130534361642156102) (lf 1761367) (lf 1761367)) (node (lf 140204310421687) (lf 1153051258119880742) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 14026924169) (lf 1144024269602144328) (lf 14026924169) (lf 14026924169)) (node (lf 1548459) (lf 7896107282434980642868) (lf 1548459) (lf 1548459)) (node (lf 794719) (lf 1107960283043233800) (lf 794719) (lf 794719)) (node (lf 3350935) (lf 8707836089169320017990) (lf 3350935) (lf 3350935))) (node (node (lf 1466531) (lf 1135006070465789980) (lf 1466531) (lf 1466531)) (node (lf 963880284776317062) (lf 9371909871923351961676) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040911015) (lf 8560027918612425900046) (lf 16040911015) (lf 16040911015)) (lf 3490125)) (node (node (lf 92919873962120) (lf 1134999473396121640) (lf 92919873962120) (lf 92919873962120)) (node (lf 990906280989769868) (lf 1130522263658627092) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 7449976913) (lf 9076870023447705403414) (lf 7449976913) (lf 7449976913)) (lf 3473791))) (node (node (node (lf 13355835527) (lf 98966985769012) (lf 13355835527) (lf 13355835527)) (node (lf 103915996881045) (lf 7527091332868290822190) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441649815) (lf 140751984877656) (lf 119311441649815) (lf 119311441649815)) (node (lf 140753999134936) (lf 972891874627551280) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 1946329107) (lf 1144030866671910996) (lf 1946329107) (lf 1946329107)) (node (lf 8389107765) (lf 900819985864589366) (lf 8389107765) (lf 8389107765)) (node (lf 106994141370981130044981282) (lf 9002983960264349253640) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211535) (lf 9076770976141740277840) (lf 3211535) (lf 3211535))) (node (node (lf 8412490009117514285188) (lf 963880277192015900) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729796874309) (lf 138005219033115) (lf 57729796874309) (lf 57729796874309)) (node (lf 1049465172316979368) (lf 1153051256509267982) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3539291)) (node (node (lf 26941055082509) (lf 963862685677174824) (lf 26941055082509) (lf 26941055082509)) (node (lf 12322920488879407022094) (lf 1130533258909286422) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 7986896979) (lf 891802890871013412) (lf 7986896979) (lf 7986896979)) (lf 107214597963804)))) (node (node (node (node (lf 1335429) (lf 783718705078321192) (lf 1335429) (lf 1335429)) (node (lf 26941189316623) (lf 810742497369554988) (lf 26941189316623) (lf 26941189316623)) (node (lf 16309215443) (lf 1130533259983028262) (lf 16309215443) (lf 16309215443)) (node (lf 16980549845) (lf 8707836070477622345764) (lf 16980549845) (lf 16980549845))) (node (node (lf 42333143932939) (lf 107214598307894) (lf 42333143932939) (lf 42333143932939)) (node (lf 855784546461073558) (lf 9298077843139431333934) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510288969) (lf 8781316786604770230280) (lf 6510288969) (lf 6510288969)) (node (lf 141304224653501) (lf 1062958370958917700) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14429905047) (lf 963862685005709340) (lf 14429905047) (lf 14429905047)) (node (lf 2089151) (lf 954873077803057216) (lf 2089151) (lf 2089151)) (node (lf 7852630117) (lf 1098955282677366796) (lf 7852630117) (lf 7852630117)) (node (lf 3326247) (lf 9076897092324469669996) (lf 3326247) (lf 3326247))) (node (node (lf 8486285992611741450374) (lf 9297933724652820332584) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 128107668906121) (lf 1130481581190922252) (lf 128107668906121) (lf 128107668906121)) (node (lf 139104127639757) (lf 7969930269934786052116) (lf 139104127639757) (lf 139104127639757)) (lf 3408241))) (node (node (node (lf 2483134469) (lf 783720896249823267) (lf 2483134469) (lf 2483134469)) (node (lf 1071961176664227982) (lf 1135001672419377196) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 119311307530389) (lf 138002668585028) (lf 119311307530389) (lf 119311307530389)) (node (lf 13798732086116386258998) (lf 891803990382641190) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 3154239495) (lf 138549404860480) (lf 3154239495) (lf 3154239495)) (node (lf 516157) (lf 819754094670823476) (lf 516157) (lf 516157)) (node (lf 1827019) (lf 936823494652854280) (lf 1827019) (lf 1827019)) (node (lf 9445881521099733975230) (lf 140751984590916) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1279038238836817932) (lf 95661806960668) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 97926681115941660810297348) (lf 1144031961552699456) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274567) (lf 1153051256375050252) (lf 7047274567) (lf 7047274567)) (lf 3178821)) (node (node (lf 57727649128485) (lf 9371756729744811786280) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535388872717) (lf 137998239137806) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523735147) (lf 972859988790247446) (lf 8523735147) (lf 8523735147)) (lf 3219847))) (node (node (node (lf 1543626759) (lf 1144008874291871788) (lf 1543626759) (lf 1543626759)) (node (lf 16308936883) (lf 9372080991117006307372) (lf 16308936883) (lf 16308936883)) (node (lf 65426915254295) (lf 1130522267685158992) (lf 65426915254295) (lf 65426915254295)) (node (lf 17249001717) (lf 114354578554928) (lf 17249001717) (lf 17249001717))) (node (node (lf 1712269) (lf 112156629106755) (lf 1712269) (lf 1712269)) (node (lf 2056383) (lf 7822338320538517733428) (lf 2056383) (lf 2056383)) (node (lf 1040479) (lf 8560181037701221892104) (lf 1040479) (lf 1040479)) (node (lf 3514795) (lf 1153040265150922822) (lf 3514795) (lf 3514795))) (node (node (lf 88255274378863047984037892) (lf 918834384642424860) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1646665) (lf 9298122900026426048596) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266164902) (lf 1044913185855406094) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3293523)) (node (node (lf 127554691580040) (lf 7896107275837910876200) (lf 127554691580040) (lf 127554691580040)) (node (lf 1062970472298815628) (lf 1130537656821645332) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 7449747505) (lf 7969741127546529169444) (lf 7449747505) (lf 7449747505)) (lf 117660831105059))) (node (node (node (lf 1122313) (lf 954862087988478004) (lf 1122313) (lf 1122313)) (node (lf 846776247694688404) (lf 9297978763947629002798) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 135804116066455) (lf 1130537662458789992) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056315) (lf 1098992666072973360) (lf 2056315) (lf 2056315))) (node (node (lf 5704687637) (lf 1135024766928781398) (lf 5704687637) (lf 5704687637)) (node (lf 12685058221) (lf 100062001102902) (lf 12685058221) (lf 12685058221)) (node (lf 1876163) (lf 9076861008551869251592) (lf 1876163) (lf 1876163)) (node (lf 3391773) (lf 9076861048134287851600) (lf 3391773) (lf 3391773))) (node (node (lf 30239724216359) (lf 112156629106716) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259970569) (lf 1130484879457419272) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040960235) (lf 8707601874500905631764) (lf 16040960235) (lf 16040960235)) (lf 3440993)) (node (node (lf 59926403915789) (lf 1144006672785342504) (lf 59926403915789) (lf 59926403915789)) (node (lf 663629) (lf 140754333909014) (lf 663629) (lf 663629)) (node (lf 16577880243) (lf 140748494766116) (lf 16577880243) (lf 16577880243)) (lf 109964249595932)))) (node (node (node (node (lf 1335431) (lf 900827139132686376) (lf 1335431) (lf 1335431)) (node (lf 91277957943850287122169894) (lf 7379517379178834346028) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1744981) (lf 140754334040102) (lf 1744981) (lf 1744981)) (node (lf 16443416757) (lf 9076861023945032040484) (lf 16443416757) (lf 16443416757))) (node (node (lf 9887797112474035109892) (lf 112161125400640) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1107989974220062870) (lf 9298113871936450363438) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14564368585) (lf 738665108900970504) (lf 14564368585) (lf 14564368585)) (node (lf 9445872513900345000124) (lf 140750776483908) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 5972877333) (lf 783720896249823260) (lf 5972877333) (lf 5972877333)) (node (lf 581699) (lf 1144024264971190336) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 7674737324360576057356) (lf 7852564517) (lf 7852564517)) (node (lf 3359023) (lf 1153056760509939822) (lf 3359023) (lf 3359023))) (node (node (lf 26940786663461) (lf 7379481348182792060968) (lf 26940786663461) (lf 26940786663461)) (node (lf 1044953874296258696) (lf 137998104920076) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 139104127590573) (lf 1153049057888632852) (lf 139104127590573) (lf 139104127590573)) (lf 3195253))) (node (node (node (lf 4630814725) (lf 94562295316515) (lf 4630814725) (lf 4630814725)) (node (lf 3288719405) (lf 7896125292435443646508) (lf 3288719405) (lf 3288719405)) (node (lf 134704738771093) (lf 138004682096708) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577880279) (lf 7969885243834116915238) (lf 16577880279) (lf 16577880279))) (node (node (lf 1171591) (lf 139646432993344) (lf 1171591) (lf 1171591)) (node (lf 516147) (lf 918833285130879028) (lf 516147) (lf 516147)) (node (lf 2056395) (lf 1098953083654111240) (lf 2056395) (lf 2056395)) (node (lf 17249059068) (lf 140753461166148) (lf 17249059068) (lf 17249059068))) (node (node (lf 1564823) (lf 1135002771930857500) (lf 1564823) (lf 1564823)) (node (lf 6912811079) (lf 7896161336625625464904) (lf 6912811079) (lf 6912811079)) (node (lf 7986798631) (lf 7969669057857863204878) (lf 7986798631) (lf 7986798631)) (lf 3293509)) (node (node (lf 3288670217) (lf 819747497601056808) (lf 3288670217) (lf 3288670217)) (node (lf 12249124497688531386380) (lf 1130531059349127182) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 140203773452463) (lf 7969930271034297679894) (lf 140203773452463) (lf 140203773452463)) (lf 3441021))) (node (node (node (lf 4764917767) (lf 107214061174830) (lf 4764917767) (lf 4764917767)) (node (lf 8929043885775664726162) (lf 7527082325669036064814) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 103367511432038939215151174) (lf 1130534362313244752) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17249001689) (lf 17180426288) (lf 17249001689) (lf 17249001689))) (node (node (lf 5570207763) (lf 1144026463994478659) (lf 5570207763) (lf 5570207763)) (node (lf 1126004373065187498) (lf 9371864822732938641460) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1585320401457315920) (lf 1153030365385375752) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3211529) (lf 1153049061244076102) (lf 3211529) (lf 3211529))) (node (node (lf 95119098552453) (lf 1144014369366392860) (lf 95119098552453) (lf 95119098552453)) (node (lf 40136939708425) (lf 1135024762163822678) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047028777) (lf 8560181040999756775438) (lf 7047028777) (lf 7047028777)) (lf 3359063)) (node (node (lf 11745468587) (lf 7822338313941447966760) (lf 11745468587) (lf 11745468587)) (node (lf 5436399631) (lf 140754333892628) (lf 5436399631) (lf 5436399631)) (node (lf 7047094321) (lf 891802890870849572) (lf 7047094321) (lf 7047094321)) (lf 107213926793244))) (node (node (node (lf 13490004103) (lf 98962489499700) (lf 13490004103) (lf 13490004103)) (node (lf 9002857884217955877012) (lf 963865983540789294) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076770979996205891734) (lf 1130537662727225452) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1007723) (lf 1062968266563715120) (lf 1007723) (lf 1007723))) (node (node (lf 98966046916740) (lf 138551552344160) (lf 98966046916740) (lf 98966046916740)) (node (lf 1564735) (lf 9371846809433940754486) (lf 1564735) (lf 1564735)) (node (lf 1892547) (lf 6051171644292049518604) (lf 1892547) (lf 1892547)) (node (lf 3522845) (lf 1153052360450097232) (lf 3522845) (lf 3522845))) (node (node (lf 88859811120685952419553314) (lf 1144030862041055260) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 57730333745161) (lf 137997836648456) (lf 57730333745161) (lf 57730333745161)) (node (lf 9224444023324234301610) (lf 1062930883168043028) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3539297)) (node (node (lf 90673421238059478307602444) (lf 783720897457799212) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 53331750395977) (lf 1130512369127571492) (lf 53331750395977) (lf 53331750395977)) (node (lf 68727329415221) (lf 8707755005684329529380) (lf 68727329415221) (lf 68727329415221)) (lf 117658683621404)))) (node (node (node (node (lf 1335443) (lf 954870334661230632) (lf 1335443) (lf 1335443)) (node (lf 131403384971431) (lf 819749696624312364) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327135158293) (lf 138003205521456) (lf 64327135158293) (lf 64327135158293)) (node (lf 9298262528114529304756) (lf 91264028901414) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 112711552835723) (lf 116553870237760) (lf 112711552835723) (lf 112711552835723)) (node (lf 450613) (lf 1135002771931267118) (lf 450613) (lf 450613)) (node (lf 778267) (lf 7969732104954111623176) (lf 778267) (lf 778267)) (node (lf 14093884496544902529118) (lf 1071971067906097220) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 172041) (lf 918828887084204060) (lf 172041) (lf 172041)) (node (lf 1663171) (lf 1135019264605519936) (lf 1663171) (lf 1663171)) (node (lf 15638241445) (lf 1153030365653811212) (lf 15638241445) (lf 15638241445)) (lf 3522875)) (node (node (lf 3288670247) (lf 6715425583125804515368) (lf 3288670247) (lf 3288670247)) (node (lf 15772262603) (lf 1130531059214909452) (lf 15772262603) (lf 15772262603)) (node (lf 1135037413930598572) (lf 7305649325995941199894) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3342709))) (node (node (node (lf 10000375941) (lf 900827139401121836) (lf 10000375941) (lf 10000375941)) (node (lf 3288703017) (lf 7896161321232462676012) (lf 3288703017) (lf 3288703017)) (node (lf 9003002018649834406036) (lf 1130517868967493702) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114783927) (lf 8560226090190170095654) (lf 17114783927) (lf 17114783927))) (node (node (lf 11745222791) (lf 963880284506996808) (lf 11745222791) (lf 11745222791)) (node (lf 417835) (lf 1135006070465888308) (lf 417835) (lf 417835)) (node (lf 16980353229) (lf 972852292208853000) (lf 16980353229) (lf 16980353229)) (node (lf 3219847) (lf 9002947965552190685254) (lf 3219847) (lf 3219847))) (node (node (lf 319523) (lf 918833285130780700) (lf 319523) (lf 319523)) (node (lf 98531217821732469624815622) (lf 1144024264971386952) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257863) (lf 738668408778031118) (lf 15638257863) (lf 15638257863)) (lf 3293511)) (node (node (lf 92919941079177) (lf 918826688061112360) (lf 92919941079177) (lf 92919941079177)) (node (lf 130306960662733) (lf 1130494775867523092) (lf 130306960662733) (lf 130306960662733)) (node (lf 139654017663150) (lf 8781623039076013375510) (lf 139654017663150) (lf 139654017663150)) (lf 3359103))) (node (node (node (lf 11208302727) (lf 1135002771930857507) (lf 11208302727) (lf 11208302727)) (node (lf 7852171301) (lf 9297969756748374245422) (lf 7852171301) (lf 7852171301)) (node (lf 103367511432038389123694614) (lf 1130533263338471512) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16443580633) (lf 1062958370958917680) (lf 16443580633) (lf 16443580633))) (node (node (lf 12013723795) (lf 116554675683395) (lf 12013723795) (lf 12013723795)) (node (lf 4362575901) (lf 9371909858729212428340) (lf 4362575901) (lf 4362575901)) (node (lf 193520556769360) (lf 1153035862943596552) (lf 193520556769360) (lf 193520556769360)) (node (lf 3195149) (lf 1153055658313941062) (lf 3195149) (lf 3195149))) (node (node (lf 125905424130181) (lf 117653516058652) (lf 125905424130181) (lf 125905424130181)) (node (lf 57730333745223) (lf 137998775836694) (lf 57730333745223) (lf 57730333745223)) (node (lf 128108608430249) (lf 8781623034677966864398) (lf 128108608430249) (lf 128108608430249)) (lf 3391835)) (node (node (lf 15772016811) (lf 9371864816135868874792) (lf 15772016811) (lf 15772016811)) (node (lf 7449665551) (lf 1130512368188047382) (lf 7449665551) (lf 7449665551)) (node (lf 1657385142991847472) (lf 1062939679261065252) (lf 1657385142991847472) (lf 1657385142991847472)) (lf 98960543219740))) (node (node (node (lf 900812293645844612) (lf 1144013272338382900) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7986405415) (lf 7822320302841473335342) (lf 7986405415) (lf 7986405415)) (node (lf 53332287348821) (lf 1130538762373087342) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056427) (lf 1099008059235991600) (lf 2056427) (lf 2056427))) (node (node (lf 954862087049461892) (lf 1144052856904466556) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4228309039) (lf 9298077847537477845046) (lf 4228309039) (lf 4228309039)) (node (lf 1925283) (lf 7674584201973245181964) (lf 1925283) (lf 1925283)) (node (lf 3260709) (lf 1153051261475323992) (lf 3260709) (lf 3260709))) (node (node (lf 100617059377319) (lf 138546787385372) (lf 100617059377319) (lf 100617059377319)) (node (lf 128107132035271) (lf 972852294557827080) (lf 128107132035271) (lf 128107132035271)) (node (lf 68726792478797) (lf 891794094777991188) (lf 68726792478797) (lf 68726792478797)) (lf 3342691)) (node (node (lf 130304812884109) (lf 9297942734051098345516) (lf 130304812884109) (lf 130304812884109)) (node (lf 14027432137) (lf 1130533259848810532) (lf 14027432137) (lf 14027432137)) (node (lf 13724936101522781667380) (lf 7969930278730879074340) (lf 13724936101522781667380) (lf 13724936101522781667380)) (lf 13087014940))))))
set_option maxRecDepth 524288 in
private def p27187 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11e480a80691b9a069480f5039884e269a80bc27d204906468138c9d1c0206447c6c31d0a7e0e1c1a44f6d82863db23d4cfdf0bc618c43d4870e8323409c64e81911c0111160a18f8c832337c482b90170aca156c1c78dff1bd206446e680cb207233fa220c441094e111281cc0c51bb2414c6a14191828606441468e09019633fc01880c51a86014c80c90390e79405e6f890231bfe417c6e6905d204637fc0ca901720930164824505f9bfe070c82ec07f0076416e0918d6ca0af368482b838f20b304746ff50579be2368402b811d022a37fc6b686590076382403f81950386411c6e65053833e414a822d0251fbe09ec8228e0889d713ac2de5055896612bc23850538a7201640418ffaa0a337340628dd91a86067c10789b1132e3fac18282d1044d413e0628d42a09b0b1c113504b84fa05ea821c437208637a2824d01920263f7e09f8fde9c070cb41d98e029ff314fc18e83831ff1411e18b828520024094809d0130e7d41162348110a087145470350418c6a140a81fc04d20311ea639087a88e6f050c0c846c38d861cda81ec79520771eb43d050398f5e1cc48058e070cb6382a81bc11b1bfd40d600d80a8a06704fc0258fdf8a6e3f7a818c31500560cba817c56f0b79407e026901f0cb201cc70486d904fe1da43869024a05b14ec2de502b888e09ec0885017a02e38227e9c1df05ad18ce7e987308c5f18cc272862ea05300ac80550279c02408c23c5025827e14e40bd50238cc2382a810c073203f00ac6f4501d841e05e280dc03f1f7d406618b853508960cfa80bc6551c15405608c8da0a0271da43865011895e0f12807c02b065913ee2a1864d09f6170a806c21102f1402e18a851508420cba23cc1251bfd11de23b84ad08f140260368f82a00f102423a500588460cba7fbc2851fed400e014802719fd400629a8455067d3ffe3b486d89ffb017403f42978a9201841a54295852a0b2c14b4ff7827e3fda7fdc13f041e05e43d2c0b10dd31c243d286e89ff3119c1a54ff78a6201540bd4ff580ce0d2213cc15b01ea09d613c82c504e93db60368f6c868b11941a2477b89ce18ac3bd87af0f453fce25584a506121aba7f8c7ad0f4218b27f7c0d901ed1c563c987149fdb14bc2ac421b83aa086a7f5c305051d3cbe10d86731e5d053e09e802f03de053a7f4c0d901f93f9e0a181938a96064a38fc7cb05821cb438f4fe5881617c27f1c7af0f2d3f860a281d900453f7e13f817a9fbb005c2814fdb862e016419f46038a2e054c3018fd98dfe1e6e3c5879a9faf050c2a385029fab170436a4fd38f5e1b5a7e8c5c10f011d563d587549e5719c479545ed8a0619f42f684b88f6704f47b281528d931ecc364876d09b53f3e18a832c9f9b1eb439d4fcb84fe26c27e4c13d029d1a1633886848bd719f42f54fc7862a142c1b3832c9f8b1b8437e45eb8bd612e27e1c50b06d615627e0c61b0d2d3efe06c80f88d63135418786b09f6f3edc26d4fbd89760f1a7d0c2fb1f413eee175858d0d113ee626e8fb786223ed63b987750e513ece24584d68d7f19e425e860f0d3510962c28f2a826304a426d842502611a6625f8698820319e434b86990bd2148428140fb81f6003408046bd800e1afc35e4fab80d63eaa7d8c67b0c6a1abc25685f09f5f13743528fad9e4e1daa375c7ab0dd53eae18e846f0a920d327d4c30d0d653e9e28f81c10acd3e4618e8f909f1b15040c84003800600047c64fa584a60b5a7d1c24b05213e8617083109f3f0bc4179816a9f3b036408846b38cf61aca1a3c31d068d1e7620484b88d871b0c3ce4f9b977212e27ccc6fb0f053e5e3b487368df71ebc37d434788ce0df41a34f9586fe3e4e29f8f889f23119c1be834a9f1f0364381c04304da03f2363c6c70e053e3628585591ec20cba7c5c31d068d3e2618e83489f070c747c14f318a461682341c6710d051d2e798874a9f0f15bc2dc4f858cf6064c2a3854b0d653e0e2a683489f03152c0c84f7f8286064a3a4c7490f821daa7bec1d704593dee25d843c8da7131c1f186d30e913de618e834c9eef3d9c26e4f75863a15341a64f738e661b863d286e09ee31f043a44f6f8f5e1cc27b6c54d03213dae3b587578f821d5a7b4c6ef0ed91b36366874a8e271ed438946d38da61dac26e4f679e521db2365c6cb0eb13d9639b87690e013d8e0eb8f3e8d5b19ec3564f618e621ebc3c14f5f8ade167a3dfc7bf0bb93d762a185b89eb7075c1144431886212e27acc4f509f616e27abc4e909d616e27aac6cf0f751efe3df87c10f193d4e79c85870f723d462ee87918d9a1e4279cc2e91e713d3e79387b09e9b19cc26785a90d3d3d2e0a2814705ad3d260eb82069e4719cc2d48f229e8f1c143d6872e9e8b19e4179859b0d351a1e33886869e871c94377c7b50ddd3d0617781d702aa3cfc1e182029e7f055417782009e7b0c7c19084b89e77100c22d4f398b0e1a2279bc24b1e6b075c17782d69e6704a409847799e521c92395c6f90b831eb438245bf8b7e13cc2e046d18da21caa35dc6bb0ef2139a797cf2f0d493cc63c987c69e5f1f1c38cc7930e311c5e3e087169e5b102421f4f2b8bba1a243c78f298f6a1eca793c7c10f7d3c9617782029e470bf426786a51e430c4437ac7bf0f821c8a367c6cf0de93c7e1fa8f1d898e137278dc12905be04c278cc39f0789) (q (ReplayFast.packedGroup 6 0x19c47a947a78a6240123d0c1431f091e4e0348e0a8f1709fc3d44789809640723bfc059208d1df618b90008eeb016480b47738ce23eea3b4c6791f81054e09e815282a304f40a84133825204ca097c129025d0ca618a832886570c541954331862a0cc20bec13f02f905d609f8174867f0c5c19f4179827e05e20bbc13f02ed1a8633986a08d4f19cc35346a38ce61a8a34fc6730d3d1d9e3388f388d1319c434446a58ce61a92396c36b17f51bde39686f68ea31dd43a847478eea1dca390c7750e8d1b1639086c48db71c8436d46b98ed21ae2360c7690d811cfe3b4873e8dc71da4371456d8f2615b23a2c7930e891d063c987408e9f1ed43a747438f6a1d0a3aec7c10eb91d963c587a68dbf1ebc36f474d8f5a1d32003c7ad000d15b63c4856c89cf1dfc27347638efa139a251c76709451d863b084a28ebf1d8c251475d8eba128a3a8c76509451d3e3af84a2880f1d44203474d8e9a101a35cc74f080d001e35c80068d831b0400346c58d8a001a3c3c05920491cee1b0903e8e630c747fa46b18cfa3f920a7c513029d1a6633c8698868f01ac1a346af82823e7a34dc06b1f211a5e2a08fa68be319f42f841e3828a078a34ac67b0d5d063e0a1818e82d705040b54169828205a20b3c14102cd15de33f85768d2719e434b45e18cf21a52236c6790d250d2e18e834a84af051c12b446b8cf21a6a1d1c2ed0d0d0d360348f80865f1524811432d8cf61ac20c8c4bf1e89021616882cd0521013e0278df1065a014c39d404f832237640dc8787009e0174197902b03223eac704852d0a9a0c741a684471bd2142c1a785590f061e043d787ad0e621e84042863104f601f47b64085809e0cbc2a6831d0f0e01741a6846d08d63eac704902b070a37fc0918d6d01b2050c01d8023032237a42858315069e2ff42f085e31c0e0d2425c83a3010a140c67f85210062380a21cc26b1fdd0d2621c8fbe865f0cbc6e681910f0e37a4285834f0a62013c7d58e09200a0144827432f863a1e1c027805d069215141978e048e773ea46a1432f97f20642105c36b065d05ee298813f1fa205ea027c7871b4240dc02f820b018a350c0278f830659082e6d0811d1bfe1e1c1c2873b00ae37c2102c205058e082a2f5c36b0bd540de6d08dcd00aa1cec81b8dfea05715343c38f3780c23e225fdc0350bd51cee3c3832d03221cec7028bf98b9a376239dc38500c21c162a28f88852f0e1418e8465052d1b962b7859c865b0cb46ff905b0f0e1b940c88dd903461cec6d0805d1be214bc1968dff06be036438287ad0f02419a39dc32d20b10d161828f36865b06446f8873b03221b940d3904b08fa37c42978bfb17f20d148028fed1ada04541968de88dcb06446f886e50e770d546f446e59b9a1b946b6873b1bfe04748328da08e773764831873a9c17036482e473b9c121cec705479784b203f239dcdf1062e35b4825819103723fb43c087ad0e7640046d0852f067e111c3c3805f01b2044413d87a10076197470385e30c5a1e5c23c84971f7d1e5e0c88df10a5e0c5c6b6904b03723fb43c087ad0e760cfc223878700be368406c811102fe1a746f88787018a350c1ef85bf1c091b966e6878700be37c40c881151b42412c3cb81931f0208340ca8fed026a1e046a187ad01961b9438e8cfe8f2f376470481910372382c0918dff032237c432e8e0704c241842f187830f5e1e5c8108de88e1f1c84387500d834e4032382c13f062e1c1439d817b20560cfa834c447022141966ff8df101b2419439f87690f0a37640c8852f0372419e7e18de8a0cb1e1c02f819106be14bc18b833f2032111c704905d851a04421a2d04b0f0e064429781a70ab21e043d68705201a368402e80d90689412e0c8850b1bd13ea60628786883b13447d4432f806a3f0c7b085ea865b00d418b87830f021ebc3d687310e760cb4197833f083a1d66265839d09461d6422d5005834e3f7c7e8cfd10ab13e060a1828d1f0132761cc8f888ea71ed43a945eb862a142c8024415862e3272070c5eb0972038420a47878f0e3762821c315065d405609f817aa01b04fc298904a832701a40a1828d03253276226833e8f0f32740928786a00704fc80647878f0e37fc64e90030f0e0c7464e81191b4201ac1a681910a8a173470247ab89461d663ac87ab0ec1403e18a850b201d400e23390148f0f327408f8dff193a37c408c8da1009a06441b181bb1ada410c80d900300e61b6c390878720c2381c32e8e0aa08701340c883630376410c6f4905d1fd9418e32b8e0aa0c314247f6505f8ade1aa42dc505d805606440dd90578f0a1b663b486d900e5414e0368f74a0a33d847f650458e1e139c390877e9ff301ac7fc442f885e12e2813c31d2089408e18e806b08de0d2a700c4bb087d06468118e010a7e06441a7831d204e01841a45045869e0d22813d02719391ea60d2804b0a6e1ea27d7c4c91f5d40de08e8da0a04737c481181911bfe0d4c6f45023a0463802810c515084e180280fc7ad0dc91c7604180b088f300ec03f434580b24112160c7c10e3a0b020c8ce01032211e40338d4300c232740358da100da37340228019206e37641c1853f0342408436c87690e1a407429b83451c1111e60c884791c01407609f81a1203911e623c805d1b42416402f805d071e01d46e68da104fa414223ccc9d1be2) (ReplayFast.packedGroup 6 0x10c70b80391d65383663c8eb30072385c21cc1c1087137ee29990029bef030c1c1c3831ac937362238f78870710bc67783830f1300ac7594383885e33bc7408f0b008e34ec69e86d70daa1bec2e087891c8a0f7c76c83830d2e3c4c70b865b1b3e3c3a3c4c5330f11367e12f8d9e870734ec2178cef008e34f436b8f6f069e0e0c7598efd20163c3c32d8f129a7b10bc6778073024a046477e8dc31ff234f476c4da18232370a1bfc53f06fd367e28b81508073146401c4577873e15da6b6c24b052535ae82186db8e721b6c0394d4b823e3662089c1131b3135267ea817886ff0dfc3984113885e33bc08981211b863fe477e4d47885e33bc7fc81251df9351603484389a8310bc08c8cee9a7f3e547774d3d86ae3aca69dc42f19de06dc7404d358dba0262698c02f03ce3f2267ec38f007a07147fe4cf780aa09f480a476188ce382a317c7550ec110be740842f1e0e03443174bf9806e0d540a88f991fd92fde125830505252fd62748f8897e700f403f46df85de3d22217c42f0dbd2eae05283c8936b017c03f47b58a76159a3d1c6170d611e5e28f81668dbf1b7c76c83d7018a3592374c0370a321a3c12e87390d8e054236fc0d11ddd1a3e21190428c5f175c77744398a82147c39b818f02d20d140b34435859a081a217c0611f1910660308f92882b0a5413e89b4879f00dc8218151082e1e5a1e4c3c909520f3a1ecc50b20a235b2112c2250a8e3dfa1a4c22517f10cae183829283d7104c2f780e2827310d4217411780ae105204bc6070a05009604b81171a6a009408e8d44804b025c012838f03d5045e04b8d3d1a822eac374805f004a0d3c0278e13069a032c6a58cf70a6a04e46a2844b065615040c787371a7e09ec1828287006201ec1a48d49024634c408b84391b410d262f1900b0c621d9439a432b812e07ae6e6804e82730e3c6e64097809e0f5c04b411780be050c01d80d9027208b47f782c705aa07741388023063e0d2204bc6e90f6a070c02f80cb0a821cdc13d818f004a0e1c2a8834f009e34ec5f98bf51bce33f404183af00620f4c1ec8d47043e375c7028df70ade16e434e863f1bf61a3c6cf8f53022e18bc3d18f6f0dbe0cac04c8097083207ac7c88f328d1f146c0e1805f019633f45fb8541031e1cdc182828705ae1a3c01d8fef068a0bc42cf468f80620ebc6b5842306561ccc6fe86e10d1e02640f2859e9bf3136c3a7876c8f6b3e7c3da4dd184a61ac23dac04f1a7a1ed26d0c21f05ad10c60ef850286930d2421880e09a8f3dd46fc4d3d8dd2017c7ba4d3b9a7637d41c78df29a770e141c38e0c8dd31ba402780251a7a34ec6a2838f1b4134ee3748d3b009e00946e88d411a7a0d3c2eb8d471a9a19546a5819f2091374669e83871b411ba602783d70dd1372e30b843a8dd3009402786e91b92372c1c385d71ba138162888083006207b404c8f731f9d1ba6027802500ee38143da8de7071e37cc6eb820f00a20d3c06586e9023a367a374ccfd075e00c404186e91ad6108c1958fe50e5d1ba606c86e9022138161c380611ff6175c7024ffb80c237742e58fbb1bc13fd621d80fc9fcb407c0584fc7875a3f1a7e8c30905ad3f067ac864c9f7715147bc4fa780aa40327c8c75d0dd9384e03e80249c0b0f6c7bc85451c25180e285817a804b013c012860300be381469a8f9100fe00ec7d34f9183863732702c60300be1ebc012804f1c0a070c03f803b1f820f5c6b581171bd237ca702c04f0c06017c3d78e049c0703cc0714dff8a1215626b6c0311ad9180e7c880250c06380c69e8dff1a7634d40cf8fbb023a0a5432c8d449bff38246a08d3b0a7234d402a81950eea1c3439f833f089a37fa701c04f07ae380a7c2c5152085380e01286031c12367c6fe86611f09180e0278dcd009e382c06583d71bea372c6eb8cfd1c0614c404186029f830f5c6cf4fbb939e04144d84fa9841e05e27d3c1151a613e7e1eb804e9f230fcc0274f85823a37ca7c1c43d1f0312cc1e34f53889a113c6fd4f458386159a79cc2411e4537e61ed83d71bf1382e0308f8a9c1301843d64e0789aa04ea6ecc3a10111350e360870c804b013c6a1803b1bb200941eb8d31024637fe6a286611a9900e61d78fce804b37fc6a1800d00ba04447048dd90f5a00ec01c8025009e350467e8de71ad6020c1d78dd70dd21504703832b0e661b8404c81ed1bee146c2b34e07882e108c24c8df28dd309ec7038d4119fa375c3748dca9c1301746ec87ad009e1f04330804f1bfa0d446f74e079b96067c6eb46e98106014410786e89bb337640274e0587ae1ed2701cdf51b96068c6eb4dff80f2350a6f8c051041e14c40bc4d4380ba013c7c58dd91a8619846f483d71a9937a63308dfc9a87013c6ec805d1f1601fc0658195038637a46a183d71a8a34ec8248d4b0caa35326a1cf8b1a8537a60278d4306b20f5c6a24d439a82372c6eb8cfd00a2083c0418d4301b2044413d86e981621ba40ba4dd980ba3e2c3da83d71b9b34f46d0c5d71a8d35b61d78fc68bd319b42f4866a9a8737cc0918d6a99ff0a8c5574bfd8ac6196432f85f10a052fee5fd8ddd033e37425fdc1a7037237225fcc547031d1f063e08df306a237aa3e0c36506b2379a3dacdd70bae37d23d7c54d06951eb629f834a81c33cf4070460380a23fea09ec13d0c05109633884248f53))) (q (q (ReplayFast.packedGroup 6 0x42fe2da8576a17b0c1c16b50bb89660f1285cc5850d1142de0ae81d0831b140c31c818d0521190e1258e4484130b4410446398c72190c281432b84960caa7d7c6731f5d426e1aa909a9e8b0e347a241178a72045a825c2e920952fe628c8bf887b30d6c1ec460386d6180a85ac3031b85429e26290a69f530fb41db4da185ca36823c4c1a70f1139161778e448d1f00d4347474d80a23ea235cc31b0d7119de18d874c880f0c6c203456d8cee15b2859c2e9209d352e1808d4aa1470bc485150b185da04ca346c0590d1940a61b69028822700d40894df1834637c23bec0570ef91c760e2871c8f5f01b43d750af87f61372785c4c907ea3c2a70bc2ed0dde3ca47998e17074542b607690ab85da3cca7f5c17f1fd5352e2668d4a973b131426d44b987ea42aa24fcb9d09710a0e79386a50d42127c14182c0a157121c26f50a989b63eb435150a788fe3cea677c30519dd429626a830f0d29428e30885e09b330bbc6cc8270a1430bbc0aa8d991c89427e2cd8698a08318ec8204e07861e381a84ec52120e9426e297850b1fda00ac3c187811ede3f348219035890641da07fc03f206a03fa301c1a70c05404e02e8f9c822f045c8098cf6a13315142dc509784fa05ea84ac60f0d25423628c908ca12702942ce508d806e4232848c0cb038d423e01b85191f913f7600c8fdca11b3f3c7b28fc8a117142c7e74f779eee1a220fec04103f94086361902083fb148c0fe8166a113150c2de508785da1a221d4c3a90eb942161d99066a10718f4238502d8ade40b2840c6b50d2541fe0628226a0fb159442c4fc59f8a026283dc53b0b7141e62858558a0bf150c82f4d3b835e34ea83bc04d067d41d62b78fd6a0e70c741cb507189e61682837c161040141b613f8862a0d70d3c2b34f458a823d12833c08301311b6e36d8fce9c0b0ecc70250658a82063a831c465052541762498470a0b715440e75059809a351a828c6a70506085a3b4c4bd05e21da2827c0950265412e1f68095026634f41db504789a619140878474a07f05140a18226a06f03d4815c6170881409e084810d00454096264867302521d3a811c31f07891d6e7d684da856313142648b2e83ef1b343ad41f383ee0ac40f94cdb9d36336c1ab8ebaa03b0da41b38ceca02f3a9466483751d6140360bf822a8ea319c43a84eb3858e0b0c0c08eb282d714940b5422f8c7a134434a422b845e0b341154e0d9c1a1dca802c17f05291d463a88688a0070c140bf808504513e7e2c382411f3d40061f78f9e8deb1bd43514fff829207c27ccc16f042d1ede7cc87b69ff708fc73e4e1781ca385a7fcc63f0d293f560ea823703e93f0e7938e80876f0e741db4fc18c221a4a7cfc2fd0b52133c3df4f998eaa10aa7c6c18b1fd53e2e36087629f130bf43514e81899e3a027c2c2e70bf61a1a7bfc33308e13dce0508f729eeb05541374f738136008a7a9c155038d3c4e1258272879712bc1e547518ea21eea0c2c185051d3c3e3bc86889e1716a43df443f887e12cc1e54f078b0a0e7434487218e420ed277ec39d07693bbe79386a49db3066c7134eb38172089a740c5a90d4939160aa82708bbf1e442ef4e178be609ca709c39d07c938363dd874709ad382605282068f7f1efc3524df78a863f023a5c74b07c1370e2d986a49b4303ac7994d9985a2080a6b2c49d076d10b621684b89a9718a43514d45817608b269fcf570f6934f63a286f29a5b152479b47218e421eea677c17f044d31e60358f8a8e3b147c381c03d02cd1b660d58d30870f0e1c70446d7806e367c7b2900a8d570374011468d8a7205e2112c065044910be03387048227109c7c24039822604d401c43498db21c32023c065069100e63558703085e33bc6b280471d6600ac03986d71ede1a3401c8e4502261c7427085390a62410c7e78ed91e0e105c035901b1a5a0ebc69f471d8e0610bc6778d65008e3acc01580730daa170401c871d1c891e262988fc28e3b3ea474047038e061b5480f842f19de3acc1b48eef007239146b28047019e3a04696820f0e391c0e759842f19de0dbc783802b1aca011c69e46ab8072391421781a519dd1a362178d4b19dd17ae2338f78807310bc6778da1085e33bc74081b70bd6385c01480391e0e35940238d3d0dae1bec6cf8f0f024a047c77e8d99086e3acc80d85191a6234b22f5c42f19de00e47838c790382044c3c48d4481ff00fc07f43cf831e0d1439b42238086099c7f740db808614941368168807310bc6778e810376359401c8547008e31e46e18ed900da409c759802b00e61b5c7b786fb1bee3de47c4837d1dfa17ac8058d991e1e3c4c1e780d901ba036c23a86ab0b7e088c10f82d70d1a1ada1e7c50b085e33bc0159043082e06ec3818e171a760f3c01f8d2c9bef10bc01c85471b863b6403685511ef23e241cc84670225370e759842f19de0d8c74081bb1aca011c0158d478a1635060398fff0f0a3fb269dc50d1a611e260218d4a88c715d40f141139a82370a01cc0391e0e044c78544619ec23f3a1c1c46308c212e2089c5cd1d0100e678580391db20e0c1ea80c91ddd00e62178cef007201246a38dc28073044c1c1837f1dde10bc6778d3b0f1200e269dc42f19de0da475940399d023c2c1c1837f1dde019c69d842f19de01cc36b86d51ede17046fd8e45007237dc69640399c1a) (ReplayFast.packedGroup 6 0x52c55e51ff8a363d7a8eec17f010a33ba711ce7104fe388a12bc25705ad2b868ee8ae0a3fb17447394289861e44bc117811084af0a2412b460d8b2e18342f045ef84be09746bd41018cf63d2c080425781be17bc12b51fb897a10ea8fcc25d1bc9461e1809186a3ef134c80351f584a23faa8f9c13f208a05da67fc2a919fd47c61708688a3df32c4659835f195917b62a485eca1cb070c3354b49a1ca2d242c48a4aa1cb1614872509f85e6427a8f6c2f305ad47ae291859ca3ab18f48ea51e98c7e1aca8f3c7650c59086610c8294a3cb15e410251e381ca110a7adc253052117c60bf83051eb5104e20985f0a31f0c2c27c84ff0b72463a8f0c4f909fe16e28efc565092e0e628c3c4cd230d472e79983a301ca472a8eec29b160d476e17390b8a39346f47aa8f84843302ac10c422184421f0a84ac1410286072215fc4bd2129091615f8245239147662d485ad1541029e0ab80a70409475e1288292a3ab124c803421982da08628e9c2f905fa2c228e8d041223b12fc88e416b839205ac0e7511d8b2a183423646998612447204bc4bf0d321a4c2c78595012d14fe29f8502a39f183c23651638d6a44ba87cc30722c5413e7ea90f9209d460e1689182a39b15940e751b9a37233ba8e5c5f31e5946e61688fea84430bb48dc40878442021a0b5c03d02d54726148816d042d471e0bf8085200a04d467751c5850e089a8e1c25105ad01060eb8f4904060104358c51f02d1087630486b08433087415c8218a383147c10251bf8af20f22309c6130c1243228dec2e501e23cca8ddc3011d0146e63778f291e6609841d151b78f761b3c6d051b58c26140a342c2ed0d0a42c28d9c6390cae1816190843a8bff181427185fea3630bf474050c98b6a43228d7c10b1c0d46b62a385b8a35714340a851a9801203e28d3c2f122d611aa8d2cfbf2319468e139804304e1468601d81c6a33f0bc430d84bd08d53dee07a8f7aa33b12ec1e684b30885466e2d488faa333463401e826e936f26dc57782a51389465e0d38ca8a32b147c28e82749f1b042c7c651938a42167a8c8c16504e9460e3549182a31f05140a18228a31b09bc8b88166a3173d5c0b351898a46167a8c3c6290d4d461612586150c1606327e9c67f1fa5460e10f8290a3031024248917f897610ea8bec10b020e008a8bdd08122f301a4113517789763cb2869c67d21a500fe01f804104e9420611682270a8e1cda3cec2f10c224202231c4bb0f39021e0438462820312fc34c858f020145d616e8310a2e703940935129860e44a2466c8cd11a2008a7fcc3091ff145c6137852504e545be1838290830b0c1c0c250bd849642f28b6c27105ae05240e981f0a2d709c429190e8a1b7436c16b4f8ba1f207d2141c3030e2e0a0a0b9c2fd062105c60b981711f153cb62498f2ca2d3134c09d51678c7e0a4a3bcc7790621449e1259126a2cb12ec1e2516389a6043c09d51618d9e1f228a5c1b31c4d1a1637b86849db312d4255843c83e71bcc38a81f29bbb135479e4dc98a76452a0cec19d1bba3b64659419d833a06a40da8dc8a2bf0b7c8aec0ed1e65040633c90a5065a13542a18100833b325c0ce8ca2a2b713dc27e85b8a2b300448abc02101f145562f98270881f103c31b860b21d506be67681af19413f0e1808fc2a2a70d54665515184960a3a863c2ed218d44fe045913ea2170bb488546858f7a1a128a7d14d03722e0a8a6cb75037a30828a5c53d0d6545261688200a28f31cc0d98c00a28b31cc0de8b8c84cb099416b51438f761b3c8565141995206c46e9513f8d9e42c289ecdc1023233aa89dc24b0c7e0a42890d12122730174088513782c6366289ac22d044e151c899c05f0e6d3f9e0e881c900be3f9a898c03b04e906160858184a25f18fc852512d899a42d2895c2ad104d3cee2418f3aa2531914893c10f052544961d88688a233092c88383450cfa4462863cf3307460394863443f897610fa4dbc2ad054626da891cfd90c01064e26a830f0325448612680d904dd447e1708686a23b192c359511b85be0b74492511984960d14182867f0319445e2a1864ca22b05541024ff38d6a18fc7f98692844b18540ae827482033cf408041938326089486551138b4a18848654dc3899e370a888c5650cd9443e25384b3079944360a390e0a2171a247aa90b0879712941e551098cfe076c16b510785de058c30a827085070a0c10b51058be609d287ad0f51e65440e0aa85790be63662880c155039143fe7948688a1fb093479a50fb85da3ccc7aa83a2a1f31c5437950f780d2063a87acf4306211e862b782028327064c3d080651c0d13ae27484ea844b08943d090f380d204ea878c5990a4d43be16882c7086143b616882c704e143ae12785f0a043408408950e984e209cc873c04302cd211e423884b0a0543962c38a38a1c7093c3058fb0883b18f420e50e1849a008a2efc5df0e4d437e30a8664a17712ec85d843aa18f17cc13b46498c92431a86ec181017e08aa86dc39f0742078a218cf4b08620b5a86cc0410f2d435617d90d4a1af05540e550d585f229b2869c24f05ad08261048276a1a30b5c7a581db0a05006e00d8110a19f0e641c880611ef142268529089065943363ca8600a197135418786b2a19316dc28150c78c8e140a862c1db0aed430e24b8440a1830e8c07285f30881)) (q (ReplayFast.packedGroup 6 0x147c3288c9703e605324c3c1b106da3752226c6510a3e485c8768275055a03fc07885630ac200ec03f805b00c2017402f822722a229ec578816f1c420d4c70f44198ac210620a6c0f10ac6146c28f85050ca2196432a814d1cee39549308353033232d472f8e2924aa0e1a0a6c14d029616240f789bd089a261c72b83651cf5261e73789871c9d1b0e3618330937b06c46558cb7130f0cc4484c6c30bfd113622680cd1a11113619887350f3617fc0668d0e854f01847ca42219bde38742108e1083e732ac2108cb681ff03c428d851f0ac2194432c86552146473c306911d01fe090c0f98221089a0a9c56983230b123952226c243091639ea110c243054e2b3c2c48e8283e707cc1538a0a83e707cc1538a0883e70c8c1539249141d03fe07f8a05145228b4513848b06463aac12f8dea81ff08fc07f8ab9163225740a581f281ff03fc2c48ab7163a052c1fe8401009d03fe07f8323156e2c740a5848b1c1d03fe7548ded09164802078c5630a36147c2b086550442113458a89bd2146473c306911d12b22ad45878a25161a03c40a580950b1235bc07f8d00889b08842b1851b0ac2194432c86551212274c8e7860d223a27344c3844d1395242632a86590ca2158428d82210ac60a9c48490a3055a274a484cacb239e183488e8ac5140e2b0c226c5891e2108862b1851b0a3e158432886590caa11345ce82211212268c1508aa69213088432a86590ca2158428f851b0ac611345ce8909053626c2484c6550cb219442b0851f0a36158c22682a71739088632a86590ca2158428f851b0ac611345ce86210c8a18fc4848221054e2752110c6210caa19442b0851f0a36158c32c844d173a191431f890904420a9c4e742218caa196432885610a3e146c2b1844d173a1884322863f0442242656689a3158e090c37a4221899a1bd47c48243044224225cecab5173a18fc58b8f570b52386c12f8f14973b26f455a829d15cd11365ce844d15ce0a944de444d937a19141258b11220e09c451292670b0e3bfc76d8e19089a0d346e24b9da4da0a8c15686211362191431f89cf0dea275223fc47f173949be9208a32a4db09041218d99130d1bd617e84cd0dea05ca928c51f24a149ae9268ceaa40b13249028f88a4d3147c7088def1bfa0db41c38ca0a4cf0b0c162832f0f5e0a3a932ce3b06a638d264dc0e50881326664c83531935496692c8cc8a497492c931c1991941492e8a08cc90f5e0d4c66b44b3896612a421d4f11a4963c42930c1b70362377a92fc0d124bb032c1e44e4b806e066492e8e4b0e0210847cbcf97066149760a9819904be392a92dcdfd033238ea3d9c0370842097c3d95259836237ba92bc04f1d4a3be492b803708421ece3d98330a4af013c12f8ef89c3338640cc8e46a4ab19147b652539c2206c467552519c2246a60d58e7a802b00548d44c95824a33241a9811d19ae0cbc64a524f814a0812926c35702323b3c1978dc09ecb3d94198524b9dfe108475a524989163aba923cfd90bfd37f66fe83531bdd082617781550411491626b8f67074546fe3b686ef1e5242c4843808b237d490e1209174a4830b8412085871e1e45d290dc611243548fe2ee87910ee1474635a91cf214a163c8e846ad861a1ab291ec4972477156c1c845778b1e15da30cc5950c3211aa38fc67303aa1c7c85a47b79f0a17ec3db521385ca3cca729ce5306de0d8c72650bf85be484a306c2f30c19370e0ef90be88270c0c6e1425584aa104a3a8c2e10ea11056081841497fb15745fe4ca5891e1234587419b994a066a487c487121d44de28e9136a47319142385221826625f2777c4c91dde136a81bc46724411aae30b8605206e372c3558440a46f121c247848d166d48d61758686a4670ba4099452782ca149a918d1611e3548be3b9891ca4270ba4909522d890a122c46d522ba1662852914ce4f195e0d5c72c52278dde42b2912cf550ee5488e37790b101160bbc10382d11c2d4886035834aa43f15342814e539ca60d5c72e50a99c4a32fc8548ce0996732cc6558355195948761748f32a4370bc42355205a40a1f22777ceef0ed548662648f88a42f0b2c1618270a42b132417e8fb881bb037407c520f8282483a8a7c2fd1f5d45368a7914ca4270bb4517518d801a0934079918c9c07103470147a3849e1e8a8a7c1b7229d329e32e82729947329c651521185be04ca712ce251d4e0d5c762520f828a080a906ce25197e42a61aa8ccc9c4b0d8c1b78e8a82e70b840b94d2583d2079c6924ddb8a3a147c1384dcf891a121c5914b4f891a121c5a74cb1899242a20cdcddb1c4a066c6584ca7837206dc0cf8ca6994b373c6528197193d373e0d681a11b9d481e0a09206a417028c0114e03849a380a904c5230e0510ce30e8270885b10cc21650d185de4342903c143038d3f4637790b28c8f0c243238f5a924f0b7c16e82e1124d389e33d824b1fa109de16882c704ed328e9038e27037a328a903c1a5034e32ca870cf4b21c20b5a902c74709b91de61708779223d46d60d1868c9aeb32c408f8d7480371d1c26f40138026006a304c60923693d0e8598f4322e904061878100a39f12f48e741f3812a16240f990b2a09f02542c4904e846708cc902425784ae04ea902c1d5042d479617686ef1e5242c4344808b23c93d3e85a8f4f2171480e8db8766a403) (ReplayFast.packedGroup 6 0x30720bcc1bf038a06543c081791842300c3bfc5310ab2142c60c41798f021cbc0df81c5032a1e246068a7f188605e43bf8be5026a2edc1eb8b9d81a231420bcc1c5037e06543c08789181a1cbc53f8c430a7201640a08c71173a05e4386873f029a111c64f85431866325464c4c9f98da0f7c1ea8bb7018e314264cc67f0cfa12ac33d864d0a06312462e8c730c9e46cc637842100fa22f264ac1c5032a06fc3c08789186630343978a7f188614e402c8b9d02f21c3439f814d088e31c401e867d059e12ac33d82d3096a13a4292815d0c9a31bc14781131792036407e843b1893195c6394b9d838a31c40df8c0d0cfe19ec106821118da150c2e143298a1e10841d6832894ff07140df8c0d0cfe0b5425b84b1059e12ac25a8141063a30cc5ce8c710bda0a5c28285230a4a317421d8c6b18de1084805832900620eb45cf8c5101820e041138bb7041e29fa5cec1c5037e30cc18a831d181a065433f867d059e19ec16981410c4214dc13f8291173a140c28285230a4a31ac63785e3189231b464a8c97841a170a64acc0d04fe14dc030819502ee1c2c3b28dcd0c613126108856923e52e76606827f05aa0b3c2a2822918da08445328341070a29ac62e844f02462f948098bc88f131e24567c31d0cfe19f40a08acf0a0614a42a29079162b173461b4b0f8b9a31d2567c5230a4a2b2c29885d3181d2b2e2e98dff18ed1e265658b0d159e37fc5878c2d18921e24620865d18992c3e6ff8701187219fc33d85b9187a150c32e8c3b209230c2586c52f0a62301a567cc070e023012565cacb159b17346234acb8a5e17346088dff18fa30dc3c48c610cba3202563c5c11be230441ef8c06958b310c619835717052b0e28585091871065e29c81970e9a1cac84749bd87f61eae2c28f768e03142c1aa8fec8dfb108428a86008dc7112c29a863089cb12ec7c0844288bf0b448e2444d8b563eba20cc2eb0b0e3dda078c0f10a7a159a098c7250e521bbc794874702620e8a0a9c0ed21563da423f40338066145c0a941178332045a1fcc2ef1e6a44242de437f80ba11e214ec6590caa0d3c1fc829d06fe070c7209265065e04746d3437f869e196432a8c9524d63aba153c44d0dfa335a14ec6550cb219441fc829d08be0a9c14e8ea5069e034464a42a78caa196432883f9053a117c0ca834f06da0d4c153832f01fe335c76f81c50a2a108420c87ab006e097c6cf86f90dfe17043cd860109ca1d340638d58854f195432c865107f20a7422f834f054e0dfc0e28c94854f195432c865107f20a7422f835306da3b7c77c82a719e90dfe32a86590ca20fe414e845f06a60dfc08e8db486ff195432c865107f20a7422f84210a2a0db40ca86e3006e097c6cf811d0df21bfc6dd85c10f360dfc3008d391b5a13943a646e38caa0d3c29e8f371941117e1a78eaf1e063ba49358195038a384473d80371b3e1be42e0845f065e3b3c29c874d018e358222fcd9f0df217046e0877504fa0154767817506fe083c4de429d832a0d3c1f5845f01fe07140e1832f0dc60a747578f031c2239ec6e0803704fa01546cf86f90b8237ec0ba8f01041e10bc6b0429d86ca0a72371ce3506ca3902270c02f03ce419c38486e309c21c0436c49bd9ac2047469c47098e9a419c3708708930f261c67581231921261e092811f1b291ece8a081a524c503fe07f8ec31d2e0d9476747ab9cf639941a98e568dfb3a5c1b68ece88bf117c6648ceb06ca337a22fc45f06e60db4752445f9d5e0da4774444d889a33ac1ab8eae889b0d4c1b08cc881ff03fc75783511dd103fe199835901fd10666fe8e1087f3010429e906a8443066471640738096068403941f38f56117a0a6c5391fb503fe75283531d8501060a680f10a36195411080411d6a0d4c76d40418442053407f804101e2147c28286510caa37f41fc8353006e3b7c6cf81f308421c042c28f9687f33a5c1ac80d11d490a7608e8db0844314f407f85611e6d053607f8419029a195432c8ece829b195432c851f0a3603c407f8eaf029a1bf43708eff1c220d4473d803703d23ba406680c71a5242146b0414d8caa1964328851f0a360104757814d1c1e3bec01b8d9e829b384401b908f03d2367c73c40ff8cb2195407f8eaf0caa196407f8ceb0caa19642b080f1249a03fe02080f10a36147c28286510caa03fc092814d19ea32840f9c0370842097c9238d9e829b19540928cc882973f640a840ff81fe33c41b68eb481ff04942c38585194233d46648421211e00dc7b2404181e2158c28f85610a7a196432a804124b2494c1b683532496328432281992282335c03687368083195432c92510a3e19540208def0356395a020c04101fe161c2c280f10ac6147c2b085050ca214f432c865506ca0d4c92b814b0c8a44cc92d8e4b1ba60cbc03080cd06fe1c141108d051a9a368c02a8e1b006209f410a853306623d1c0be414b86a614141c392690f663b7a07fc0f10ac6146c28f853d0caa3ad470c835300be1cdc76d8645070d010615680ff01e2158c28d851f0ac2194432c814b047e08e40db81ab145e29ec6cc820500822afc052829d163e2bc41fc8645009e499c0668c99193d052e15680ff0a36147c328814b145e36641558abe8297147c07886550cb203fc1568e7b130e05342268abf02960a746ea8af106a619141c38dd6829b)))) (q (q (ReplayFast.packedGroup 6 0x2a1a3bec67b22b51d8616a82cf0b4a0844114907c8a67000482d44fb87663f3a232c04b0f4d0f0e2dc8b868697012c18e867f0cfa19ec0a085030a0a14941a5847309f6193423283c289f7425c5f643c38a62012c84b855917ba2fac5f183c30f0511ce08c8be487873dbc814434b8cfa19ec1a58c71186619341b6846518b90d2e33e867b06ee0dbc61d8c3106531194326421386de30b20bccc4d01ab30f41ab8b8c8007000c5c08c4106ae30c2001c00316ee0d84616400386a60db45bc4001837e00041a7800306960354696817905a60b3c147867d096219ec25a84730c9a150c1098acd1835084e1af838482f30a5c109835502f103561a5800300020d3c0df867f096219e425a80d5161a11ec194833f09f614cc60d8c0717be30b47d3850b0e0e3dbc2e98c450a4616741e183a5173200c43b083308a670d3c1aa8bdd180a3e9c13e84550e16045424c8765178618c421b85e3187113ee6258355187503561a58003000206fc0688061063a00f433f82d5096e0b3c33d8141019603141138089004603542998a7f09f514ce18a836717c230245cd8bb500aa3e9c09f80310106350a27dcc2f17620f6c61b434b80020d3c1a584fb08ce31e227dc001069e0d2c197831d0006071433f867d028219a429285030a8a11bc1b5838488df2c5460c4385983e1734630434b80060004068833f867e0d6c1b38c2c867f30fc1aa8c2e86530ca41aa835f18610ca6620836b1859084e32b8c4c82f3195c61e417581a2316a001c001038a000c6218c3306a22e72040c67f0cf629fa001c1c5037e19fc16a82cf0cf6031411380d114fe31445db83db18d900060e280010102000c6214081800207140ca81790b8206fc6068c211f9a19ec02c85390d1a1e1c0a68dfb0e9a083413d8bbb088e13ec6364003800207140ca81790b8206fc6068c2100062f9433e867b01022edc10780510e9a05d47ef852904f611bc6384081838a06fc0008c21063a06540bc85c1181a19fc25b84b1095605043bf8c6d0a6608440bb808104fe17b4638408198da308429185c918d5000e33f867b00aa33dc13e8dfb0a5205d464b8c6c800305e47e685c1037e065416782d300061e243c18f6f00020a3c04085311be2084c67b867d096219ec25a8ba917c6016c19f8bed06522f7c23980590c9a37ec2a18be8865319fc25b84b10956050418e85490bda148c2928bdd17ce2fac1948be107021cc219fcbe3096212d4310827f209211d40bb8bdf04223eec5f442139be214c41098ba9067e2fb413f878702ee2f7c1088385085e2fa219fc67b052e2f7c02c868d029a37ec106844709f62fa2109c53119ed02060df82d3059e0004147819502f2000c7e6867d0cf62f640408b0d180e015c3be833f182a111c3268543158e30445d683d5018e3022040c001037e2f6416982cf051e06540bc800320760b541a585490a8a30541148c11050202041c28a6504262f6a1a5cbc100c20c7433f867d0282140c2928c13177e305414085e30c62111c227834b070a302a5e0c52d182a2efe14b8081823a302a000c195037e05e400187890f063dbc00085290a62303c5864001832a06fc0bc80030b8219f433d8001010237c480a827b17762efc2a4846f88de19325dfcfcd032a17046fd901504f637c425b867d096212ac33d84b5177e19342a180c51f352efe223833f018a2eca5ddc19502f217047ef80c5177502060008195037e05e40018fcd059e0b4c0408c07067e111c5e08c9505222efa64ac67f05aa0b3c33d854320fe170a5e0cac717b52efe0df9013177e301c0ca817900061e243c18f6f1f9a305480c8c0b00fa3014285803520861d8620b8498810306fc000819502f2000c3c487831ede407c01e82cf05a605045e08291181e02045df8c0504161d8460540818a8a304418e9013204e02040598bad042602c2607c2d3059e06fc5e08291063a00f433f867d095612d40a08503180a14940ae8c1302262efc80980d908ce3fd25e0c31d0cfe12dc25884ab02820a5c19785ed18160e042918525180a30246078329182500060008bc100fa0cba5e0c195037e05e400185c1192a03145e04c95837e301c0298bdb818a2eb2000c195037e05e400185c1000203145e08c0700a62eb25e0cdf100b22eca000c0c500011dfe03e842e800300040ca81bf02f2000c2e0877f1be209fc5dd477f8bae0344604400185a60b3c0df8291000206540bc80030b8219fc16a867b0efe089c5e08bdb1be2084453f8bb897b719fc33d8bad042629fc608477f863a0b4c16781bf052206540bc80030f121e0c7b785c10cfe0b5433e81410efe05dc5e082290a8a10bc2818381180a148c6048fc7181d2f0603e8a6494ff15142e1477f85a60b3c0df82910cf61dfc03e842f15ee16cc608477f80fa06540df81790006084416982cf052202ac199867b15ee133c20987c70d9a175c1f340038b82300c2988fa717b61dfc3c18f6f14fe30a413f8fdf0f0e306c0018761870a1d82001cc1f1832000401e820b0006402c5e08417184e09b47f44a7f8b821dfc3c18f6f1f4e2f6c7e6867f096e12c42558141192a307c53f8c1b063a0cbc2f683810a46149460c8c1d18460ca46134a7f8cf61a343c3814d041a09ec2238a7e992b170433d829708d2306c3468787041a09ec53fc4fb184a0f7c1ea8baf018e) (q (ReplayFast.packedGroup 6 0xffc109855b0a063f7400e80110d621aac282867b0cfe16e463081410cfa11cc2814505828219f433f851f0a0600747ee84ab0002004435886ab0cf616e4282853f0ad211ce2d484728ad319e461b8c75084223242c288e28a7f14fc32a8651190914fe641865b190d141619984b10cf612d4310844b08e214142d488f08a63069481945058132000461b8c6118ea31fc01585110e761cf47b7900b0d1e139e63e80db179911ce00086790cf6236447f88e70b0a30d462f842308422f2c06d8c76878b27542d589968687032406780010a3e1ed41a18ba307be2e3a1a1c0010a3e1ed416782d5045a09b404c84b7059212c425584b5078a081c3cb800920ca0d0c6128f9b186e381463a43c5804e000428f87b5059e0b5411680990cfe12dc25884ab0cf212d4109856723121a5c1d2852903ca0d0c6128c111f360684384434386860f7c5d7434387be2eb40d08211132d09b6068826c86530b54164832884db09b429f8b8916ee147c19980990cfe19f425884ab096a05043108b8d0cc210ec5c084710842112c59b88db067f156c281426d8002036c32f8b6f02462e02109c67f0cf216720bcc001096e12ac1e381fd0789026613680990006084c33081788427084c13680991589084e136821306c60d545bb4213813209b41098b7886530334103426d84da016c04c80d1003219fc33e8141067e0ca461f8bb31886147c281853b07b6311a194c26d01a2017c02d82cf05aa089c33d85bf06522ebc1ef8c24865319ec2df8329176a173c5dc43298cf616fc1ef83d718ad09b61a784e6813309b409683291865001630087950f321aec370800501310ca6136834f06523014036870508dd0ca60b6853308dd0a166188ac30cba30f2136c31d0cfe0b5425b867d09620b3c255867b05a6050418a826d0a160dbc2398a7f0bda140c294854506520114035806700c20d0c5b8829904622db45b98b8b170e0a1410a813f14d629c40be85af0c464112194c26d06de05042398a7f069e0dac1b384e716e619f433f831d0a06151425884ab096e17b45c58b7b1702000416782d3068e2dc414c8285170e2dcc16a82cf04522dd40d1832889cf00045f9447384da0dac1b7834f0a4a148c274850b062a0b3c169873117ea0114035806d00c22dc45b98b81170a2e245b685310a662e1c2b4821508e62e2c147815e88e704fc2f1828509ce1c3c0be4349800201fa136c001025a09b45c1834f00c22fca096c1410a3e04b2136c36d06d231441368c5c865308444c9426d868e11ca0afc67d0cf6152419440499eda418c3d74001869201241a79009009209b41a481c100022de41098c42809309b4024834918360704621867f0cf617348d68c46809305041a48a7f0a4615340e080491842308c33f867b0b8a16e4612404982820d2453f85230a9a19fc33d85eb069207043178049028229fc29185250a9a057c0ae84730a0a31442e98c528db73d840894505895612d434d843b0a0917ae2e985cd0b7231d2282cfe90f1101261a481c104da0504024852514fe2b1c62140498c5e0d240e08001032a0504386879314fe14142f585d118662f9401583ad00921b6a2f5c06d0a9a17ac1f5854d00da32723c9c70d0af21e4c317826d069207040ca8c4318362b2c3c18f6f185a00ac7e3470d910e1e4c3178195159a148c0af815d186a308c63b8acb0f063dbc38681130232105c5e58fe917cd2b36443826d0692050453f8ac78bae306a53fc67f0cfa0c7490f488784da0d240e0867f0cfa05046218c6b063a153429185028f270d240e0879304da19fc25b84b10956050444385d70a5a306c6148c23063a148c2f6488784da0d240e0867d1842310c63585cf063a148c83a8c6c8f2717542e88c208c5f09b41a481c1000219fc33e814117062dd45bc831d0a9a140c29185d3170909b6000826d069207045c18b750cfe19ec2e691ad170d10ae234876084db0d240e0826d085631b41ef8bb707aa032462845c3989231c2215c67f0cf646b2136c5c306c614bc0ca866f0f2600ac84d826d16ca047c215426d832a221c136909b00560d8c297866f023e2d74215c7010f061e047b78fcd0e1a422c83b840308560e74265862e910f149433e86790c3e105c42cc7010f4f3d8438647938b8630e4092811f023230c45e18bdd086e3e3a3b0c67d0cf6152c146864c8b870d8c2978349032a1d846ff87811f9a41dc223867f0cf6047c08c8bc317ba1e4c03480d9022204d48e381871762170c1ef8c368ec306541b1804d0056415c830473f86aa044a386c50b06de40c2299c67f05aa0b3c33d8545085e089c2e143c381922eda1a4c001039e15740a0851f025a0f0c000867f0cfa140c2998c2d00560d24001866118990d260ca83490caa31321a4cc070096312c1a490328a6712c4167867b05a612d429983570e1a0a4439f8565118e221c13f8629182e22fc33084708e7f305461482d5059e15943be822918fe084442c470d8a660d5c25584b50caa194432c8565087622f46348421190914ce2998c3b0caa30f2299cc05032a40cc386873f0e7630c43308c3c878714cc00081411706147c2ae812d0cfe19f41e185028a7f2e2c32a8b8c87872dd45b9867f0cf614fc3b083c28a7f000c3308b8c825b19fc33e831d0a7d04ae095812d16c204fc3604789824a047c5e3477f8b52) (ReplayFast.packedGroup 6 0x5e404c80010786000404c83ed092e274202bc12102f2026400084ab096a04ac06d826d08760c9402b83af0785015e19280010256036c25a84ab04da10ec09081790132127c00080db0a120abc27d84170686125c02b434386862e1442c8c6a8687026400081fd16d60d0c5cf4509800231dc0fe8ba489f7142c28a8c6e855f105c00080db09f61424157838503fa145463b4509800212c4167838f19fa11e402d813a870b026400082af03fa0e145c244fb8132000424fc3ad0787125c4e54325800204ac06d826d082e04840bc809918b2145460e832516f60e16026802b1ad50d0e3d3906084db04ac0908179013209b41a18b7b009a00ac1c28b9b0786351c62843c38002036c62c80990cfe19f40a0851f0786314c1d9833f08550f0e28f8212867f206c19f43858002036c0908c59066602640fe8c53183a0e1421583c3072510ae4e68421189e0f0e3308c5a870b174c628434384da04ac0908c1d024205e4192c2850002036c021809905aa0b241928c510f2e032c103432598a6316428a852f15961e0c7b7832501962e6a192c03109f50a1633f867923d509b6095812102f209b41d683af064a0a12193c51f0132000433f867d028231dc19385030a760f5463a4327902e207c1c7842118bd0c9602180010a3e19fc33e8141055e07f41ea8c750a76455c28142af8a3e19fc33c859d17410a161d783ad0002026414289cd064a0c9c02b82af173e41645b542af800207f45c2811920362f9a02bc00101320dfc0658b9f00ae2e42142c3af0002036c0218121066602641ca8fbf01962e945cf8b910a2a015e02b90970b960a145ca804717450a161eb8b8e84db04840bc800113ae09b40908179000219e44ee8099139612544ec89db02a6242a136c001024205e440d809913960ccc33f867d02820e4428f833e825704ac0908bc502f212ac25a84431db2149432f8bc90cfe19e42e8859d179504ae0908179178a09b40958bc7050a19745eb428582422f141998099000219fc33e82c90cf20b4c0a08bcf04e614fc0b48011007a140c1ca83d50a762f32136c001059212ac33c82d3096a148c292917117962f3c22183ad13ae27742fd89a482570484199809900020b2433c82d3028211f476c812b0a4a147c8b88bcf072214fa095c47d066619fc33e84b1096a04ac2388bd1089620844e7820ba476140a095cbc50cfe19ec1ea8f5d1799048604c80010cfa0b2433c82d3025611f414283430a5e09b429280db1db2187c090909b04162dbc8cc82af17a2193c5eb42af88fa0ccc25884b50c42112c23882af139d0486136812b0002036c5e180d102410abe33f867907fe1674194412182422dda136c3430a5e0a14095826d0666026456183850ab21e047e682af01a240d45bb42af88fa12d4255843b055d0e161a182850256426c1c2842101a22e221c2c12b08fa12d4255843b050a09b419982af813200041574343850a04ac23e826d0666026400084ab096a30cc1a1843b18de1084157434384da30cc142812b08fa0ccc04c800101b63b645e48423055f27340688396850b09b4068914c82f72e140dd8c22825702641a18285078604ac618849f18ca2d8c284852f0cde37fc3c187811ede17047e6873f0e1a2f1c5c0817b1816152c33f867b0b720e120bdc0591f4e05ec0a68be304f6111c809412b87860a141a18099055e0e2c2b4842b171a14242978dff0f061e043c28f6f1f9a04ac643442b8ad20abc1c5826d228904ae61e804d062e19bc08c870d00562d7c215812a8ad30abc1c58285078614241a180990cde195c5b38c3b0b862e2c38087830f023dbc7e6870c855f0f0c1a183eb0132000433c867b0ad20abc32b85c3837a069c5c5868f18290abe4e989d513a2132426b876b0eda3c9c79486a30d3e0abc2e286888ad30f0c1368569034e45143478c168ad30f0c1428b69187a14242978343013219bc2ac87830f023dbc7e6870d01a22e321e1c34304da170c62e4285868609b41428c5d18de194c63842858786142c14243c386860264000866f0c5e1e0c3c08f6f0b823f3435586b116ca30e42f5870d17120f0c5f587750ad2304a386c52f005640c408c90771f9e100c3ac46b1868619743298c868c5f0d0c31786ab98ca318c3278c688c5f14bc04c862f0ab20d0c0de81a70372300c347865317151a3e00085688c5f02642ac85eb8372309a29fc9d3139a17ec4d1449f8372307a239c291034a3f2a1a1c34308c319e433d86b6878700f41c58ffc86870d0c1368c73190230f41e18c7b0ba630aa1e1c50b0132000433f86790cf607f4291859d23122e9c61583a503ca00c47e7872f0e6617043709067177a011c2df8c17041a46d21a1c3c3068617346154343878611cc618850b068613a429a8099000219fc25b84b1095619e425a853f03fa167424f8c1f074a00c40dc846120f114fe23983c30b8a317a239c3c30c42169413683330686153c274865d158614fc2e284728a7f09b404c80010cfe19e42ce853f0ad300f41c589b48a7f0e948a68fed0f063dbc2e68b75201e30621e1c26d07be0f0a1a1c3430a7e00040a0867d0cfe140c0088fdd04da15a433d914d0b5220b22b4c38b00fd14fe136852308e61714282c5c9184111ce1368c6b0b9a308a1a1c26d18ba173460f426d800219fc33e84ab0282147c13683430712))) (q (q (ReplayFast.packedGroup 6 0x8461088213898e230a108c211118646fc26d421191860fac17684df248a1db42f986ef1e5242ac858908701ca022c2bc919d0417457445e41fd863e408c1e385790373022c88541a98842108c87d41a3863e0c8425d843b22ca0f1c2f9857901161a120bdc31d06e60d847444179884e0cc20a5c0d10196348402781e71ccd04b62b78571045904ae2749070824309fc108817681b7145c01b814b0df9030607780eb121902664d380ed1205020608f8d8080e7394c659406d85d6161c34440578c8211c2024c76d1e3d000602b807300023db4036854d025a0204037804907d60b3c16990091ef20e64233906280e7030402b812d0102012404c85d118663084606802b0a220eb40398fce818304ac02b812d18d601242eb8c2280af0204037804907d605e402b8099000230b40608c43072a036c62281fd1732306c1d781bb1395036e02b8c2d0182310c02483eb010201bc1ca8179013200041d689cb0376306a060c08100ae30b4037804907d605e404c867f0cfa050428f812b188a0eb42e38c470a76140c45d8c4d0cc20e4a040c057010204b460d804907d605e42ea82851889020604080570092310c09585d11889020604080c1024204ac33f80db18e904ae02483eb02f20a12090c5cb00910306040831d00920fac0bc80010cfe0b5433e82cf028231ac61981fd0a462e7c53f850318420ebc606854518da08a4108819f1331020604c8081018230cc0628bb7019630847028b9e818317440244081809217445c1404b841a0202024c0570182012c2bc8049024205ec621812b170505ee0968b7906521c72090c0490182015c0908c4300ae05ec2ad8057009619fc33d8c1b0b9216e4623417b8a3e0264000867f0cfa05040bd8503183606dc40b417b859e0b4c29e8541189611cc6034121825a01240908c6d0182141402541218cfe036e33d90988093036c06080490cfe19ec090812b21322e1a090c05701a22de2024c0c10092012c02b85d31835012606d80c10096141c0bd837d02420df42a8809900020b3c16981bd03461a6c024828f17d230444d882810695068e2a685491822119463f417b81b619fc33d81252132318206dc0db018104ae01e806107020d2206dc5c50095031e0928c688097015c06d8c2d188a00040958b79241207940fe8b990062012c6218099050a0e9484587330dc2419c0638bb2825700040fe8b990062012c6218c1b013219fc33d85cd188e0a148d683a5180e422c039c63300e5012e60d85230132084c0958b790096301c1ff8696809719fc33d81a1009601cc36a85c11bf641ec623412b9836026400082d5059e19ec1c68f450f6a301c6238229033e0f1206dc099000219fc33e8141063a04b406d8c3318d607f42918b9f14fe140c6108031181a14a42a28c6d042204ac0688b82825706840258d4900e5036e33f867b2132036a090d0090a65036e0a080db024229fc2919009070205ea090c121180606a40688b748243068c0dd80d116e5036e23780990282036c0908b0f0a4629fc56741218a160264612852b0ab1036e04c80010f063dbc06d8c2303fa2e5c018908b074a0a1206dc7810b821e0c7b7831d0132000433f84b7096212ac0a085cd18ea07f42918ba314fe17b40188c1118fe3fdc5f4834718c21cb480584e6818319fc33c81790256015c61f812d0416314202bc0db0242015c0608c5103723072060c12102f2147c109851f01b6015c090867f0cfa050406085030a8230240cf8c1c81830004008879701b60484136805705aa0b241038c1d0002006416a82cf036e067c5bd8c09018208b4832426d8cfe14ec33d85b881b719fc33d80db20f604840bc828504da31ac2ea8c2084db04840bc828501b6015c00082d5059219ec157826d0116081c192803d23150c962e8817a855f19fc16a82cf0cf616e42df8547044d09b602b8001008e09b41578c03037603045b942af80ae06a40d180c116e909b65cb81a31729036e06d812102f20a1463a85d51849036e090817901b6171c1428c6b024205e414280570372308a06dc51f0cfe19e42ce85c70b9e308a02bc12100ae05e433f867901b647ac61a40db8242015c61780db0ba230ca06dc51f0242015c617867f0cfa05042e38c370a761df42814057824205e404c80010cfe19f40a080db04da147c02b83ad067e272a02bc26d0a3e036c02b812102f202640008141055e197c0918c4e855f039433f867d095619e425a844318b210ac213833f0b0a2792136c0db00ae03940908179000212ac33c84b504da149422182af0ba2316421389e50b0a275a157cc5118de0eb421389d684db036c2888057006a04840bc83170132000433f867d0cf219ec0a0826d18a20eb44ee881b1032277c7e7857b0a061cbc2e385290b8231b435d8fd70a86303463886250f0d09b606d85d101b60484105c5d31839036e09081790cfe19e406d812ba3d6314a06dc05701ca04840bc83330132000433f867d0282036c76c812b0a4a09b421189cd103e082a136c67f0cf2167462f412b80ae039406d8ed9024205e4199809900020abc2848427139a0e4c1c88285064d036e02b812102f2036c095826d055e142428a8427050a31ac1938384855f00041d789d701da242a136c057025602641ec87010db61422095c65d0cbe31cc1ec8c7b000207f45d340db8242) (ReplayFast.packedGroup 6 0xdd602c865b053a3aac75685171fbe1c1c37d8d310196344a19fc0d7069e0064008807f0346035c18e8375067e0f161e28cbb06b232f21e2c36506a6332a19fc31d078a336465e8cdf19960d5419f43c5863a0f141a88367199a0f3666b8661199d0f1618e8cc9197e32ec1ad866119810dd60d180d7063a0f341e2876d02f6137c1b4835d06ea3a5c74586611d1905ee1b6817a878b035c3778f29078a42c4843808b0af20f24038881a879b035c0388826878b035c18e8327068605ec7528e8906c63a6419fc66119b5068e19f81a301a2035c413834f09ee13bc18e856700e6090c45643c385de055479f82d104dd0a1614290aa874f092c1778f748347068c19f88e109fa13dc2778501074e42ac37b87bd0746421c2f98579078621e48508767108d0f0e85586f70f7a0e8c2f982ed004200640088321003a096407b8443097642e446643a783460cfc47083a70c2e03ac43c43a781ca13f427b84ef0042006400885010642007422184bb119a03ac43c827502aa211c1ccd22521650cfe06b834f08020cfc3b68f29210e15e40d180cf0dde01b418f83cd0976210c6d08871070b3ca4843857924450cfe1f580d7091e137a194c76d09bd09b62f2820b8cee43320d1c3eb01ae068c245834b09bd06a611d8fa08347068c8e4841707d61a0427e84f709de008400c80110a02007443c80cf03522334260839d041615e42c68847040a1b7c000885d1e7a09b437690ac84db3c9c20984d511f5082e39090868353034406480cf07d6035c34084fd09ee13bc18e85010352082c423859f0b0e1d9c6618e8f1aa21ee41b183df0f221762105c4f709fa0fac06b831d1e82055488a885d0b7a47942bc85ad1d221e3c2ec8363198906a627784f7069e0c742b3882700e6155c0db8cc0834747241f580d7069e0bb427e84f709de0c74280826d03521db426f8879019e03448ae86f70f7a421c3b38579108e445436f8567104e217411c807281af082c19f80d70652068c470826d03521e3c1c2839911c2008400880f901da363a1ccc68109fa13bc18e80210032004400e83ff01a20324466859d20e6161476385511aba0f7c2ec43858652068c470820b05da008400c8011003a0e141ff88cd228642e21c2c1a30652238407683290346238406b833f041604a4338831d0042004485586ed0dee12543de88ed01f2421c20184cb1b2215e43ae8661074e0e5492e88d08453450c84341a38652068c47d80d7067e082c01080190022007411484bb119a0d0c3c7838507320044010801d0032233447d868109fa13bc068915b0b3a16142d48eec873341cc2a885850b5217621c2c497041508a610584970451068e105849703450cf61258e1683470ca411484a503460e344764229864208a20d1c32904160bb40108019002200740d183ff119a42e43dd86cf2156039422086171b4221e20d1c329067a105c19f82ed02521a0433884fd09de0c740fe81a3073a167485c85850f623af477184490eb90cf619484c3070a133c47d833d071b0c741909082870b0ca41058491067b132c4764329867e3c7419e832904161db43778f292162421c045857907fe0f2219ec0d7067a1db41a1c6ef1e5242c41d99086867b0cfc78e4329867e0cf426e84c306510cf606b820b0eda09b41c288c886530c7419084df09ba11f426284c91196420c46c40d781ae0cfc1058329070a1db478e834286530e34194833f067a23821c9c4bb0c090e3606b83ff04150ca619f83290703131c26e834ba44e1db219ec34b11910ca606b833f0686082a06bc33f04160bb418e83211d4a3a2406b83811d320e4432a8ea3089623b423884d111f6456c2d48e9e81af0cfc19480d7098e46fc26e4329867e082c1c2876d1e39035e18e833f1d1230bc75281290d0219c418984c11e7a130c26e876b0eda1bbc79490ab21620e8c843802d0a1e0ca4047857f07561d7406b85e5071a107c35c84070f9a1d8c19e86c4871b11442248ea30cae3a621c2c49706490d2e17689bd2172161424e872086870bb40108019002200741ff8f0711990cfe10582ed067e0d0c1a5838188fa125424b88ed11c2100c8ae80ed06fb1bc43aa842886970cfc23e834b064e0dca1a5c33f08fa0d2c1b9c76d06910d2e1f586ef2162022c79490870af20f2419f90ad06e50d0e105833f055e0fac1a181fd06961db479490870dde42c4045857907920dce24b88c8869711f41a441fd91c2234425d81fc86870abc19f847d07d60bb427e84f709de1404136876d069223441a1915c8693131c26d433f867e0d1e1f582ed0d0213f427780210032004400e83470b3a233415790b90b0a1eec75486cf024642aa1a3c4fd09ee13bc28081a311c242b41a1c6f70f7a421c3b385791756211a19fc3eb1e3e1db43778f29064a0c9c8589087011615e41e48329a15a2322193c2ed0dde3ca489290b0864b1bbc79490c12155084624684da8417230c108831d06420c9410584dd0986131426488bf2106231a105c21105da1db43778f2921560e8c07285f30882082a192c8c304220fac192876d098e0fb426d88bb0346123445e432587d60bb43778f292162421c04591250af20f2445d4229845210ea157c3af075a442a142cf55210d09b63778f292156109c1d14229887a084e2f980e521f5084623e82111176084c17689bd1185)) (q (ReplayFast.packedGroup 6 0xd44728417b863a1f04027408181023a641aa8ee081030d6c1a88ea680070d3c27b84ef063a05ec1e68567063a05ec1e683c50cb61954001869d068e07040ca838d06da02021a3c34702f60c742038ecd1d9638dc2f1853104fe14dc1c9440786ae3ab47558e330a6a178c298827f0727479c385436d8d3a0d1c0bd802100320db41ab8ead1d5637ac29a85e30052367c37c903b0c5618b422a827b022236ba1b6c3d904b20d1c18e817b004200447458ecd1d9637cc01585150bc6367c37f879b0c02105c07c4003863a05ec1e683c50caa196c0ca834700060d5c7668ecb0a2a178c1c98e3703820db46f94393863a3b2c2f18531023e1c1c6c38fe307b209641c985fc87b3008400880f680070c740bd83cd0caa196c1a38003004200640088e8b1d5a3aac1ec8deb087238cc3c5811f088e11546c08daf02220c1c7d180f687b30d1c18e817b079a1954756865b1d56178c1b6c36d07271a0435b436d8052367c28b825f0dfe1e6c2fe408182f6047c1a3831d01020d5c6c34347863a05ec1e6834f09fa13dc277836106da159c153829d0cb63a547498407083e0f641b483930b3a0d1c747441f89fa13dc18e838d233616e474844078bc606541b68361063a1214245878b1c5e07046f380290a2e367c12f9122879b38941b0837706da3a321e2c31d054d0f0e1a9835f19810da63078368862722e431e88a682f70c74189817b241a0f34670417b862605ec18e835306d60f34667434791a2161447b431382f613f4277831d0626111c1a38353090a0f641c9836911a2167447b858519a10da619091fa868f0c74189833519990c4e0bd831d078633346738515078a101c47688db08360da426383370d3a23b43e7834707d60c749068ce116fa2dfc18982a7053a3ecc35a8ce90ed61db445388ef0bc61dec3ae8f2905c215ac344436991e213f427b85b906d1101e27b83c3063a339c666817b09fa0c842038ce908e213442dc8ce50bc614d428a83130b521f442d3877a880f0f0c18e920d053a33821e2c4ef07860c749068ce109fa0c841c9843b094a12f42ce8ce3080e0f121e1c17b09fa13bc18e832106a60f0c1ec8393087612f42ce83c519a10f0e18e817b06a60dac6678cd306420f0c21d84a5080f0a7423843c382f610841e143d9a45a23b424088e0879b196c15343c59196161447743c3891e23820bdc34f197e0c7465d835f19820a9c655817b053a196c663844b091e0c7419088ad11da0904238884b09a21adc0c88400871b13441c6437b86d6333a1b4c5a919c90d1e18e8347197e33341a88cd8868f0c741a3835d06d23a2a1a3c31d1d320d5c75c43439f0a1f820d1c1a30fcd0cfe7e1876a83470a8c3f64137882e1ffc23e80111f7e040c25584ef06921dac3b68f270eae3ca47c287e1026e043c0d184c50806116c3108fa3067e202420987db068a05fc3eb8167220a48d219fc24b095613dc86583f900da1f5a191c24b0956006400886550cb60a4421c827484530c741909238834700b43fd40d78e56367a016c0d703460cfc016847d0452036c1fe8346855f485c7d140db82f60c740ca8e8906d63aec0e2804f063a3a241b58ebb08fa03fc32d829d1d7e3b0412f85e301b508a606b817b063a11f407f819506b20d4c1af8e9b038638c402c865b053a3a8475185e3032f3f7c13f870b0eca1b8a0bdc17b063a0f12016c33f01ae1a0418e837b005a0da4157835106ce065c1e6836706a2065427e84ef063a032c06283d9045207140df8d571a363b5c71c8031064607940f6859f1da10c8e18e87090a6e195c76a422986a20d9c1ec80c50196065418e8343006e146411481c3064508a61a8836706860f6411483c287b30c7473286611cb90f0e18e8e3b0cc238e21a1c31d1bd237d2114c35104510c8e6ab8d1b0106079c7e28d30845303140658195063a07243308d5909c2347a0cbc37b01ae00b41b38351055e0da419f8195063a333476281c503861f0471b8e5b029f032c0628d1909c23552016c37b067e068c06b831d005a053c75c835706aa336477081c50386013c71e8e67018a052c0cb8d5a829f068c06b831d029e032c0fe8cdb04520d5c3308cde8453068c18e86611d8507f61b79152829f068c06b80210032004400e814f064623341e485790451053e0d1833f01ae13f427b84ef063a14040fe814f0dee1ef484387730af20ecc4238d1706ae0d541028c89038a348a0a7c1a303fa0cfc27e84f709de140485590b301ca211c6d083c310f100b60ca80d7063a137c3b686ef1e520d0c85590b10746421c016808b0a2a15e41e481790e721b1c0a7804f1b4221b40aa884103da39649148355038a39a21bdc1a307b23a9418e8e891d32035c1bd80cb080d0dee0d183d91d4a0c747448e9901ae0dec203ccbd06c6198474d437b87b2068c727806f01ae101c74e841f06f61bca20fc1a307b2101c74e80d700de393c68881ed067e368420f84df0ee20dee3a0837a883f13f427b84ef0a02211c88a887886f7174c1bd440785da1a0427e84ef0af2167484383a50f761b3c3a384df22ba07f21ecc31d07b2101c74685d71c99101e1ec831d1d16198474b43d981ae0d741ec8cc9018a0f5c6a943d981ae0d6c1ae83d9198203141eb8d4e87b3035c0d1833f0cc20d6c1ae8195063a03fc65f8ea7038a070c3e08e331ca2) (ReplayFast.packedGroup 6 0x108401682df071604cc46a824b012a09cc177884c8843200c3f8841f85c242e209bc6ef0032008408882af100604dc3fa438d861e135418e8321071a18f4249822f092a11ec23e86b5021e035c1fe84df0eda1bbc0d182af855e3c6a203c7db005a21821eec32d0cae432a1e2c31d078a336c1aa83d986c632f21e8c6610cb242921e7c6b5213d0f1618e8e8903fa3aea1e0c7450ee10ede7e8876c87273da48ae438b805a3c6c075887c86eb0c3c11743718ee213621adc4d906a33da46d043479b7e36cc1ef8d36865319ec6ee41a183421ffa131c6211ad907161f783b68343071401681a111ed0716456802d11ee0f6430882df0042004407c84bd0f3a23ec151888f049644ac7228f391095068645682a30552223c43c818f849601fa0bac0c50729044e0b38274815312fc3ce407f8c2201361788272806f092c1849166803b11f425e84bb09560c7c09c84fd09de00b447b859d003a00b446a831d006e3b6c6cd80eb10fa013469780c3019e359c1eb8ef0809b3ad425584f70032022c1d782091de20f3c41580d11c8e3a0c0d08cf0806f007401688d509ee006401b808b07620ecc6c18ea501d6032443e86df1cae354c1048861031e083c71a4037832e00b409982df1165007601688d509fa13bc008801d0152168c42680952166345469786ef075a0ca2019c47d006e05d434084bf009a044c0e281e504c6109c3fa88e1117a232407583f710e217fc3cf86c70066100418e801900223b0c027835702aa01fc66f426383ca098c1b8837501da03ac45e88710bfe0fdc3cf8ea50d8e00cc0688def19920554038881e84c7008400880f90fea1fbc1a380ef0fc208a60aa8274838b12fc010801101f200740548351084e34540e280ed0ffe1fc411485e10af20fdc13143518fea238445e88c910860fdc859834f9ed2137a089c021002203e408941c58fde22ec04a883e8227360c18e8d8d006e12fc08984011b21044e1a888c307f622ea026c03702ea008400880f9038a044c0268d911b060c746c684bf069e0ebc67d80c307ae34ca1a7c3f511a10136010801101f205d40e28113069e0e241c58d971922360c015831d1b1a013428a8d41037635f2089c037097e11f41b8839301da0dd423e83eb09be1db437790b3069e1a0442180eb05e617842bc835b1212044a1c9c03706ea12fc1b8834f0d020fb426f8ea50eda109c08986ef0e6a36843cd85fe86eb03b4470437181da23220e2c03702ea12fc010801101f21fd43ff87f1045217842bc81c5084e0d6c1f68ea486b711f41f5826389be1db43a18efc838b1fc423e8bd517a6360c20d8263038a33ec1d784df0ed6131c3ae41c5819e0712131c39d0fe108a625f84ef0022007435782f30d220bc43eb80a90fc203bc6b88d9b03de33ea0bac021002203e423e8037063a05d411488030fea0d6c33885fb0bea12541a782630ff6408426087ff083613146c68bd309b61dac1ff875d07a23642114c021002203e411482af1b050d6e16188030fea17ec3f084990fda0bbc11787d710120d6617e924082eb008400880f9006e05d46c182af10061fd42fd87e104e6092c0d143478032004403f87d500e23322157c02d01da238a131c4c10ffe0ffc1fa8ea482eb008400880f908fa08a440187f50ce2109c20d8bd3098205d43ff84950ff6131426d876b0eda1d74794831d1b1a13f427b806d0fae0fd41ee8d911b3a0f041df8f490b7908a6010801101f200b44718427098223dc0ba83ff038b0fd46c841978dde0dca0bac31d1b1a035c1ab8351192203446c840379e7a30f400082c905a600840088037082e109c5eb827101f9053617e8cb0806f00dc0008c01029a125c0cb817504be21aa0bac31d189a30f41a8817501a9065e00082c905a609c20a6c00105920b4c0a6827110e105360008c010042004412c826301fa2f5a01bcc3d0002300401b831d189a13dc00c8321000610ec634900b08421cbc45e88e11f9a121c46d814d0452305c888873682f71f9c4048d4b0ff5053e184913a81ff053c45680ff116612fc44d83fb0fda12f4450817b114e131420184d70eda065c35a88b9073a40920cbc8ad029e03fc45984bf11360fec26284d70ed612f445084030fda04a4633839d0eb905ee0a788ad01fe22cc25f889b07f6129418e8321071a11c411488b90c42220c26483010d463eb426b414f915a03fc45984bd091a228207fc02d0fd9036e16f8f2281af231401687ee8103397c6eb81ef1a15016601688b280070204001834f09ee13bc07f80db029e0d641e280d70ace196c0ca81c30caa3a847188ea30bc601640cb414f878a036c07f808100060d3c27b84ef063a035c74485670cb607140e186551d2605ec7178e9504be09fc1fe8879055e223a06dc08100060d3c00c801106a60d941e280db00fd03fe1e2831d01fd035e18e80d71d1a0dc474440d786be0d6474d408180060d6c0a783c50102070c06b8e33038a05ec1a3819506ea3aba06bc14f078a0d6c0018081038a05ec0e18195063a0d4401b8e3d00b203fc14e865b1dce3b9406b8fde86db193c196414f863a000c745835b029e38dc0e1836c829f0c7474583931be60d6c0ca8003078a3ae472d80cb029e0ebc68c43c581a2000a1c9c31d1d160d6c00181c506db3b141b380d11d710d6e001834f0032004403f43479cce))))) (q (q (q (ReplayFast.packedGroup 6 0x2e340d8867f0cf6016c031806b177a313406a83df047a320483d81cc80b7012c5c6805582322fba025c00118020b5425882cf05a612d461581ab0096016c02f806100ba2ef41138c17189a2fbc147820f04fa0c84643847b08aa29aa025c001180230ac0d582c9059e12ac16984b50096015408e80fd0cb2197c1488271038611e45eb8443013104760008c0104be197c64240fd80aa012c0008c01185606ac16484ab05a612d432f8c8504e203f423c8bd7187a110c81c40fd80061964643867f05a612d40e18bfd20da305a066c0011802097c3298c8480ab31cc02580cd052e313461580550bae316a066cc73009600046008c2b03560b3c1698c870cca30f406680fd052604745fc8c4d0a9a40da08ec0011802096412e8bd7007610dc7f440fd987a00046008c2b03560b5433e82c90cf204845eb803b086e047412c861f01fa148406c8c7b04062fbc0f482810552285208ec001023a3002090c001180230ac0d5825d023b2fe408bd009189903366438001180230ac0d582c9059e0b4c60b81c9052209fc23c8bd704de09744cf4055800230040d580550df61e0c3808c3c80ab00046008d3b019a2e9a025c04b182e4024001814318d200046008c2b03560b2433f82d50cfa12c425a8c4d0686015408b84710a960d341468503038619b42908c7318f6080c61e81e917f2285c14d8a24822f31a4626834300aa00046008c2b03561d84643844b21ca273a02acc69023a2fba025cc69000230040258bef00aa31341a1811680ab000c5f7805504fa0b3c169816d051e19fc33e81210a920c7c14e8041110a140a18fcc6902ef31cc3018c3c82432fbc0b68c690002300461581ab096212d46438475089e1eb40e48414809730ac02587070e161bec3b28121065e321c29b827f0cd6000460087ad088e18c427186d901962e9a090cc4d063e05dc64083df02410d0e1a98c3c864300044c98a65053a3f9a18fc16d18d212c416782d3096a0a44238901302462f5a0bbc16d1929012e0008c010356012c62685390e9a04860628bbc8097000460081ab065e321c29b827f024205dc0258c80847b0b3c169862105223f2a0d0c0ed025d05ee16882c704dd0306001809d241502660608098826f04dc4f1848713c104de246848313cd00866e7802081ff000c291907481af000c32390c8805b00b406b8d21075a344a06bc3b107663a62016cee31a4e0ebc7544021964a120c595401d891a290a00dc5891249006684f865d0321004631090a68007035c26081a10006131c00e847d092e124c00d80bb06163df4010802d09b61dac3b68f270dde0064459860f002100660d084c10006131c00e847d092e124c00d80bb01ae0c2c7be802109b61db4377801906423c6c07284430c2e183c1c5402181ae1fb440487ef0fae0bf41f884df0ed61ddc79386d102f645d411e900d0fa9006e260801d092e11f40d08003004211943f787c907e2006a010c01d08fa0684263875b0041007600c84c10642007421e40218342130400c8003098e0c8420383690c1e11f4249844309b603943b686ef1e36004200cc4c10006068425e81370032127407f4019898212f400181a10976129426380d70042006423e84970926136c211876b0eda3c9c377840701760c2c09d822b045a04440bf81d7063e0ab41a144ef85be0e4a26bc30309ad130600181a10982228445c848d0992136c3b5876d1e4e1bbc85a885709de20ec22d87ec89df035c273c1d709c30c2c6a244c1834212744738809098212340cb8f1a89af16ac7774011805a00840088321114e22e44598679097a110c07280f71a963ccc896888305d2215c1a2883a898303b4473449f81960f1a24ec3f50b52453a203c407026d122e1fa84dc880f104c2034481899242d2226c303089911ce0728f3288df2fec0d581992295119e181871e88cb202420987da88b70ba48ae444983de079c735431f863e1324416442d8d921a22189c2d5062510ae20180ef0f6d109e05d90f888470fb41f888ba88430c047d743c5869e3682191ccc90646335a1c6c1e921190d0e3f6883b2166226a194c24106390c8e1aa8cec863f203440d8e0d10550c7691f84de8627000410142afa03a405a144c0e5011604ba117c2f11f81068e17481ed026505d6174904e826f23fc01688088007000c0d040d78342000c8ad40598b12412a019c3fb1f5d00760108011064245646e580f680070c3c26a869d063a0c84001801d114e0c4c117847b0d6a043c02c81a2803b000c194830f09aa008400c80110fda016435a9163097e12f414488831136228407c813b020a0fec07680c91ad1000e00e8003071a0c3c26a84fd09ee0c740108019006616f419690cb0d6a18fc32a811102760314064839501ad00ce0018329061e13dc0108019002202ec703828902221ad406b8f1f0eda1bbc794803309760ffc07c82af219e200c3fa8323068500ce260842107163c6c30b8c9a803b0f441c68329061e135418e80210032007435a84bd0512126409d80c902e900761e8838d06520c3c26a867b00660fd400e4033865211f41a4876d1e521bbc26a867b055e200c3fa82e105461a1c7c287e70be600cc3f08137006d007623e83490eda3ca418f84bb085a125c21080d7003a04dc09d80c9018a0f1209bc65d00320084088831f0dde3ca409b81390976) (q (ReplayFast.packedGroup 6 0xf043b5876d1e4e10e443984c5060e0ff443f808123ca0bd21fec143028e3e2431082908783104425c843910e50e1e167838707820aa443d43c1855221bc0a98873054610e44314387859e23cc43a91c911b90d9617d9240859f0b3c11d81ef0fb10b3e16782a90fb90b3e4008143028e0a8c20387e305860a440a786210c8a201437a87f68507198484a427d8cb64252135c6ef1b4107be0a18145061612c20f4c4c90d49052e33981d50b560a0a040c67b061e3d2a022c43708ca21ba00bd2070286051400b82cf018a089c115830d23c1005e84a8565002e198432a92070286034404080451c460fd415188a88103425400b86550aca196c90380d1018a13fc27c8143028a051c0a08cef0522485c18485bb01020fcc1fa88c0810305040278e6d1cde097c2304045828220d4442888b07fa123c0a54017a12a481c0ca8143028a05040628045002e0b3c1138cef242e104200bc195212a481c02280c501a213fc2788143001e007c0a38141002e167c2d084bf0d2608bc16182d9082203dc148863f0c8a00942f7844e802f065484a9207008a03440658143001e007c0a081e90cb209ac1b2841104ea428c07c84930792005c1c381ef04fa36a4040803908aa22221b2d0950cb2050c0a3916e84d7050c0a3814110720f041548291242e20ca0f4c195212a481c2b28045018a0344065866703d20a7441e41e9a40e06540a38141079209ac0f481ef2146178420882d9225e44a4012825f089d09ae73f8ddf1caa39ac73b83650dad011606280d1019613fc2788143028a051c0a0865f0ca20114203861104d60b0c2cf822705220f2416783c103de35dc6ef8e551cd639dc1b286e8878320e41518834808b17cc0a18147214a463c16780450cf20f041618291082310b420884f4878313fc27c918f0b76007c00780f7028a051c0a082d7060e10544318853112616ac260404589fe13e48c785bb059e13c42cf82f5008a20c41e0884e808b05140a3804508220b5c183886309eb0aa444044e384823a0a167c2cf1062090442a42cf846e08ec41c427d84fa0b3a110c143028208846f243c1878216ac743865b1d0913066f0825d1af112d635285c709b90f060a18141078107be2c3858911a507a60f481ef03da378a0f4cd0303d2343a258c0bb044d12ae8db908688f3166c179920e88cb03ac3f944618b5221fa00bc143002e007c0a3916f0221113e4338f2310fd112e1f98f9e887b47943e144398286051c183810f0c8a0a6221bc0ed01de1f72218c2431e4510b62088862884b183c796442389a2475220ac40708230a7c1518866880f003c00f8147028209c4137861701f10f9e1f78e1287bf05fc7d143db87b6324c08f8d6887b7045408c8c8c87af08b408b822687ab0f0c65d43c1839211bc40540fd84960d1433e8001062603f413843b38ce21d3a1d8c33507cd0eb60ef857687170f440e74369890e136a1a9c411021211d21a1c2e11e1e0c42190c1d706410cbe0eb8f7d0643089c7a480ff04010c7e3778f2923950b4e1e083b48503128422c41fb83f207ec16b427d850209f471542cf9b5609fc6d2429787de1092147c693094a1a547a5811c81b313cc12584f509d20362146d209079108f6782827f1c81000e00191d0842b000c868420f800644320f3c00321c1073600186088387000c8be40978006025a0d8c0032309063600190c882ef000c309416d800610c20afc00321dd054600191188243000c324411d8006410208bc00320e903f6001909c81b3000c0c640d5800618e2066c003204d031e0018f728133000c7f0406580063f5a031c0030a05008e001802280c301846af83d71d9101861ea83db1aa9017e021843880bb1324216405b80b6161c2c28a0880b72b542c48a1080ab146c2cf4045800201145f88b9703de308a014c4610051012e2a081c322650116000804b008a2ffa025c1e903ce2e82022c1ed172501062d6877e8053012c5c6805b18e601040148c4d065e0152014c001180214340d8802906c63fb4092878318d21bec02e40418002300402d8c730a1a0114020804b171a06c4643852d00be402462683631fda046408f878117de2f5c7e680d920d241da02fc05b190e31cc0008c0100962e340d88c17039a08f41b78c3c80b7012c5c680c700b61964643405b8006011402080011802012c5c681b1005219fc16984b50cbe32146cf86f90b8214c460b81430a822ff439b4045808a045c00180450286012c0008c010cfe0b5433e82c905a6016c63985410a06147428d8ddb190a035463d8c2b0406097c0f48a0680bb03340a8405b8a5e0004600850d00962e341b181b100523fb4092811f0f061e046348bd70df63f346cf9077190a111c21b8498808b09ec0008c0100962e340d88029059e0b4c60b8291051e0cbc02e4041800230040258b8d036200a416782d3008209ec022805b182e0a3c035805d989a1e1c38386fb1b3e04946428c690ca203348d58c7280b712c4167806521e5011616782d3052201a4149404180962e34020806900a901060018045002e19fc25b84b10956305c02d8c8700ba3134035815f0bda2fbc634804104fa05da02ecc170a72016c64380011802012c5c681b1005219f433d812518d2194c6428d9f0df217043468cf717de018c2348bbd0c9a08542a18c8080b7305c0008c010096) (ReplayFast.packedGroup 6 0x4ae095902e89ff07cc47a88ab097a1e7443b916305362232248d1a3024111d60f988f508471ad41ba43e9848208ec121884910b63d8c4124387a196102426a8e07092211d20f9c1f30b4a11041c384cb11d60fa4446810f006e108c43b91c911bd0fa615188aa870f22ac220867102520c6c18b83190ebe0e1c3a886cd119e15e42c383e110920fac5d541f3a196188431e88eb09960fa40f985ad0206216c05d8e0687d31104338812906360c5c18c84cb0ebe07cc36683e883e71104338812906360c5c18c81f289fb0ffc7de449b89a600cc09d44418ffa110424387f90936201c31e90cb0b4a13d61fa84f4887712f421d44fb891a227a141c2830ed90b4e18a831907f60b4c85744f987fe12cc1e344f59e3e1d2427a449188f6124421744f7861e192c89344f5862e0c6426383e08783102430783c0893710943f5444188820fd43fe444188821fe43f587fd09be1ff43b58f7109ea02ac87c849a89eb0c5c18c84c707c50ee618a8319077247c2278c0b70166005a220c7eb09e204143f281030ffa10944038037088110961fa842489e31ff4262831706361164365876f09b50fa60818e0701560fa222bc31b063219cc266875c83ef0c6c18b831909960f840fb845689a33e4485544c1a2260f8221dc60f0875109626783170632109225ad03d0c0112ae3ae86ed22b90e1e18d8319070d126e15187e486fb0c5418d80ed06fa457a23cc24b2251088611085f3217612cc2bc81b91f790ee63dc8745077111962f986890af242ea220c2a90fbd10968d885a90e950f0e03e91de870f16143a843578b0a421a1a7c2f10c223fca16ac5f31e52447a0d2cced034a390a167c2cf1d620d5c76b42cf86de0d8c74b404d84960132141c31906361d3a13ec2ed1eed088625d90fb074603943dd913f1f0507362468f850f6e1eec24d87470421070e69283c2836315740aa8f2505aa36640ed860b003d0636246834e82ef32e40d28e2c82a7048c64541518e521d1c3918f2705fa132425a8342828f02ec1154145a1fe1e3a0a1c585068502f60df8152801f003c05e4141801e109206cc00f01b1030600780c081af003c06b4003801e000a098c00f0399048600781c2812f003c04b411d801e06c207bc00f031903560078176819b003c0a840c7801e0482031c00f0239011600780d48067003c0664023801e031a00fc00f00c5005e011800f801e050c0a380170522007a00bc307003d003e0a1800f028211bc32a800f0286050400b819f0356374a00fc00f055a0a9444040178442003e0198131002e003c0a2801f0282119479f820101ee0bcc1678045028247e46be40458262051400b84651e7e050410082f3059e003c00f80f700660a0c13e8441008a0e1c6bd88af0bf62272232c1310286050484840338262005c0f2803288c318f486541ef86063cba098c81508ca20a4411846103de203c3e982fb098e04c2232c815028a19e4154881105e242f4151881288c30904019445f8b0e0fd479544558c1e4602017c0830a2600ba157d017055e3bac1b78cde889f0be492044398332390a197c2ef1c4d0a2e25f846a817f058410740bd817e02f401181c323e90a1e0e7803d0391094e145828705ad088e333829d0cd907fe2049046801b0034004811082a700f44da40fd860a075c1138f7d01fa169467790f902a6062c0ff890712220bf44878eee83ff07fc4d089ab13520bf42438eee83ff0aa4227418b935e24544f7844913d5054e87c8305207e075c113818b04a60cbc0ff82d71efa03f42128cef1c0e054c4d6891313da11244f4415388aa10e416c82a9135626a41fa8f1f098e054c7bb876d137a269c2bc91e5134a05dc111919c88ab2684483844f938a270c224c4c7090e10de1fa835a87fb12ec88791e283ff0c1481f81d7044e02940458f7d01fa1094677843703fe10dc224858507f9112621b910b08730aa44814437938e26fc483858522150cbe182867d0cf63df433f81d7044e3d5c0324253860a0b141288253018e0cba212c30503ae089c0c5867905e610948e180c6884b0bcc33c830503ae3e9419740fd85de03f220ac2df1f6d1046268863d0d6a0c3434a43fd855226921e1c4491a1907ee184918282f300040fd405f8002017a01ac03502f10d9e1b083c283fb0d9c0fe42cb8596117a1a9c001228d0c4e25e8424859b134c1a942c9897e18620afc2cd02bd0ade164831282e3164c862413f827e05c2122c2b7048906c618281b085ab146c89b415f85aa057a1e0c49308750bde35a82be83ff0aa44d6408185e6166c7044033882a05140a08033241e3c9417983c102820814045920f0fd20bcc45790b10dee1ef40a28f25059e0e8c2f991c9113a47943b688a9001e007c07b84b91146124c220403383de10540a28141006602041618201019608ec1219207101d02060a28147010219e48f6408188220bbc1e040338af207bc20a8437011600cc457910b0fd100ce0ff8145028e19e423c82d7112e0bdc04088a907fa00cc45a44378af210540a2814104020bcc17788af0fd212ac433442d861a0b5a20ac01710160ab441c441189fe13c40a281410402424c907402f805e3f147e4440785be43d21fec8550b5622d2167c2cf10cd04c6176831121ea1de47db813101ca17cc23e844110390f0615482cf859e050443a887b0822))) (q (q (ReplayFast.packedGroup 6 0x3c9c3778f29082625940949087074642ac6d0875d0b161794073820a8837113459a43b588fa0e7426384d30c7a11842d290af0ed61db47b88f2907c20ccc2388409164e0d5c4ae4127873a131c269844709b21dac7938f71024e0ed420484930952259420b839d083512a618185b30d4e0f843108f7e8837131c1ad812909b21db479486ef0ed63c9c2098b350ce242ac92290871bf2039c2f2850f04150ed609384c7076713643b686ef0ed63c9c209854c824f131c26c876b1ee20e74269863d08c2046c0c985a50ad60f8405583331c0e040c09382b388124172093c4d90eda3ca43a1812712c6257485c858505661a0c1da841b0765049e26c876f0dd61db4794835b06ae2afc5938af101da049c152806f1ea6271a253d22f12c511ee85f90b322ba28a21b8c30f0142026c061849a8237134c34c90f90b4a163202bc05714e611342118b2080af108c02b8a7d0b7e16a4210811b14c5015e2118057089a259202bc4230b7e16b408d805702ea1134518411b898e043c87c80ab019203142b58db919ba1b3408d837080af0bcc21185bf0b2e0afc02b848d027b11345944057884616b417982bf098e04a426c835b0ed61db4377874300ae113429540578d02103c308822f214614fc25384a90af23bf47d48031011619047b8839d098e0794269856b07c202ac199805708f6125408484010a5231547798ef502c21d742f1804f083604f22cbc4c7215e1dac3b68f270dde104c6d08ac115e610ec59481a101160a9428e89c88957162c255458d815615aa2bbc06d169915be2078615003d15a685f8132870f043c3258386836f16a4210419f85da26f20bbc177036e067a0dac1b51bc906ee2b485bc8233046466c41ad837606b470a456b898e384a2b4c1db0f41158628d91c081c71294808409985a2038c04c442fa05e10ba21cc9f11c2e2452217c42f0b79069e21c81a70366374a0ccc04f0366066471f4439887238520a9cd75024a054a2acc15521da3cfa0cfc19f19510806103852304011096263842485cb0b9c17289628a9b2ca44b290ad16690d2e1a582108a93184403f91a31f7d14fe28290a28a7b03940bd4539881211c403590068a6b1274548453381da2d0a298c1630c2a158487843e3898e0e741f683e28a5f3d9c78f443b8926102421d452d892647dc28fc4930c82147a295cb29158246f44b242998c960a6227dc63d053111de16d8318885f076c103442d8cf6075c216429988ee432c2178e06808f011c1258298834b13ec0d243d98c220642132c00104c907f666d81fd07b23a22294c10d006602640444323891e123459d41cd85460aa455940ef81de0732167c2cf0645147e204813122fd14760aa8f3f040a1a2c8764519891a2d4228bc2a305522ab2289c2f3057d0c5e18b82268a231834031450b80c61ab2284c6b50c1a0cb4852863501ed141e2d6821a8a0b165c2c8801e8a07184432145018a961932078c667044603c433644a3894612aa27fc4dd1ece1dca27dc1bd232d13d61518a1c89a30bf417c8b0483e7031c852413f83e604fa003c1f3000d12ae0f98762894707cc360447583e61af2232c1f30ef5117e0ec812088af16c434f853507c1110687e8345022110fe175845e884b0b9c4de43b988ca1a1a1dbc0e521850c7e17e823b1e4242d218dc1d70be233bc2d280ab07cd0c5e06f831682a308ec0a881a8863308ec17d8fb8862f01a4088431587da0b4e2d9914e857b0bb413e92150b92453a141c3f50831068e37687b10346421a0b9c15102e507de1db90ae80cf152403341f3877211040f9812906360c6418a84c7062e0a0c47e86710eba37e43b5847d215e07dc46b4283862e183c0f983150772131c22088b705be0a0c1fa82d3057a3ee446b82410322214218bc315077222dc18f88e4862b0c54212867105050c5618a83170d6a42941ba863b00ce3a5a212c8b10546224431f90cb0b4a13d40f941f788820bb433881f302520c6c18c875d03ee1bb43b587b101ca42c426e83a30d12022c1f585f30af210fa141c44103e604a426382831e3d0b4e1dc81f305a616242bc885105e61afa1f4c61723010ee60f984c908820c6c18c90250eda137433981291bf20ee437b83e909f612e46d0848f114a21a444a861723020fb444c43e9884a07ca1dcc44103e604a418d83190ce6132425140679ef23eac0338e0686fb190431b801e863f07cc220848d06f907ce0f988f9063e237c2678474863f22ac0f988f907d223d422083b9119e12ec16f812909561c8c3928457063e23aa255c1f311f222ac1f488f5055221dc30b8173054612ac44682ad1092092c412823504f2216c7f5800f19de077409043e98772233c45581f311f20bf41f4860f0322490c42443e98e463c9c0f988f9236222aa1dcc8ab08820b7c0f988f905fa0aa443b83b911ea19e41f48311248608ec151884910b60d1444643e983e623e44558441077223d416f81290e461c9422b86ef11d63ccc0728312877307cc47c88ab05fa0aa443b858507720d0c04583e8895722ac154887705462234156824b104a185c72244759156110416f81f311f219cc094831b063212aa0fbc44102520c6c18c84d083e722ac0f988f50d6a11d4467832d0b4a42941f781f688eb07cc47a9163111a12fc3ce829b10ed07de23a88eb0c4213fc46f848303ed) (ReplayFast.packedGroup 6 0x441c8d18045024235b215dc01d0992104424384db0eda1dac7b88f2707f60aea208c4c912be0fec857844d03ee1db453b8a2b1e520c2c05d83571efa2cb42d2814108422bb21bcd17908810aee339839d0b523d3474083e108a20aec3a7432580ee034a135c2a908ad015e2ab807106f1007600e805704d602ec87c8425003a02ec87c826b00ae0c9421d841108e910ee05d90f90876163417c8aff050628622c6c2df098e0fd47dc82410546286221dc30b017645a4086810921f2075c01190811e7e17b422b4325893a09ae00e805712b60c942088b21061602ec87c916902120434135843b09fd0c9602b895b163e0fd41c08b1909260c9229fcda1156d13fe4ad8b21144e2c64264858a88eb0a8c58044258546253a135cae9060213240eb8f7d004642042d28f3f0d4a2adc13587c287ef0f7c4c442d39ece01b2159c5890482163202bc3fb00ae007405d90f90566108c169892705460cfc26384ff00b2255219fca21098e1eaa169c0bb1c0e043487c830b03ae0dc48408f3f0546131c857876d0dde3ca41698da10b5d0b4e20f8ab08567007402b8423098e42bc3b68f29056602ec703810d21f20c2c0eb837121023cfc169829f062724f41ab8abe85a72bc42128aa4831b056c0e8405787f6007402b82d3017643e4189833f0876063219fc5eb067e255c2278982867f42cc1cc86ef16161c942d34313817643e426482fd09ba1db43bb86ef0da211d418982a32486246a189d15f1e3642cc07282a30626286a169c30b017645a4086810921f2075c7be80232102169479f83f7017643e40eb830b22d20424086802321023cfc2f3405787f600742e6805712ca28c4169858903ee025429f86f280af00742e680bb21f2132426e876d0dde0cfc02b45cd861602ec8b4810d021243e40eb8f7d004642042d28f3f07f643e42e68965158217b66d080498dde01220c6c2a30a06063458145eb8546288a23ac4c9229e13742d2876d09c21bbc16882c705520a8c23a84ff2166255223ac91b1442385c50143f7a29e0fac1fb80d300fa11d22f3c2a312ae2acc1a8c4c706a242ba2f2c07d01a517463b684f88b9b132421084dd12960d4455245c78546246a2c6c2dd1e860ae42c645c585fa490a2e1c3df234d170679f89b88b7705fc03e91cc8b63246c3b989548b5f107c4aa45a785f2490a169c2d312c9168e8598a3122be290a2d0cda1216628422cecda12166284a2cbc7470e3510fe2d68237087d08ce17f816f0465163685980951f15072e03c81ca8b1708447b4845a8aff16ac18183f51f5d15ae52b8da11261153609f82168a7f1d146b243c5878a297a29ac54721ed14ae30e80f52321144603c80d28a07255c8598a2289f3131c85744ab897613e214cc3ed0ad5099e087829884cb099c13244a98d6a1442141c4c7050510ae16e8f3885cb120c21542db85b60b92251c1d719dd0f7e18283de81b30c1406c40358a2a00d2147c6b5051d11d615482a3154d115e1518aa8862b0b7c264831e803b0fd400e42d3a16628c2049c49d14c1023e85890870126023c2bf858b094509b64c189151252255c4a4911f02aa092c177915483ff2454494850312ad067e0aa8fa3030e06ea058d0b31b42281202bd22b129500761698057003a02c40cf82a90546295c23c8a66833f131c0cf84dd0ed61ddc79386d108260ed451e419f898e13743b5876d1e4e104c15682a9169a277c56b815523ca25ca058c01d05a6015c0588a8f0546299c1c38a8901de11e452b40b1803a0b4c02b84c709ba1ddc36881a9033e25c200ec05705a6111c058826d003a131c857876d1e5207fc49b8773122d07fe26390af0eda3ca4377876b1ee23c9c1ce90b31e36457c50089ff105e039c8a79205204a115c8f885af0bce1ae4255401d85f6249c26383151f7208d449482a3003a124c0ff8a2284db02c423a826d127212a490282a9060e043c3108d6d125509b626390af0eda3ca4377876b073a111c0948f1b22be3684073826d14be0a8c23c8a6e88eb131c1ce8315215e1dac3b68f29055a0aa423a8983122a25248f89103223d11d61548f290dde111c0948f1b22be039c151847504db19c48f8911f0eba162c136447595ca11e4585411b84760c42058c4c7073a42bc3b5876d0eee3dc43778f290da2046c23085a507c215ac029852b09523c6c90880e901ce023c05886e708ea0d5c42f452b833e13be0d484d985462552254c2a31259007600e8a4309de13621dac2fb09510b4e2118057076a14d429482d312e514a616f84c70631143e1518479125912a611a9174876b108c1da8056824f049c23dd15f1b4229621dac4c7215e1db4377876b1e4e0ed409e8f1b22be0394189841ba3622a621dac4c7062a0aa40cf8949076711e4105c2a312ad067e16f8318827b46c449c4127855224aa02bc057098e067c093813d163e1064513413d898e134c22382b3027a105c204849304160e744b18b35145e42cc3768f271ee212a209ec4c7027a12341d942b3873a131c269863d08c21694857876b0eda3dc437783e106660acc263847b12c60a0c48e419f898e29cc53d819f125d049e02b812712b62c7c1da847d091a2c64192cf1f064a1db21dacb1f098e13641ad876d156e1bbc85590ad01ca2c64249902a824f111c093848d076a106c105c671073a131c857876b0eda)) (q (ReplayFast.packedGroup 6 0x12e43b58f271a961ddc368876d1e521bbc24380c700020a6457440c792e22c7c8af8da11e360bf492182ad16822b540728a3b018e2772000cf290dde1204036829912b6049c5398a2704960d14177800102c50afe5a28b1b05fa0aa40a8924115a22a2c51b80cd03410a6617e817323e21724777428994760ed4547426d85522b420e3c2a9127d06861518afa833f077400b41278a7e256a08dc6ed0eae429a058c5ad04650166177830704963c4c8d182712212441c132804508ad004608d81270d6a01640588011003a06848b1832d0b4a067c24383fb0b120ca20d0d1630b8d016609380b10022046c00e86b522c6016425c876d0dde42cc6d0915f0546280c3b48a1a80b3016427a41278162004408d801d024e0684262848709b61db479482a30b6218fc86585a509b61db47948927054616c43b58f7107f60a644de8319055a02ac49b91dd12250686491897b0ee61eec3a384f8824f02c4008811b003a049c25c876d0dde249c15190b31e520fb40d081c7067e169c0a7817f084a0ab44c741a1898a0c62093c4f90eda1bbc79490b3083e291a058c01d0236004405881a1098a121c26d876d0dde1ad4289826d061e1424147812684db131415483fb06320a8c16f830f22c60a3c49d41f7861e0c5c70341a1861e458c1478516833f0a8c4a840b18022046c33d801d0162131424384db0eda1bbc13681f705de067c0eb90bd09b2075c908808b05460ab42e0419f85de131424384db0eee1b4418781a1126e0ab427789130c7e067c86541a1898a121c26d876d0ea61bbc3b582df03423c6c07283fb055a0c644ce80c7152d07de262848709b61dac3b686ef1ee207dc1fd82ad05120afc18d8912857f36844d682b58176128a144c289126e11dc4a3428985be0c641e2426d898a11320ffc2ef217907de0fb82a9128d07de3b686ef1b420a8c55840c78c2e08a2058c67b061e02c40eb80bb1c0e089c03484410ba21bbc794841f03fd02c626390af07f61db479482b5083e14a44bd408f808e4792008c0c70236007405881f7098a121c26d876d0dde1dac3ab808f05e209b485991631296041435a82bf214a00444ae426d811e0bc4262848709b61db43a986ef0ed624740d082f71451023e262848709b61db479486ef011e42cc3b98962811f131424384db0eda3ca4377876b0eae3dc441b891d145e04a43389087215642c419383ab01ce37e4202826d011e130422e408f86760ce4047426d8206114c70380ab07c507de515805912bd02c6063811b003a09b40fb84c5090e136c3b686ef016224f48b1826f853e252a136c26d098a121c26d876d0dde3ca405884a684db257c51583991659071e2d08da100b6421a063c0c704da046c00e830f051e09bc262848709b61dac3b68f711e520c4c0828289061e19ec0e381d701760de20e3c30f051e0bbc0c9840302aa071a147c2ef0cf61ad430890a30c1a1644147440384de131424384db0eda3ca418982a5138e0d5c483431392960d5c57842899c0e02ac06483f51b6e0a642d283dc84df257c1898b2c838f44840e3426d818e046c00e81f7098a121c26d876b0eda1d5c3778f2904de041413686b50a2642943108f3b053e2ae2137caa51b42252a063c28902360074201811b069e121c26284db0eda3ca43b5824b05de19ec85e804703b2031c13789630b0a4554341426f8ea61bbc0d08163164d031e12580c704dd058e79486ef218d011e0aa8046818f03d4079812109e2381a023c67b05de42f40ec8309049644240b18161018e048486580471c0d100e4af8313069e2cb21a8c1871f450c4e1fd835707021eec59186cf0e8e42ac26f80e508fa40aa15ac93306ae2a72144c11b0512131424384db0eda1bbc794916304d90a2600e81f684db0c4c6d091db12c50686094840322ba068407682b483ef13e43b686ef03ed07fe4bd8da115b907de4af8da11575046e21481f7003a046c0ff818b09721db437782a30a0507fe00e81f70852046c0ff84c5090e136c3b687771e521b4413689290ee60ed44c189390cf20a2412582f1217a077415689150c2212447f5428985522522136c42903ee007408d81ff098a121c26d876d0dde16742d18f1b01ca01340fb84c5090e136c3b686ef085242cc794841f149d07fe4be80591491046e08d81cd03161314243820b03fe136c3b686ef055a0a8c3088289137507fe26d876d055a0a8c21d8b0a83170a8c582411b8236062c2628487049609ec0f282ad04da07fc26d876d0dde117a136c4db055a1db4794825903ca09b426d876d0dde0bbc78d80e504de055421c418b92fa062c2088b5883170fb4125838116a2185c72282ad13d5046e1a8811b098a121c26d876d0dde16bc05d84a3055a062a2d7ca611b4224e21a8cadf06a225f208dc2fb0b5e131424384db0eee1b44154894905be046a2d7c2a915bd169e20f89fe8b1b0b44163827288bf3c6c072818e88af117c195444d85c226f221dcf2905c2447c34485f30af242849118904885312740fb44259e52107a1d4d0bd0ae23cc487642b588520ad41d4404d8c3601321adc207040a0b440ec81570577048414941f7803a0aec1588965165e12e424383fb03ee1db41ad8a310dde3ca45608357166a10443088af305120a944e4428982aa15641448274882319e41778307049642f488481d90c22) (ReplayFast.packedGroup 6 0x48c0928c8e8313364c08f8ce482970324703414180360f3c016c141003600b420889b6828300b400d8611045239142ac824d014203e43b4919f0c3614747228023049e01d428281891ea5036e1448a7904722712016c01b005a036c55e80bb0282052a06dc02d19fe006c05d8140805b00b406d814b1579036e0168cfe811b1ad41798679061e135485284a90b22076c12b80c3040d00b6016808d14f22af458e896101d604a42d583030ce6484c3768f271ee2133c1ce83ef07ce0f84353875d0156114487c8b2a811b00b4046823b0552036c4a241638b7e0afa016c02d22c62cca016d163005902361548a5c80df03041e4402d85522b8a00dc01b145a058c00d825b16662584174802d011a2bbc18484bf00de0f04592915d22c246ea037cb33097e16a490d85950b1e2bbc18580bb12c22cac0828629230e1f0c3e286110dde1bac22d8b25136e071c7ac85b9222e045c1eb853b05a219a40e7807f08fa01bc8b941c7897e08bc5778b2b020a0c2c05d81c70026003486e8111041e03cc03f41c78276371c25686571b950236016801b02c625841788679217a077c0e28b1d097e0cec90d402d8036058c12d896105d204a45998a79046e075418185ab02ea2c7425f921b0af2133c0e38aef005a1c443c68fd503e20244046846703de42d43df85db0492091c3e383d30a1a1c642b6854c838f486c2bc8b3314f20c0c0ea82f10cf2092c183861122da071c388425b84b6025c184425b803625840b18a7902ea02a458e416380362af40a5801b157a096c0b18b1d012e0eac16e42e3892e12aa12dc01b157a052c00d9163166629e42d485bf22c62ccc2678abd12c203ac094823705c635e407d860f1d0a096c23343098036058c58e41c78ce63c9c38b82c1038e1a8216ec2ab1389058e0e2896082970a7c57740e19eb21382016c4cf0b6619cc793871720a20b0200dc02d0652038400d802d1472446c04b8a4d1e460eac18440e1805a446c4fe823b029600b40708a1f003628e4054829b141d038601689fd0476446c070814b9e462932070c2a9069e283a016d11b063e00b41518338805b038418f801b012e00b2070c31f2236006c070802d097e435412082dd2486486c39187250e4e15e438b814b0dde1e448af832b07523ce458485ad0bba08cc1f583f313de0f0c59f414b8482260449a814b12a503860b184bf0f3a03821b5c3ff0bc903860b184bf09aa090433c86b50846000c852832d223a03ec2a18063205e0e7c23680e10ca6381c062815282c7058c18fc01b06d612fc18f830706f20bc4125921b1fa60cee2ca833a875702ec0bf8cef23ba051c0ef8f5c863f006c1b584bf22c60c1c120911b0cf20cac17d92430e461c9438b86ef0e26141c05590f9063e0de48af82f10496486c2bc83a90c3645b21d4cf3916a90de68b182dc86d7446c8b18f3916950cfe1f983b0863f260418f84cd12f10cee308824b008a170a18fc981063e24d204bc30d0d6a447419d8097058a0cfc07b83ad003d0cfe35a86071f610cee27985b70a150ce679c8b0885bb0aa416e8f3915c50cae16e8f391541058e00d802d85462bf200dc01b0552283c194861105e20e9433c824b217a063c1d4830708f2468c0b1846b214629147df8a41094a04ec19584830186032432b802c86530a8c50f401b80360ca40e282a312a50ca61a781c50552251200dc2b300362602193c2d10637093c1eb43138d1645aa184c2430482263200dc01b124a090480042bf8b5608ec74342b5861247a214cc3091f4635b429a86b28513090c11d899a84db3adc780836b1e11084e0aa8f3f0ab2084c0bd41c58b1202548598d3d0389086687c810f043109ae85483cd07a9049e2a290090455013602d824505e200040088127098a013408286b505ee429431084b90ed61d5c79d82a316310136093805b048a0bc4026800100222ba44a782df09721db4377915d05ee2be2122c1270022091413582a3163d09ae25c876d1e521bbc02d80110546256c8589087011615e414c9115054a26fa122c011009a049c25c876d1e521bbc02d8aff15d2253c88f8f1b0be603941568275136605543b38a18824f0134008801d024d016e0268011003a016c122826b156d091622482a912b5071e310824480b709b458d404d8002458c000867b0022007402684b90eda1ddc79486d100b625c44ad81c700da06a448f83451261016e00e80110002013425c87770da2016c15a8b1f055a277431f826307be0a2215ac76d1e52023c14c876d1e521ddc368876703520ab431f83f713f10a660368a2680b700740088001009a12e43b686ef1b421ddc3688f29156e2b548f8805b03520ab42b582b5134901365a2804d15a2098c1418a3684c718fc865814f0a8e092c184867b07f101361548b1a800300440008b2108ea000400889730022000400e8b4704c62c8425c82df0eda1bbc7998da101ca14cc0268ad684c72c8424384c5169a136c3b687771e521b442bb82a303520ab451e8b0115220ad44ef40018002004400e81270342127457441a1890e0c043148cb0824f068458d40018532121c000867900220c1c09382f1049642f4208816309fe1524131814c824f004425c876b0eda3c9c37791b1024d0a66008801d093a2c6a0b1d19f0c3615c413881791e61031e25e861b234d000600e8011057e)))) (q (q (q (ReplayFast.packedGroup 6 0x9e4095811f12c62bc45178129217e12e41fa85ad05fe075411b876b0eda0c7438b86ef0b0615f410d821702663ccc056809101ce04fc33a82490581047e03b8487022a12e43b5876d0dde3ca485583b70eae3dc426281030ece28941fa85ad066a0a041f040b1898a12e43b686ef1e52047c4b18b2708b628ba037c191001601dc02680b100de2bc451789c7097216b42cb823280df185c08a84b900de1db2095ce071c0613c2058c4c509721dac3b687171e52047c5788a2f0162271a08fc115069601b45144077965a10fc515400b8322064c026846100ee08bc005811f1c0e13ec062838a823f1184086810901821c1409e863d09aa443c0e783d108e1002e0c8800b01bf2bc415289c68017064431e84d508c2013433d818900ee08bc652819301be08e4095810d0212002c06082c7023d04ae70384fb018a0f44651400b82120434060846100160b4408fc11f025604f606883c88257328c1e88152823f0c3c132837f03360f440ce4115887e247206fc43f1309024e0ae8432810f35cc08f8cae80171354187867b05ae024c043857508c6381c0f1800b2349031e0aa81c9005a40b40d8405b8c7e0a62000c04100b600044af848709ae2592000c00112ca031c1f48959091e135a063c96512ba123426b407189a607bc33f839f08c5016e0208071009a15fc25f921b0af2016c2d683f51e3e08dc91f4071808201c2049c4b721b501c6026857f166a131c35b85bf0b5a0fd41418ef704fa28c41ff80cf01a215e488a8b1719e601c44e4406f9e521bbc17690b121561a24045805f81ca01ba02dc3d914610106020805f1256017c0208f1f0eda1bbc23d8093054629441c38a5b090e0ab44c88f1b01ca0b7c099808b0ed63dc41fa84c700b6135418791630c7e0ad452f85a50506491413e89f30be615e4861835b014e2954162833f052602ac0ec81208127017c020809280bf010402d805f018e0bec020842301be250c35a823b098a04041fa82d91f71037e020805f018e108c17d8003046a08ec56c84c7090e1052063c20f008208244a3408f8812118c1cf863d08c2124c2de854508e1017e107804100be252426484130f921d1c1b4894280bf2524264805f08261f243a382111281017e2048493208e0a8c49d4049816e46ba020c04d01be01042878933098a121c024812b126e0a8c26d892d0eda098c794806d122d01262878933027a3eb425c404181be0124020805f048a04ac1a4876d0dde3c6c0b4826301da2a5c14189fa80bf135430b805f006e053c31f82b502a2042c2a38299018216f413c857504b6048202fc00300be0dcc26382a314de0fd420c82ad011e27d202fc22107fe121c12b4041808209141a4876b0eda3c9c377915f0835010616f8617022a010423e83490eda1bbc79481331e36022c072818f00be47c4037c5792339017e24e8aa28083185c08a80590496010433c82f1233e0b240c780c7217a09c42c78185008a021402f86688083185c08a86b700de088c1f583ff0082453c5434257891e2a0208ac2a3093a29c2037c2df0c2e08841a4876d0dde3ca40998f1b011603948618275022a0544183825723e215e41e5806f021604ea12bcaa3029a18847d180bd01a5045616f83490eda1bbc099808b1e5202ac08a83c90af247c208ac3490eda1bbc78d876b0eae2a8c5428a9d09920cd41f8811508b21284369416982d20916243848d1525088623e848704422a72024c0df009105a61b986ef02d23c6a024c47900923c6c072809902d30a8c0768a6881bf05a406f412b85e20c3c30886b5051e04aa0b4c169028205a40c8c2f10c221ad4095c5e1065a0404095416982d20644104c20903510646131820f09b105a6122820f050e0bec11d8289124e3e8439287291e521d1c0c8828b02d2131492089228323131c26d84dd07d6064412b4289924e25ec1888fb509710a1e10784d50cf60bec31e8461124e0624144823b0cf61354230863d03120a1c145c48d24822482144c92705f608ec4ba848d050f131c7db425b89e2376212bc487091e49ba123c48d090e490451f423585f603b411d8406845f18f41ff8495059a08bc703810d00dd08be1ff80b700dd062623183e9092614e4382905482a3041c70140df81be05441ec804c82a30544026820f097e486c4948579046a0ed439383f50b5a3d420a8c2f10c220134145857905f608ec78540df831205441078983076625f425c82a30eda037c4ab420f85f608ec16f831104131ca43a38f1e83b307646ec41ef89a6185c249852d08120fa428f8663021a3e4c23841c78c2e10340798ca71c0105460c4831502a2132412280a508261f243a38211055a25d448986170ab1064624b83b88313249c0c441239dde07a40919230811f3ca488f85f323e215e4377808f1e3648444c980e5011608220c4c4c707ea0c620b4c9271f6d0506187828e81bf0b5402c40998c2e45da040c4bf045d01ee0bf83050c7e191c8ee900520060a4407b80b50172037c2b18287002d01de81784e91ebd00ce24b80331f7900f61cf919280670e7c1e49193095500b619686552195006e03d8077002d0066016801b07b2006c0168191014a166c1028525010207640ed814105e63d2484f80190d7e181c32d864f0b7e476407d8189003e00f40b4807d00ea06fc88780990a9e00cc63c41898312) (ReplayFast.packedGroup 6 0x1bbc34f92208123014404086150c16037c048818302be193400f866b093201f40c0867f06d6074404e826903cd024692f81ce80ff02ec1859169021a042424d806181820242028c0790319005611582270a76057a004c2590002038c01b808104b2000418580bb002a014409d9169094a0184054800900e30b4416380ac80c3096400080bb061600dc00a80510276130c2529169010219b4332847d093201dc26d876d00e23db4063405180a201840068fbf01b9018605d830b021a042406080910936420402ac2d1058e468a028c66d0cca11a403b800d00c1005612c8001017600dc040830b041a0054328865f00a201548b48021169e121c268824680ab005407c825900020834185803701760054328865f00a2015400681371f7e1e5c0a9817b2269015612c8001006e020408681090182015405d830b01be04f40bb405180a204ec25284af00fe44f2028c05101f301a4222405180a2032c80d8986802b182c30a8259000202ec01b830b002a45a407c847d026e19ac326854b034e1c0c0d240f984b2000405d830b002a04ec26184a522d2185430580370102136c3b680711eda031c24c85010cd501c612c8001044e0b44163807101f1005612c80010c2a02ec185801500d21cdc2a38105001a3e740b3817b0459041612c8001002a01a439b854701760c2c08282c70459041601b8081002a01a439b84f323260424060813d069a19ac24a8f6d08fa096400080bb061645ec06982d107d6137c3b682cf020a25341518958820b1bbc85f8e1722ba2ce207cc6ef0256045485f915c802b096400080bb061603e400a812881f309648268000802b185412c8001017600dc18580150cd60df40ef8226802b0964000830b0176042408680c10c2a00dc040847d04b200048bd80df05a204f403880d3025604541f590bf0726137a004c23101f21cdc004801501bb1e5c13a40ad9bb643a2054c53b23fe34fc6fb85b90cce0e2478c40619f7e044a02ac48d022900ee30a860b0c9e046a01bc259000202ec071803b049611e406c8f8d00aa135401b814f0c7e0ad4083817f0b6a07ec060811d1c4e376416c812100c2034c146913080c302a41f583ff093219a42b3919501ca48dc26f876d0dde3ccc02f82ad0255015612580e30d6e0bc425f921b07560c4a01dc0ad04b2000405d80611c0e02a4071830b01be04b42cf918900aa00ec876917a815b096400080611b8602ec70381050232195432d855d0ac602b400f824f081e43ac006811101ba3acc13941198176381c01d8063219603dc305840f04aa19a40888eb3031d00ee11290b700763efa082c259000202ec0308e0701c60c2c8bd82c7020a0b4432d91a32349041612c8001061602ec0308e0722f60b1c07181291b86381c185840f083a043408485b701ee05f42b7852681f3156c69f8541046101fe068849e80c3096400086b7097e0644080830b2436165405d83270b1e184417880e3062601fc2a48271234603e403080ad8caa157412a801e80c302ec0cd923709320c2c09d84af0cd2188482f8147037e02b4067810500c20462082cdbd1b7e172c6db40ada46e0f1c1f5849909be42a43b5876d068e3c9c37780ad020a05a490c8af683370ffc2b2807d0729064612c800106161adc17884bf2436165405d83270a9245a20c7c30b0cf6050416b8e0707ba1264653821f202647320c4c167062643b418d4187823e3e741394185a10205f416891a28217042c8dc417d833e42020b4c10515cd054e0d287970f65042e0bf8cef0216041c0ee813f002d00f601e84e482830b4412581f6827f056c8d0817a8267060c2af81ce8257244c1418900825300348d2811f85a20c5a08dc0f7219504564f282831315040605d830b20a6051c1138f591eae15140af40e381760c2c0eb82ef09ce0294869832081bf04b48c940c787fe12bc07183c7019604b402a839480a335846948f051c8208f404180510a6e1e940be40b183ae0bbc837406b80d6002a056cb3712ce116c519409183ba3762046c4091ef501de27684e90c9901c60d281a721ce4662033c579175501063e18412800f001c48e4011945e2c9c2c58962800f0b4c1084003800e34d2000c0410002294c001892f002229ec0338a7d0d6e13241a58a750c2e01dc4fb805914c601c40d08a7680ef0a0c53d4067925e004453d828313ee0294131821314c60a944ca4011925e12fc1ec879d13ee29f417485a907ea3c7c210876d14c61bbc239818e80070044539400180ce00040208077000624f4052808d157e0bb426383f51e3e0d2c7bb876d157215e43778f291e661a1c07285f32339000e5028077087e2afc21191630d6a0404001893d15762a9485282d915720414310811b22b901de0088ab680cf0004020857f1581002e0338fbb2195000600080410015017e4b1891d12ba257c0368f6708fd002e005804d014a0504131809100ee185c058805f08fa121c24784ab1621017e05680df06921db479486ef0c2e42ac02f90868163135433d84610c7a062203bc00b0122098c0a080ad07ea01dc57582a5138102b64a582a5120d02461318193018d01de1c080de80df04544b1405b87260842005c04d09aa06440058479006e053c02482b500b6041c03b8135030e030405885bd0c2e15d413c8dd90241002e0c8800b00ee121c03780b10c2e)) (q (ReplayFast.packedGroup 6 0x2b0400e806100020ab40e683ab135d01b615e809d004101a600e893d003a018424e8948803b17b400e806f091e123403682e708fa01a4046807f093a256203fc2e700fe0132046c04d00c225b403fc3ff0a5e0ee2034c069093a2572036c04d0002121c246848f12f625d44b583ff00da02b4051807e80db0d0491e401d803a02342648da10dde1db4245401d80de01b4154801d12bd01b6243806e803b0074246848f00da2572046c06f009a121c246848f055201845948b1708aa2cba037c08f099210dc037829f0119023e037808f00c20a7c4ab406f80de132421b800100c20aa41d582ab120d01be037808f832e3682037c0610002259415683ab122901a6030897701de260a000c001055201a400085ed125d01a62bf806880db11544ac406980020aa403080010bda2592030c00700de023c0348061012e027c03682830546280a036c069011e01bc0308097009a027c05d8e07009243e408380b1018212e43b686ef1e5247c488f806d0af217cc48c83f507023c6c1fe8a0a813f018415182ad156201ec4d6409780d20184037808f0176025c04f83f5098e013403082e101560e0426e8f770eda15e4794911f054617cc0548aaa815702ec053c2ad01f9027e15682a31206128c49d4097855a0a8c4d684a31561023e030806f157e013449e84c707ea0a0c78f827d069628143b6857915723ca41d185f3015101be0348097009901a600080618bda0aa4026830f00c202ec04b80371c0e0fd416d8963098e0a0c0778f77123a25742bc80a509ce075c02a8dc30b6e081411380b900d21cdc0538159002e0194031825480c31354026867b125e018416d896301de25741fa806f098e3c7c7bb876d0af23ca434385f3013e023c4af409f809a3c7c3b58f71014a16b426380c701560f9404f839b09fa2562063c04d04de02e602f8e07014a04848ce80430409018634e86b500c102d61ff80328163001c1418a0c804b0314012406180c2259449e912f04dd02b627e8497073e04c425940a98dde42ac07280a52339027e24280750e920d2204ec5cf02e50246052859b05e63d22046c2a91295020626a82b480ef15442ec407589960cfa038c00114b9018612c800080bf027c0ec405580aa0354865405581aa0db2028c3010b5207a2006c60b001900be33d830d21fa0bbc21682ef03ae029401b80b1040e08040178016809718fc1ef403f85d23e2c919403b87fe0c9201bc1dd016a0e8404e8088805f02e41934007809a096400080e3000d008617e8122800f001c0264013a15209ac1e6836706f500261ff8390800f09640008007009602ec30b830b005e002402880211c0e0504009803700760cb487180f7012608947598f9c80770c2c30b80bb005e12ec01d8017081a03cc221403b9d66437404980f70d52087201bc259000245ec1638071231a0614139916b227201a40728ca30256131c85f8f330dde1db426d84dd08fa0fac85d40218616185c05d802f00a2002402584bb0d6e00dc01082d1049a047c113813b030212bc00b80c1011100861858617017600bc028804b004203cc861827504e60b1c113822d0d2e00fa010c0bb00423acc01d402186163f4c139827104ca077400b80750041014605d824b02a23e3401dc061002d00de01b84e105a20b1c01d4037815200fa004c30b0c2e02ec017867905e21da48cf82f7059200dc193818905ae077400b807521ba00247c3402f897603d42958055005e110c20583d68097124c046807e807f37dc332403ba1d202b403b90de806f09340e3402f81ea00fc8ce4021a1ba00242dc400d8c2a0032008c0cb0111003601d80f7065900260c1855d039d001e0268037000e096400080bb1c0e0c2c871832d01ee44bc1ba800d1f7e0894071814122f60b1c8d2400784b20004003824b00123fac09a810a801300dc12c8001000e036423c80cd010200bc0048011004212642b3861501e1008605d8479019a0ffc0258021071e46a401240218176034c92980a3013a19640908bf68023008412180108097436438e80d2801300dc04082590002001c0668479061600bc06c824b1f1a3de405d835300a206ac025849901e217a430a80df02da09a492f800880970ffc02580250011012e1ff804b0729014673e80111cf606f40d98499197237941ff804b81960a32017c4c7022a04ac09b84db217e0e4a008c021169e121c0b98518801300240d681ae801339f40da8cb8800f096400080e304b2000401b800900a215942ae800709320044333864d005e070487680e0805f3d640a340118aca12642b18259000202ec01b819501020e94185860b01be0054080804b03820a9c91b8e7b1c223bfc1c68eae800f158c2ae856504b2000405d8037010206541d2830b081e45a4086810900fe057c060815b0a2213841eb83eb0b4a017c26f802f0eda197c377827501ca004426380068023453c78d820a800f0044855800712b9017e652914f064500be73d8e111ac23bfc69481ed005d01460048259000200dc05d80810616014403f80910cda199423e84990c4201f41b58133039e022c04e864d0302005c063813b03d6130c07284db0eda1bbc097805f029a082a063c08b07fe11f412c800101760c2c081818705b20b1c1ca84e10666169406384c508ba3dac25c40c7818e13240c582b0818f136c3b5876d1e4e) (ReplayFast.packedGroup 6 0x9ec025869d088e0cd42448e5b0cba198424c84171cba398c73085530aaa178c1548027896a18b200fc01900b60074121807b01b9005600c81310546016a007ce07061e19ec0eb8f3522f63cfc1b8811e800b005400c804b0d6e001400085bf008a3a1c032806107e63bdc0078579077e0eec00e801f0126421c76e87b90f2201dc75b80291e1209b41b783831c1633ca00fc09f01aa0afc069401d80b608ec0a6400f82e2029400c86b71d0e012c786801d249e174c0ac8f090d2e392414e855d1e2e007c13f8f5b026e0aa4099400580321adc00a804b041a0c2c05d807f1eae3d6403481d7044e0f5c8048089004e10041f98ef10ba63bac69f800f0d6e014c002805a80a710041f98ef1019a1614089402783ca012c1d280a5249e02f434b80cf1ac63b5c6958ced00a6009a066c40107e63bc4065c5850552042a044d00900960224927840107e639ca044c0bd0d2e0332034c01500321adc03f8f5700963d7c0448069017202a42c384e28173041490180f480ff005402581472012051c27380190d6e022403f8e871dba02e4034c0d500d2036205cc0890d6e02a41208587026a175c04940a9821a0aa407a4093a10e1ee43c88eb706aa176200ac019002a169400084e7028e01fe000808900fe05fc2d4806f0122113c097408980b603e4215808c80ff16a405c82ad012100560148015008101a622580d2808b3a1c012804480cb10041f98ef6808b054403782bf01e9010600c86b70b7e3a1c012806100820114037800701e90116125830705de016488491070c1601141a8821480831adc2df8e87004a01840b68155008208ec0ad807f029a027c21e8e808083016c06a8091012e47940204025846e090404b401580321adc05d801509ce3a1c1158065048208fc02d80d5012202a40d1817f1e4e46ec09940158032012c35b830b01763d5c7ac809300ca3d7c012821f02be0054093806901a203340678241026901a6044824100b6161c03440899d0647f473e40258032012c35b830b01763d5c7ac809300ca009408d406580de03d406c817b02da060c2678180804b3d5c7ac80bb0616089c03285730196022405e80191ebe1adc02580251a7e02a42ab8ffa804b034406580bb061601e424d802507e6070a08dc0bb0616089c8048f570032012c35b8f590126046c2a88d3f19de05b409a8241124e059c65c8e6506220d742ef413580b60354176858707e605142ec411ba0120b3c0254027804e419c0418fe50db9033e2e98edb0ba60d8c67840cd997239941b18e7c8153037c05c8177124e3c8a049c1d705de0f5c19082270406033c0658697055d01b619a811a80c31adc030406987e63bc2030c0db1d0d01768f7805d1cb60ddc72e405d86c20d8c73a404b80520334030804b00ba04440c28345055201a2025c111019a01840c3813500da0aa403482ad009602a2036c01901260d64036418785460442066c019019906161518134819b024c0c280cd02220bec0d492410e4a0e1402e418580d20aa408841838b0e001a0c0c2fd210e0d0c3d882431e4e3e2435286210b4a400c0704007800e05ee00c80f8800f036408082fd0d3a001c17082fd0f861f2c19e86d1058e06a4188824302a202ec677817a82fb00c4198417b815a0e14070417781be0904070416d81ea04061518100817f0bbc16b81e7017e02840b641738b0a028a0b6c2c52291000600091d881b7000406d4019800200620b4c0011691059e00091d282bb00044db415b800243520abc00111d1054e000884482a300044fe414d80022a7a0a0c00112fd04f60008a6c827700044a9413780022aba09ac00115e904ce0008aee82630004583412f80022c22096c001164904ae0008a94825300045a9412380022d5208ec0011489046e000897882330004595411580022d5a089c001163904460008b12821b0004507410b80022b4a084c00115b504160008abc8207000457141018002287a07cc001149503d60008a2c81e7000452040f18002279a077c0011355038e000899a81c300044c640df8002271206ec00113d90366000892481ab00044b040d380022602066c00112d1031e000896e818700044a240b9800227ba058c00113c502b60008910815700044ed40a980022742051c0011519027e0008934813b000454d4097800229e2049c001167902460008b32811f00045a5408d80022d6a03fc001154101be0008a4c80db000459f406980022b22030c001150501760008a34801f128c00785f100ba055c102817f0dca146c0e5405d8186128a02dc0011661015e30e824b02ba024c13a82d908e5014628d86e4809b19f433f801e804305bc714401d858610d2003c0011d022932002cae10003001c03784c900d2014400080050042109c036801d154a0fd40db4021803a015a002c06900de132402882ed00b601341d2801d0002121c25c805d0ed61db42c385810af63c9c3778f2900fe3ccc85883a309ce03a42d280210d3e2194313862300090146037801d00a2127455f405180de00740008051084e0fd42d4849d08422a92028c06f003a01442438057893a2aea028c06900de1324000804d012201fc174805b003a018426d876b0eda1dc43bb8f270dde1d04368921d01ca171455c8abb00a20fd4552860f21860eac55a89a1066a015a03fc01d093a2812037c01d00c2))) (q (q (ReplayFast.packedGroup 6 0x43fa000c0010552030c1778015000e027c11d80a505c2006479180d3001610bc27985470a764224014813b05424404056400b810200aa004c3870092002c040853b0022125c00440018002007400882a9054604da00ec015000e02940068579249e000488a815d008e0012006c2e10d120a1400787bd01ca1b440d482a3055a04f41d380e280030054003801907fe003435b801d0af2003c00085bf1902010200ec0190d6e001c00085bf1e1a006e35b8025000216fc2ea8e86801b001c00a83ff001a019c007c2e10d120a143de80eb0da206a4038400d84c60294006836b02b90036003819309aa0c3c33d80b3016e031405f81db0a62018c35985bd0a76435c0ae40078036003c006801d00de001c054401d801a006c18580bb002a139c0eb8f571eb212c408b82b7003a128c1a280310552040a018c2e1055210c4077401d80560a8c09782a9236204dc1c287c28037003c006830b0176005404880f503ae035400d8133000a46ec3e18f2906ae044c052803b06d6420200dc00f01ea02ec25180df09ce0c2c0eb84b10a8e00347ab804d068a00d2007c0150b0e0bac006800f0482006c3b3828524821ee407282b905fa1c540f8814904ba040c07682750c2e048a00dc00f001a10ac069400f81aa00542c381e507321d9c88581130f76022c367800f215a04b2007c00d003202d4002400d8176006c00e800d0062003c0804031803a006c01882a9026d00c6151801a801b007400d8015001a00c409d829b018500c63b392410f760be43678da1026d003600d8241002a161c17080310ece0a1492087b901ca0ae438a800d1ffe09d2018c01b003a00ae151813a803b005400d82e10176381c04085a50056007406c8241052e031c01b8121005e00c415680ac805f0aa4061402b8176381c00c808109aa19ec185801d00560bd4165802f05ad00ce05a8010805f07ec7fc402b8176381c00a801b010200740158037024200c401782ad01c100c60bf813f19dd00be05d8e07020e012400a801b0032020400e802b018216942c38241050a1ea415680ed07d601ec0088033016100ae00c8169210e0a143dd80ed01d61b3c156802b005e01ec15980aa805f03cc070817f00ae035a015c10d0732042a00ec0bb014e006e00a80bb1c0e035400e8113006e00ac2138081020e01ac2d2803119de037c00d80f5005e00d6155810480370bb42c38767047e1ee4795879107d60fcc2ed81110aa2006c1ca4031803200ac04085b50176381c00e8113006e048406a801503ae087c07a80b90052161c0f9828502ca14f2015c01501aa0074089802b01ea02e42c3828501ca03b4096803100aa1632018c0d5002a0074089802b01ea161c14280ed025a039405c80bb1c0e0c2c270917b0b6a089407b80630f4500ae099802f003f0a7c082401d81aa005405d8585038a0a1407a80eb03ae0414197800e802b007c00c805b002a00742dd8030803b006401540158032016c0a680150d6e058c0464015803205342d6801f003a016c00a803500fa159400c863f00920bec0a082df06221c8c39287170dde08648af800b0252125c1cb40358032016c018c2ad01b900ae15181308053053c35b402789d61b92012c6b7000216fc77b40238cf6011c13b81fe80230014008802704ce012c02480810e0a007c01183f301021694897865b00a6396472d80d1024a32b2011c005061e13546e4863f010201240128697005202ec03d8e070ace041c0118177048608fc07a402380461582014d02d002e06ec10282c50136028415d40258522021416282510962005c011842e802f009407a823b02a1004e05c80d480230014013804b07e601240408705002201740688e591cce0d7c7344011800a18fc3348267225e0064040801f061e19ec0258011017607ec02a800d1c0e089c12982f501fa090c08c810505ca04b2008c63f0cd2012400c80810e0a0c3c06d801300f2005c01580110ae616f427485471f4600a2015c1e1010a151c2de40178242475c00b401181660042014c291052a05ac16282510242008c278805f0dca0d6a013c04b07e6001402480810e0a44bc330802721f2032406281fc804f00a4002912f0cc2197402583f30c7e020424c8027066a046411d8243013a01ec0784027882e0014024870504f61a7402580310072100406883a5006a009c76a8ccf1d1a178c28a802b0d861802013c5530aaa009c66a836f1d29009e2f1802680733b0475d8ebf0bc6154c2aa80268063374400280490e0a09ec12c80311d763afc2e9826104be3af46c2804f01fe010c7f782948063096400f800509aa19ec34e804b0802034401a826104be00c46c48df500863fbc0a540318bf2154c2e98030806b3a4c769836f19a500c62fb8031027201141dd872f1fe200e2018c0310e5e40ec31682611b1500c625d83a5082e110c20680c100b20cc401a803119f101661308d7e808b0e9420b813907760ef4747817d1a3900a6002912f0cc2197402583f30092020438285a50c7e007c34e8029008a0344039405387e601b419a87a902320aa408e8059021101161f98e591ce239bc734806d066a0cdc2f1855505da055c232857b1e5500a627b838721f203ec06280c9010d007e002801900960fcc00a804900b60204382801f0052045427b838721f2043c07d80c501920f6a014c63f225e) (ReplayFast.packedGroup 4 0x35417684cf1e9d00260008007002a002c00a80070002002417d8001002a006400286b7000e050c0b1808e8017027c0b9800c801308ec0b98010800b005400280070016056c00485790686004611d800d013d002600a800700020014004800b032605740d89100801700140008007002a098c004c02f01960032002c001000e005400c81130b0a0014004800b01021b9429080d5050a039407580230209002e18780190266064c005817903f2148c37290cb005a18f400f8161049a3cfc27880df1c0e44e4651400b8326002c008802d0391004600c80268017064c0998113012e006406f80db02de341c0058051033a387c06883af0331002e016846e800b0014004c0d5002a000408985850371001610280150002044c2c2800700160352000c0a5000203540028009249e006c00e8155020a0a7c099801521f617cc8e4812d05c6004200ec00101aa005400380a5000a025c2d68009249e006c85586ed0e2e037c06d803505de011c103813303a60bfc7cc401b81aa03ac0829115008e0572005c097050a03ac0829115008e037c06d813303260082004c0150002001426a830f01aa001c2bc85930b320a1403180e501da03ac35985bd025a0414004861704520572002c0150002035417680910032001c04b8015000a104c1ff87c30036)) (q (ReplayFast.packedGroup 3 0x3b41f583f3025a044427e803d0791000e00a800b00120bec00280070002005c00c8fa106861de492081430e461c940b485f302a604747b886ef22be42ac2b480f301d2039c04582e3009616b403a8083015e000a005c00101b200541b28009800e027c003800102a200549208015000e00040a887670f761b3c3dc87150b0e0b8400b80190572056c0fa808b012a028c8af8033025500160028007002a0024920847902b5002600a800500020364003815105f6005c00c8fa106861c940b486ef215642b4072809901e5001600a8005000e00040098587001e00ba002c0a9000300140008007002a002404b81130122) (ReplayFast.packedGroup 1 0x6001c04b800101ea075400a8587002e16b406a8175007e044c04580f50b0e006414287a901ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27187 : (runProg 6 (evenMask 217) (s27187,get4 s27187 0) p27187).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [12] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6615 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h28 h39 h46 h56 h64 h72 h76 h79 h80 h88 h98 h103 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u78 := (R u80 (R u79 (R u72 Z805 72) 79) 80)
  have u96 := (R u80 (R u79 (R u72 Z811 72) 79) 80)
  have u112 := (R u80 (R u79 (R u72 Z812 72) 79) 80)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s27187 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4182 u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1142 u88 88),Z5430,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R (R Z2077 u103 103) u112 112) u120 120),(R Z6400 u64 64),(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120)⟩,⟨(R Z2970 u60 60),Z7540,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z194,(R Z4470 u96 96),Z194,Z194⟩,⟨(R u28 Z1370 28),Z5545,(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨Z2244,(R Z6700 u64 64),Z2244,Z2244⟩,⟨Z3158,(R Z7680 u88 88),Z3158,Z3158⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R Z5073 u78 78),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u29 Z1566 29),Z5679,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2518 113),Z6954,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3495,(R Z7829 u64 64),Z3495,Z3495⟩⟩,⟨⟨Z968,(R (R Z5186 u78 78) u112 112),Z968,Z968⟩,⟨Z1851,Z6004,Z1851,Z1851⟩,⟨(R u56 Z2745 56),(R Z7250 u98 98),(R u56 Z2745 56),(R u56 Z2745 56)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4292,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1190,Z5452,Z1190,Z1190⟩,⟨Z2150,(R Z6472 u88 88),Z2150,Z2150⟩,⟨Z2999,(R Z7569 u88 88),Z2999,Z2999⟩⟩,⟨⟨(R u72 Z285 72),(R Z4528 u96 96),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u28 Z1418 28),(R Z5580 u112 112),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u45 Z2306 45),(R Z6805 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3233 u64 64),(R Z7745 u98 98),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u12 Z580 12),(R Z5095 u78 78),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5724 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2553 113),Z7009,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3613⟩,⟨⟨Z995,(R Z5341 u96 96),Z995,Z995⟩,⟨(R u109 Z1906 109),Z6084,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2783 u120 120),Z7312,(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z3850⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4336,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u56 Z1216 56),(R Z5489 u112 112),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R Z2186 u98 98),Z6576,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R u124 Z3033 124),(R Z7617 u64 64),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u72 Z380 72),(R Z4570 u112 112),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u29 Z1483 29),(R Z5607 u96 96),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R Z2381 u78 78) u112 112),(R Z6842 u98 98),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨Z3325,Z7774,Z3325,Z3325⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5120 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1799,Z5800,Z1799,Z1799⟩,⟨(R u113 Z2605 113),Z7086,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3656⟩,⟨⟨Z1019,(R Z5366 u96 96),Z1019,Z1019⟩,⟨Z1965,(R Z6188 u88 88),Z1965,Z1965⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z7382 u64 64),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4416,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u28 Z1323 28),Z5520,(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨Z2217,Z6640,Z2217,Z2217⟩,⟨(R u124 Z3095 124),(R Z7657 u88 88),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4656 u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1504 29),(R Z5645 u112 112),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2490 49),Z6863,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3375,Z7797,Z3375,Z3375⟩⟩,⟨⟨Z926,(R (R (R Z5143 u78 78) u96 96) u112 112),Z926,Z926⟩,⟨Z1827,Z5902,Z1827,Z1827⟩,⟨(R u124 Z2668 124),(R Z7157 u64 64),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3737⟩,⟨⟨(R u93 Z1088 93),Z5397,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u39 Z1998 39),Z6264,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2893,(R Z7508 u88 88),Z2893,Z2893⟩,(R Z4140 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4188 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1146,Z5434,Z1146,Z1146⟩,⟨(R u109 Z2110 109),Z6420,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2975 124),Z7544,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z244 u77 77),Z4490,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1402,Z5552,Z1402,Z1402⟩,⟨(R u12 Z2251 12),Z6723,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7733 u98 98),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z551 79),(R Z5078 u78 78),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u93 Z1592 93),(R Z5701 u112 112),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2524 49),(R (R Z6972 u88 88) u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3501,(R Z7839 u64 64),Z3501,Z3501⟩⟩,⟨⟨Z972,Z5318,Z972,Z972⟩,⟨Z1861,Z6020,Z1861,Z1861⟩,⟨(R u56 Z2750 56),Z7259,(R u56 Z2750 56),(R u56 Z2750 56)⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4306,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1196 u88 88),(R Z5457 u96 96),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2158 u46 46),(R Z6488 u88 88),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨Z3018,(R Z7573 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4534 u96 96) u112 112),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u28 (R u12 Z1425 12) 28),Z5589,(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,⟨(R u109 Z2315 109),(R Z6817 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3242,(R Z7749 u98 98),Z3242,Z3242⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5101 u78 78),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1733,(R Z5737 u96 96),Z1733,Z1733⟩,⟨Z2575,(R Z7021 u64 64),Z2575,Z2575⟩,Z3618⟩,⟨⟨Z999,Z5346,Z999,Z999⟩,⟨Z1931,Z6108,Z1931,Z1931⟩,⟨(R u56 (R u39 Z2795 39) 56),(R Z7338 u88 88),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩,Z3857⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4351 u112 112),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1267 29),Z5498,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2191,Z6592,Z2191,Z2191⟩,⟨Z3043,(R Z7629 u64 64),Z3043,Z3043⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4596,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u93 Z1488 93),(R Z5612 u112 112),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2385 45),(R (R Z6847 u64 64) u98 98),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3331,Z7778,Z3331,Z3331⟩⟩,⟨⟨Z883,(R Z5126 u78 78),Z883,Z883⟩,⟨(R Z1814 u103 103),(R Z5809 u112 112),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2615 113),Z7092,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3680⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R Z5372 u96 96),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R Z1973 u98 98),Z6212,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u56 Z2844 56),(R Z7489 u88 88),(R u56 Z2844 56),(R u56 Z2844 56)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4427 u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1351,Z5525,Z1351,Z1351⟩,⟨Z2225,(R Z6652 u64 64),Z2225,Z2225⟩,⟨(R u124 (R Z3102 u92 92) 124),(R Z7661 u88 88),(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨(R u12 Z470 12),(R Z4673 u112 112),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u29 Z1508 29),(R Z5654 u96 96),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2506 113),Z6867,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3385,(R Z7802 u64 64),Z3385,Z3385⟩⟩,⟨⟨Z933,(R (R Z5152 u78 78) u112 112),Z933,Z933⟩,⟨Z1831,(R Z5950 u64 64),Z1831,Z1831⟩,⟨(R u49 Z2682 49),Z7180,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3756⟩,⟨⟨Z1108,Z5406,Z1108,Z1108⟩,⟨(R u39 Z2003 39),Z6280,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u113 Z2921 113),(R Z7523 u98 98),(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R (R Z4146 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4262,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1155,Z5441,Z1155,Z1155⟩,⟨(R u109 Z2122 109),Z6436,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z2985 124),(R Z7551 u64 64),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z264,Z4507,Z264,Z264⟩,⟨(R Z1408 u92 92),Z5558,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2270,(R Z6763 u64 64),Z2270,Z2270⟩,⟨Z3204,(R Z7737 u98 98),Z3204,Z3204⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z5083 u78 78) u112 112),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5711 u96 96),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2528 49),(R Z6993 u98 98),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3527,(R Z7847 u64 64),Z3527,Z3527⟩⟩,⟨⟨Z986,Z5327,Z986,Z986⟩,⟨(R Z1865 u98 98),Z6040,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2769,(R Z7271 u64 64),Z2769,Z2769⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4314,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1200,(R Z5463 u96 96),Z1200,Z1200⟩,⟨Z2172,(R Z6544 u98 98),Z2172,Z2172⟩,⟨(R Z3023 u60 60),(R Z7589 u98 98),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R (R Z321 u8 8) u15 15),(R Z4547 u96 96),(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨(R u29 Z1470 29),Z5596,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2320 109),(R Z6822 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3261,(R (R Z7758 u64 64) u98 98),Z3261,Z3261⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R Z5106 u78 78),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨Z1737,(R (R Z5745 u96 96) u112 112),Z1737,Z1737⟩,⟨(R u49 Z2579 49),Z7039,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3633⟩,⟨⟨(R u28 Z1003 28),Z5353,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z1940,(R Z6132 u98 98),Z1940,Z1940⟩,⟨(R u39 Z2804 39),(R (R Z7361 u64 64) u98 98),(R u39 Z2804 39),(R u39 Z2804 39)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4367,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1292 93),Z5509,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2203,Z6608,Z2203,Z2203⟩,⟨(R u124 Z3080 124),(R (R Z7645 u88 88) u98 98),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R Z4604 u112 112),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u93 Z1493 93),Z5619,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2420 109),Z6851,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3339,Z7782,Z3339,Z3339⟩⟩,⟨⟨Z907,(R Z5132 u78 78),Z907,Z907⟩,⟨Z1819,Z5842,Z1819,Z1819⟩,⟨Z2628,(R Z7132 u98 98),Z2628,Z2628⟩,Z3706⟩,⟨⟨(R (R Z1041 u88 88) u92 92),(R Z5377 u112 112),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u39 Z1978 39),Z6228,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u56 Z2852 56),Z7495,(R u56 Z2852 56),(R u56 Z2852 56)⟩,Z3970⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4444,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R Z1355 u92 92),Z5531,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2236,Z6668,Z2236,Z2236⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7665 u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z478,Z4692,Z478,Z478⟩,⟨(R u93 Z1533 93),(R Z5661 u96 96),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2510 113),(R Z6877 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3454,(R Z7811 u64 64),Z3454,Z3454⟩⟩,⟨⟨Z953,(R Z5163 u78 78),Z953,Z953⟩,⟨Z1835,Z5968,Z1835,Z1835⟩,⟨(R u113 Z2714 113),(R Z7214 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3761⟩,⟨⟨Z1117,Z5417,Z1117,Z1117⟩,⟨(R u39 Z2035 39),(R Z6356 u88 88),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2942,Z7531,Z2942,Z2942⟩,(R Z4156 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4277,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1171,Z5445,Z1171,Z1171⟩,⟨Z2138,(R (R Z6456 u88 88) u98 98),Z2138,Z2138⟩,⟨Z2989,(R Z7560 u64 64),Z2989,Z2989⟩⟩,⟨⟨(R Z270 u8 8),(R Z4519 u96 96),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1412,Z5571,Z1412,Z1412⟩,⟨(R (R Z2290 u76 76) u112 112),(R Z6796 u98 98),(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z3208,(R Z7741 u98 98),Z3208,Z3208⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),(R Z5089 u78 78),(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5718 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2532 49),Z7002,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3540⟩,⟨⟨(R u28 Z991 28),Z5331,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R Z1870 u98 98),Z6068,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨Z2779,Z7285,Z2779,Z2779⟩,Z3845⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4326 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u56 Z1208 56),(R Z5476 u112 112),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2181,(R Z6560 u98 98),Z2181,Z2181⟩,⟨(R u124 Z3029 124),Z7599,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u72 Z332 72),(R Z4552 u96 96),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u29 Z1474 29),(R Z5601 u96 96),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R (R Z6828 u64 64) u88 88),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3317,Z7769,Z3317,Z3317⟩⟩,⟨⟨(R u80 (R u79 Z757 79) 80),(R Z5114 u78 78),(R u80 (R u79 Z757 79) 80),(R u80 (R u79 Z757 79) 80)⟩,⟨(R u39 Z1782 39),Z5772,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u49 Z2591 49),(R Z7067 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3641⟩,⟨⟨(R u28 Z1007 28),Z5361,(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨(R Z1949 u46 46),Z6156,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R (R Z2834 u103 103) u120 120),Z7373,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4384,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1307,Z5514,Z1307,Z1307⟩,⟨Z2211,Z6620,Z2211,Z2211⟩,⟨(R u124 Z3086 124),(R Z7652 u88 88),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4620,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1500,Z5632,Z1500,Z1500⟩,⟨(R (R Z2457 u16 16) u46 46),Z6856,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨Z3357,Z7789,Z3357,Z3357⟩⟩,⟨⟨Z922,(R (R Z5138 u78 78) u96 96),Z922,Z922⟩,⟨Z1823,Z5862,Z1823,Z1823⟩,⟨(R Z2652 u60 60),(R Z7144 u64 64),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3719⟩,⟨⟨(R u93 Z1076 93),Z5384,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u39 Z1986 39),Z6244,(R u39 Z1986 39),(R u39 Z1986 39)⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z7504 u88 88),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩,(R Z4134 u78 78)⟩⟩,⟨⟨⟨(R u72 Z179 72),(R Z4452 u112 112),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R Z1359 u92 92),(R (R Z5537 u96 96) u112 112),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2240,Z6684,Z2240,Z2240⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7670 u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4707 u112 112),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u29 Z1554 29),Z5673,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2514 113),Z6908,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3488,(R Z7816 u64 64),Z3488,Z3488⟩⟩,⟨⟨Z959,(R (R Z5178 u78 78) u112 112),Z959,Z959⟩,⟨Z1843,Z5996,Z1843,Z1843⟩,⟨Z2734,(R Z7234 u88 88),Z2734,Z2734⟩,Z3765⟩,⟨⟨Z1128,Z5422,Z1128,Z1128⟩,⟨(R u56 Z2042 56),Z6369,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2964,Z7535,Z2964,Z2964⟩,(R Z4167 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4184 u78 78),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1143 u88 88),Z5431,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u45 Z2084 45),(R Z6404 u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2971,Z7541,Z2971,Z2971⟩⟩,⟨⟨(R u1 Z195 1),(R Z4472 u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1375,(R Z5546 u112 112),Z1375,Z1375⟩,⟨(R u12 Z2246 12),Z6704,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7681 u64 64) u88 88),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z512,(R Z5075 u78 78),Z512,Z512⟩,⟨(R u29 Z1568 29),Z5692,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2521 113),Z6956,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3496,(R Z7831 u64 64),Z3496,Z3496⟩⟩,⟨⟨Z969,(R Z5192 u78 78),Z969,Z969⟩,⟨Z1852,Z6008,Z1852,Z1852⟩,⟨(R u56 Z2747 56),(R (R Z7256 u64 64) u98 98),(R u56 Z2747 56),(R u56 Z2747 56)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4294 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1192,Z5453,Z1192,Z1192⟩,⟨Z2151,(R Z6476 u88 88),Z2151,Z2151⟩,⟨Z3011,(R Z7570 u88 88),Z3011,Z3011⟩⟩,⟨⟨(R u72 Z286 72),(R Z4530 u96 96),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u28 (R u12 Z1419 12) 28),Z5586,(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨(R (R u45 Z2312 45) u46 46),(R Z6806 u88 88),(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,⟨(R Z3234 u64 64),(R Z7746 u98 98),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u28 (R u12 Z581 12) 28),(R Z5096 u78 78),(R u28 (R u12 Z581 12) 28),(R u28 (R u12 Z581 12) 28)⟩,⟨Z1723,(R Z5732 u96 96),Z1723,Z1723⟩,⟨(R u113 Z2555 113),Z7010,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3614⟩,⟨⟨Z996,Z5342,Z996,Z996⟩,⟨(R u109 Z1917 109),Z6088,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2785,(R Z7319 u64 64),Z2785,Z2785⟩,Z3852⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4344,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u56 Z1219 56),Z5493,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R Z2187 u98 98),Z6580,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u124 Z3034 124),(R Z7622 u64 64),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z4572 u112 112),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1484 93),Z5608,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2382,(R Z6843 u98 98),Z2382,Z2382⟩,⟨Z3326,(R Z7775 u64 64),Z3326,Z3326⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5121 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1811,Z5801,Z1811,Z1811⟩,⟨(R u113 Z2612 113),Z7087,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3672⟩,⟨⟨Z1025,(R Z5367 u96 96),Z1025,Z1025⟩,⟨Z1966,(R Z6196 u98 98),Z1966,Z1966⟩,⟨(R Z2839 u103 103),Z7390,(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4422,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1327,(R Z5521 u96 96),Z1327,Z1327⟩,⟨Z2220,Z6644,Z2220,Z2220⟩,⟨(R u124 Z3099 124),(R Z7658 u88 88),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R Z455 u77 77),Z4668,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u29 Z1505 29),(R Z5646 u112 112),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2492 49),Z6864,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3378,Z7798,Z3378,Z3378⟩⟩,⟨⟨Z927,(R (R Z5146 u78 78) u96 96),Z927,Z927⟩,⟨Z1828,Z5926,Z1828,Z1828⟩,⟨(R u124 Z2669 124),(R Z7162 u64 64),(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3738⟩,⟨⟨Z1091,(R Z5398 u112 112),Z1091,Z1091⟩,⟨(R u39 Z1999 39),Z6268,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u49 Z2895 49),(R Z7509 u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩,(R Z4142 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4254,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1147 u88 88),Z5436,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z2115 109),Z6424,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z2976 124),(R Z7545 u64 64),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z247,(R Z4494 u112 112),Z247,Z247⟩,⟨Z1403,Z5553,Z1403,Z1403⟩,⟨Z2253,(R Z6752 u88 88),Z2253,Z2253⟩,⟨Z3195,(R Z7734 u98 98),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z555 79),(R Z5079 u78 78),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5707,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u49 Z2525 49),(R Z6973 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3503,Z7844,Z3503,Z3503⟩⟩,⟨⟨Z979,Z5320,Z979,Z979⟩,⟨Z1862,Z6024,Z1862,Z1862⟩,⟨Z2751,Z7263,Z2751,Z2751⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4308,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1197 u88 88),(R Z5458 u96 96),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2159 u46 46),(R (R Z6492 u64 64) u88 88),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z3020 u60 60),(R Z7576 u88 88),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z300,(R (R Z4535 u96 96) u112 112),Z300,Z300⟩,⟨(R u28 (R u12 Z1427 12) 28),Z5591,(R u28 (R u12 Z1427 12) 28),(R u28 (R u12 Z1427 12) 28)⟩,⟨(R u109 Z2316 109),(R (R Z6819 u88 88) u98 98),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3245,(R Z7751 u98 98),Z3245,Z3245⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z5102 u78 78),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1734,(R (R Z5738 u96 96) u112 112),Z1734,Z1734⟩,⟨(R u49 Z2576 49),(R Z7026 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3619⟩,⟨⟨(R u28 Z1000 28),(R Z5347 u112 112),(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨Z1934,Z6116,Z1934,Z1934⟩,⟨(R u56 Z2796 56),(R Z7341 u88 88),(R u56 Z2796 56),(R u56 Z2796 56)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4352 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1281 93),(R Z5501 u112 112),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2197,Z6596,Z2197,Z2197⟩,⟨Z3044,(R Z7631 u64 64),Z3044,Z3044⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4600,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1489 93),Z5615,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6848,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3333,Z7779,Z3333,Z3333⟩⟩,⟨⟨Z894,(R (R Z5127 u78 78) u96 96),Z894,Z894⟩,⟨Z1815,(R Z5810 u112 112),Z1815,Z1815⟩,⟨(R u113 Z2616 113),Z7093,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3684⟩,⟨⟨(R Z1038 u88 88),Z5373,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1974,Z6216,Z1974,Z1974⟩,⟨(R u56 Z2846 56),Z7492,(R u56 Z2846 56),(R u56 Z2846 56)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4432,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1352,Z5526,Z1352,Z1352⟩,⟨Z2230,Z6656,Z2230,Z2230⟩,⟨(R u124 (R Z3103 u92 92) 124),(R Z7662 u88 88),(R u124 (R Z3103 u92 92) 124),(R u124 (R Z3103 u92 92) 124)⟩⟩,⟨⟨(R u12 Z471 12),(R Z4675 u112 112),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u29 Z1509 29),(R Z5656 u96 96),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2507 113),(R Z6868 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3434,(R Z7807 u64 64),Z3434,Z3434⟩⟩,⟨⟨Z934,(R Z5155 u78 78),Z934,Z934⟩,⟨Z1832,Z5956,Z1832,Z1832⟩,⟨(R u49 Z2687 49),Z7206,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3758⟩,⟨⟨Z1109,Z5407,Z1109,Z1109⟩,⟨Z2030,Z6284,Z2030,Z2030⟩,⟨(R u113 Z2927 113),(R Z7524 u98 98),(R u113 Z2927 113),(R u113 Z2927 113)⟩,(R (R Z4147 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4266,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1158,Z5442,Z1158,Z1158⟩,⟨(R u109 Z2128 109),Z6440,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z2986 124),Z7553,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z265,Z4510,Z265,Z265⟩,⟨(R Z1409 u92 92),Z5566,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u124 Z2271 124),Z6771,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3205,(R Z7738 u98 98),Z3205,Z3205⟩⟩,⟨⟨(R u12 Z567 12),(R Z5086 u78 78),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1659,(R (R Z5712 u96 96) u112 112),Z1659,Z1659⟩,⟨(R u49 Z2529 49),(R Z6994 u98 98),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3528,(R Z7848 u64 64),Z3528,Z3528⟩⟩,⟨⟨Z988,Z5328,Z988,Z988⟩,⟨(R Z1866 u98 98),Z6048,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2770,Z7274,Z2770,Z2770⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4318,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1202,Z5467,Z1202,Z1202⟩,⟨Z2174,(R Z6548 u98 98),Z2174,Z2174⟩,⟨(R Z3024 u60 60),(R Z7590 u98 98),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u79 (R u72 Z328 72) 79),(R Z4548 u96 96),(R u79 (R u72 Z328 72) 79),(R u79 (R u72 Z328 72) 79)⟩,⟨(R u29 Z1471 29),Z5597,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2322 109),(R Z6823 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3263,(R Z7761 u98 98),Z3263,Z3263⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),(R Z5109 u78 78),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨Z1765,(R (R Z5746 u96 96) u112 112),Z1765,Z1765⟩,⟨(R u49 Z2588 49),(R Z7052 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3635⟩,⟨⟨(R u28 Z1004 28),Z5354,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z1943,Z6136,Z1943,Z1943⟩,⟨(R u39 Z2807 39),Z7363,(R u39 Z2807 39),(R u39 Z2807 39)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4374,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1293 93),(R Z5510 u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2204,Z6612,Z2204,Z2204⟩,⟨(R u124 Z3081 124),(R (R Z7646 u88 88) u98 98),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4614,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u93 Z1495 93),(R Z5620 u112 112),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 (R u79 Z2421 79) 109),Z6853,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,⟨Z3341,Z7784,Z3341,Z3341⟩⟩,⟨⟨Z908,(R (R Z5133 u78 78) u112 112),Z908,Z908⟩,⟨Z1820,(R Z5845 u112 112),Z1820,Z1820⟩,⟨(R u56 Z2634 56),(R (R Z7136 u64 64) u98 98),(R u56 Z2634 56),(R u56 Z2634 56)⟩,Z3708⟩,⟨⟨Z1042,Z5380,Z1042,Z1042⟩,⟨(R u39 Z1981 39),(R Z6229 u64 64),(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R u56 Z2853 56),(R Z7500 u64 64),(R u56 Z2853 56),(R u56 Z2853 56)⟩,(R Z4126 u78 78)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4446,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1356 u92 92),(R Z5533 u96 96),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2237,(R Z6672 u64 64),Z2237,Z2237⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7666 u64 64) u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z495,(R Z4702 u112 112),Z495,Z495⟩,⟨(R u93 Z1535 93),(R Z5662 u96 96),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2511 113),(R Z6880 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3455,Z7812,Z3455,Z3455⟩⟩,⟨⟨Z954,(R Z5164 u78 78),Z954,Z954⟩,⟨Z1836,Z5980,Z1836,Z1836⟩,⟨(R u113 Z2719 113),(R Z7230 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3762⟩,⟨⟨Z1118,Z5418,Z1118,Z1118⟩,⟨(R u56 (R u39 Z2036 39) 56),Z6365,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨Z2946,Z7532,Z2946,Z2946⟩,(R Z4162 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4280,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1172,Z5447,Z1172,Z1172⟩,⟨Z2144,(R Z6460 u88 88),Z2144,Z2144⟩,⟨Z2991,(R Z7563 u64 64),Z2991,Z2991⟩⟩,⟨⟨(R u72 Z276 72),(R Z4520 u96 96),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u28 Z1414 28),(R Z5572 u112 112),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u45 Z2302 45),Z6797,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3209,(R Z7742 u98 98),Z3209,Z3209⟩⟩,⟨⟨(R u12 Z574 12),(R Z5090 u78 78),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5719 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2549 113),Z7003,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3542⟩,⟨⟨Z992,(R Z5335 u112 112),Z992,Z992⟩,⟨Z1871,Z6072,Z1871,Z1871⟩,⟨Z2780,(R Z7286 u64 64),Z2780,Z2780⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4328 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u56 Z1210 56),Z5479,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R Z2183 u98 98),(R Z6564 u98 98),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R u124 Z3030 124),(R Z7604 u64 64),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),Z4556,(R u79 (R u72 Z334 72) 79),(R u79 (R u72 Z334 72) 79)⟩,⟨(R u29 Z1475 29),(R Z5602 u96 96),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2360 109),(R Z6839 u98 98),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3318,Z7770,Z3318,Z3318⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),(R Z5115 u78 78),(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R u39 Z1783 39),Z5773,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2602 113),Z7082,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3642⟩,⟨⟨Z1008,Z5362,Z1008,Z1008⟩,⟨Z1953,Z6164,Z1953,Z1953⟩,⟨(R Z2835 u120 120),(R Z7376 u64 64),(R Z2835 u120 120),(R Z2835 u120 120)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4403 u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u28 Z1311 28),Z5515,(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨Z2212,(R Z6628 u64 64),Z2212,Z2212⟩,⟨(R u124 Z3089 124),(R Z7653 u88 88),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4652,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1501 29),(R Z5638 u112 112),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z6857,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨Z3359,(R Z7790 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z923,(R (R Z5139 u78 78) u96 96),Z923,Z923⟩,⟨Z1824,(R Z5868 u112 112),Z1824,Z1824⟩,⟨(R u124 Z2662 124),Z7145,(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3721⟩,⟨⟨(R u93 Z1077 93),(R Z5385 u112 112),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u39 Z1987 39),(R Z6248 u88 88),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R (R u56 Z2862 56) u64 64),(R Z7505 u88 88),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩,(R Z4136 u78 78)⟩⟩,⟨⟨⟨(R u72 Z180 72),Z4462,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1360,(R Z5540 u96 96),Z1360,Z1360⟩,⟨Z2241,(R Z6688 u64 64),Z2241,Z2241⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7672 u64 64) u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R Z4708 u112 112),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u29 Z1555 29),Z5674,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2515 113),(R Z6916 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3489,Z7824,Z3489,Z3489⟩⟩,⟨⟨Z960,(R Z5181 u78 78),Z960,Z960⟩,⟨Z1844,Z6000,Z1844,Z1844⟩,⟨(R u56 Z2736 56),(R Z7235 u88 88),(R u56 Z2736 56),(R u56 Z2736 56)⟩,Z3767⟩,⟨⟨Z1139,Z5424,Z1139,Z1139⟩,⟨(R u56 Z2044 56),Z6371,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2965,Z7537,Z2965,Z2965⟩,(R Z4168 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4186 u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1144 u88 88),(R Z5432 u96 96),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u45 Z2095 45),(R Z6412 u98 98),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R Z2972 u60 60),Z7542,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u65 Z227 65),Z4474,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1380,Z5549,Z1380,Z1380⟩,⟨Z2247,(R Z6708 u64 64),Z2247,Z2247⟩,⟨(R Z3180 u64 64),(R Z7682 u88 88),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u12 Z522 12),(R Z5076 u78 78),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1590 93),Z5697,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2522,(R Z6958 u64 64),Z2522,Z2522⟩,⟨Z3498,(R Z7832 u64 64),Z3498,Z3498⟩⟩,⟨⟨Z970,(R Z5316 u96 96),Z970,Z970⟩,⟨Z1853,Z6012,Z1853,Z1853⟩,⟨(R u56 Z2748 56),Z7257,(R u56 Z2748 56),(R u56 Z2748 56)⟩,Z3799⟩⟩,⟨⟨⟨Z35,(R Z4295 u112 112),Z35,Z35⟩,⟨Z1193,(R Z5454 u96 96),Z1193,Z1193⟩,⟨Z2152,(R Z6480 u88 88),Z2152,Z2152⟩,⟨Z3012,(R Z7571 u88 88),Z3012,Z3012⟩⟩,⟨⟨(R u72 Z289 72),(R Z4531 u96 96),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u28 (R u12 Z1421 12) 28),(R Z5587 u96 96),(R u28 (R u12 Z1421 12) 28),(R u28 (R u12 Z1421 12) 28)⟩,⟨(R u109 Z2313 109),Z6811,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3235 u64 64),(R (R Z7747 u64 64) u98 98),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u28 (R u12 Z585 12) 28),(R (R Z5097 u78 78) u112 112),(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,⟨Z1729,(R (R Z5733 u96 96) u112 112),Z1729,Z1729⟩,⟨(R u113 Z2557 113),Z7011,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3615⟩,⟨⟨(R u28 Z997 28),Z5343,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1924,Z6092,Z1924,Z1924⟩,⟨Z2787,(R Z7320 u88 88),Z2787,Z2787⟩,Z3854⟩⟩,⟨⟨⟨Z88,(R Z4349 u112 112),Z88,Z88⟩,⟨Z1254,(R Z5494 u112 112),Z1254,Z1254⟩,⟨(R Z2188 u98 98),Z6584,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R u124 Z3035 124),Z7625,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4584,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1485 93),Z5610,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2383 45),(R Z6844 u98 98),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3327,Z7776,Z3327,Z3327⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5122 u78 78) u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1812 u103 103),Z5805,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2613 113),Z7088,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3675⟩,⟨⟨Z1031,(R (R Z5368 u96 96) u112 112),Z1031,Z1031⟩,⟨(R Z1971 u98 98),Z6204,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u56 Z2841 56),(R Z7391 u64 64),(R u56 Z2841 56),(R u56 Z2841 56)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4425 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1341,Z5522,Z1341,Z1341⟩,⟨Z2223,Z6648,Z2223,Z2223⟩,⟨(R u124 (R Z3100 u92 92) 124),(R (R Z7659 u64 64) u88 88),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨Z459,Z4671,Z459,Z459⟩,⟨(R u29 Z1506 29),Z5652,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2496 49),Z6865,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3382,Z7800,Z3382,Z3382⟩⟩,⟨⟨Z929,(R (R Z5147 u78 78) u96 96),Z929,Z929⟩,⟨Z1829,Z5942,Z1829,Z1829⟩,⟨(R u124 Z2674 124),Z7165,(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z3739⟩,⟨⟨Z1095,Z5401,Z1095,Z1095⟩,⟨(R u39 Z2001 39),Z6272,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u49 Z2901 49),(R (R Z7511 u64 64) u88 88),(R u49 Z2901 49),(R u49 Z2901 49)⟩,(R Z4143 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4256,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1148,Z5437,Z1148,Z1148⟩,⟨(R u109 Z2116 109),Z6428,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2983 124),Z7546,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z255,(R Z4495 u112 112),Z255,Z255⟩,⟨Z1406,(R Z5554 u112 112),Z1406,Z1406⟩,⟨(R u12 Z2255 12),Z6756,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3197,(R Z7735 u98 98),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z556 79),(R Z5081 u78 78),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u93 Z1594 93),(R Z5708 u96 96),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2526 49),(R Z6974 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3505,(R Z7845 u64 64),Z3505,Z3505⟩⟩,⟨⟨Z980,(R Z5322 u112 112),Z980,Z980⟩,⟨Z1863,(R Z6028 u64 64),Z1863,Z1863⟩,⟨Z2754,(R Z7264 u64 64),Z2754,Z2754⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4312,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1198 u88 88),(R (R Z5459 u96 96) u112 112),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2165,(R Z6536 u98 98),Z2165,Z2165⟩,⟨(R Z3021 u60 60),(R (R Z7577 u64 64) u88 88),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u39 Z316 39),(R (R Z4536 u96 96) u112 112),(R u39 Z316 39),(R u39 Z316 39)⟩,⟨(R u28 (R u12 Z1430 12) 28),Z5592,(R u28 (R u12 Z1430 12) 28),(R u28 (R u12 Z1430 12) 28)⟩,⟨(R u109 Z2318 109),(R Z6820 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3259,(R Z7752 u98 98),Z3259,Z3259⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z5103 u78 78),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1735,(R Z5741 u96 96),Z1735,Z1735⟩,⟨(R u49 Z2577 49),Z7029,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3620⟩,⟨⟨Z1001,Z5350,Z1001,Z1001⟩,⟨Z1936,Z6120,Z1936,Z1936⟩,⟨(R u56 (R u39 Z2797 39) 56),(R (R Z7342 u64 64) u88 88),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4364,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1286 93),(R Z5502 u112 112),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2198,(R Z6600 u64 64),Z2198,Z2198⟩,⟨Z3051,(R (R Z7643 u88 88) u98 98),Z3051,Z3051⟩⟩,⟨⟨(R u72 Z392 72),(R Z4602 u112 112),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u93 Z1490 93),Z5616,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2394 45),Z6849,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3335,Z7780,Z3335,Z3335⟩⟩,⟨⟨Z895,(R Z5128 u78 78),Z895,Z895⟩,⟨(R Z1817 u103 103),Z5816,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2617 113),(R Z7094 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3697⟩,⟨⟨(R Z1039 u92 92),Z5375,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R Z1975 u98 98),Z6220,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u56 Z2847 56),Z7493,(R u56 Z2847 56),(R u56 Z2847 56)⟩,Z3946⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4436,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1353,(R Z5527 u112 112),Z1353,Z1353⟩,⟨Z2233,Z6660,Z2233,Z2233⟩,⟨(R u124 (R Z3104 u92 92) 124),(R Z7663 u88 88),(R u124 (R Z3104 u92 92) 124),(R u124 (R Z3104 u92 92) 124)⟩⟩,⟨⟨(R u12 Z472 12),(R Z4676 u112 112),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u29 Z1510 29),(R Z5657 u96 96),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2508 113),(R Z6873 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3451,Z7808,Z3451,Z3451⟩⟩,⟨⟨Z936,(R Z5156 u78 78),Z936,Z936⟩,⟨Z1833,Z5960,Z1833,Z1833⟩,⟨Z2705,Z7207,Z2705,Z2705⟩,Z3759⟩,⟨⟨Z1111,(R Z5410 u112 112),Z1111,Z1111⟩,⟨(R u39 Z2032 39),Z6288,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u113 Z2933 113),(R Z7526 u98 98),(R u113 Z2933 113),(R u113 Z2933 113)⟩,(R (R Z4148 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4270 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1167,(R Z5443 u96 96),Z1167,Z1167⟩,⟨Z2133,Z6444,Z2133,Z2133⟩,⟨(R u124 Z2987 124),(R Z7556 u64 64),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z267,(R Z4515 u96 96),Z267,Z267⟩,⟨(R Z1410 u92 92),(R Z5567 u112 112),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u124 Z2276 124),(R Z6778 u64 64),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3206,(R Z7739 u98 98),Z3206,Z3206⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),(R Z5087 u78 78),(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5715 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2530 49),(R (R Z7000 u64 64) u98 98),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3531,(R Z7850 u64 64),Z3531,Z3531⟩⟩,⟨⟨Z989,(R Z5329 u96 96),Z989,Z989⟩,⟨(R Z1867 u98 98),Z6052,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2777,(R Z7277 u64 64),Z2777,Z2777⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4322,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1203,(R Z5468 u112 112),Z1203,Z1203⟩,⟨Z2175,(R Z6552 u98 98),Z2175,Z2175⟩,⟨(R u124 Z3026 124),(R (R Z7596 u64 64) u98 98),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u72 Z329 72),(R Z4550 u96 96),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u29 Z1472 29),(R Z5598 u96 96),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2323 109),(R Z6824 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3291 124),(R (R Z7762 u64 64) u98 98),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R (R Z5110 u78 78) u112 112),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R u39 Z1770 39),(R Z5752 u96 96),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2589 49),Z7054,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3637⟩,⟨⟨Z1005,Z5357,Z1005,Z1005⟩,⟨(R Z1945 u46 46),Z6140,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2828,(R Z7369 u64 64),Z2828,Z2828⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4378 u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1299 93),Z5511,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2209,Z6615,Z2209,Z2209⟩,⟨(R u124 Z3083 124),(R (R Z7647 u88 88) u98 98),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z406,Z4616,Z406,Z406⟩,⟨(R u93 Z1497 93),Z5623,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u79 Z2424 79) 109),Z6854,(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,⟨Z3351,Z7785,Z3351,Z3351⟩⟩,⟨⟨Z920,(R Z5136 u78 78),Z920,Z920⟩,⟨Z1821,(R Z5846 u112 112),Z1821,Z1821⟩,⟨(R u56 Z2640 56),Z7138,(R u56 Z2640 56),(R u56 Z2640 56)⟩,Z3710⟩,⟨⟨(R u29 Z1044 29),Z5381,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u39 Z1983 39),(R Z6231 u64 64),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u56 Z2856 56),(R (R Z7502 u88 88) u98 98),(R u56 Z2856 56),(R u56 Z2856 56)⟩,(R Z4128 u78 78)⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z4450 u112 112),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R Z1357 u92 92),(R Z5535 u96 96),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2238,Z6676,Z2238,Z2238⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7667 u88 88),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z505,(R Z4703 u112 112),Z505,Z505⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5667 u112 112),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u113 Z2512 113),(R Z6882 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3456,Z7813,Z3456,Z3456⟩⟩,⟨⟨Z957,(R Z5176 u78 78),Z957,Z957⟩,⟨Z1837,(R Z5984 u88 88),Z1837,Z1837⟩,⟨(R u113 Z2720 113),(R Z7231 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3763⟩,⟨⟨Z1119,Z5419,Z1119,Z1119⟩,⟨(R u56 (R u39 Z2038 39) 56),Z6367,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨Z2952,Z7533,Z2952,Z2952⟩,(R Z4164 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4286,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1173,Z5448,Z1173,Z1173⟩,⟨Z2145,(R Z6464 u88 88),Z2145,Z2145⟩,⟨Z2992,(R Z7565 u64 64),Z2992,Z2992⟩⟩,⟨⟨(R u72 Z277 72),(R Z4526 u96 96),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u28 Z1415 28),Z5575,(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨(R u45 Z2303 45),Z6798,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3211,(R Z7743 u98 98),Z3211,Z3211⟩⟩,⟨⟨(R u28 (R u12 Z575 12) 28),(R (R Z5091 u78 78) u96 96),(R u28 (R u12 Z575 12) 28),(R u28 (R u12 Z575 12) 28)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5720 u96 96) u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2550 113),Z7004,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3589⟩,⟨⟨Z993,Z5338,Z993,Z993⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6076,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R Z2781 u120 120),(R Z7289 u64 64),(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4330,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1212,Z5480,Z1212,Z1212⟩,⟨(R Z2184 u98 98),(R (R Z6568 u64 64) u98 98),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R u124 Z3031 124),Z7605,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u79 Z340 79),Z4564,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u29 Z1476 29),(R (R Z5603 u96 96) u112 112),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2361 109),(R Z6840 u98 98),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3319,Z7771,Z3319,Z3319⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5116 u78 78) u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u39 Z1784 39),(R Z5781 u112 112),(R u39 Z1784 39),(R u39 Z1784 39)⟩,⟨(R u113 Z2603 113),(R Z7083 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3644⟩,⟨⟨(R u28 Z1009 28),(R Z5363 u96 96),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1954,(R Z6168 u64 64),Z1954,Z1954⟩,⟨(R (R Z2836 u103 103) u120 120),Z7377,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4404 u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u28 Z1321 28),(R Z5516 u112 112),(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨Z2214,Z6632,Z2214,Z2214⟩,⟨(R u124 Z3090 124),(R Z7654 u88 88),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4654 u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1502 29),Z5641,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z6859,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3372,(R Z7793 u64 64),Z3372,Z3372⟩⟩,⟨⟨Z924,(R (R Z5141 u78 78) u96 96),Z924,Z924⟩,⟨Z1825,Z5886,Z1825,Z1825⟩,⟨(R u124 Z2663 124),Z7153,(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3733⟩,⟨⟨(R u93 Z1082 93),Z5388,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u39 Z1989 39),(R Z6256 u98 98),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z7506 u88 88),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩,(R Z4138 u78 78)⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4464,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u28 Z1368 28),(R Z5541 u96 96),(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨Z2242,Z6692,Z2242,Z2242⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7677 u64 64) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z509 u76 76),Z4731,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1557 29),(R Z5675 u112 112),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2516 113),Z6950,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3491,Z7825,Z3491,Z3491⟩⟩,⟨⟨Z962,(R Z5182 u78 78),Z962,Z962⟩,⟨Z1849,Z6001,Z1849,Z1849⟩,⟨(R u56 Z2738 56),(R (R Z7237 u64 64) u88 88),(R u56 Z2738 56),(R u56 Z2738 56)⟩,Z3773⟩,⟨⟨Z1140,(R Z5426 u112 112),Z1140,Z1140⟩,⟨(R u56 Z2047 56),Z6372,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R Z2968 u60 60),(R Z7538 u64 64),(R Z2968 u60 60),(R Z2968 u60 60)⟩,(R (R Z4171 u78 78) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4187 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1145 u88 88),Z5433,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2107,Z6416,Z2107,Z2107⟩,⟨(R u124 Z2973 124),Z7543,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u65 Z232 65),Z4476,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1400,Z5550,Z1400,Z1400⟩,⟨(R u12 Z2249 12),(R Z6712 u64 64),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z7684 u64 64) u88 88),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z5077 u78 78) u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u93 (R u79 Z1591 79) 93),(R Z5700 u112 112),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u49 Z2523 49),(R Z6959 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3500,Z7835,Z3500,Z3500⟩⟩,⟨⟨Z971,Z5317,Z971,Z971⟩,⟨Z1854,Z6016,Z1854,Z1854⟩,⟨(R u56 Z2749 56),Z7258,(R u56 Z2749 56),(R u56 Z2749 56)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4296 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1195 u88 88),(R Z5455 u96 96),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2156,(R Z6484 u88 88),Z2156,Z2156⟩,⟨Z3016,(R Z7572 u88 88),Z3016,Z3016⟩⟩,⟨⟨Z292,(R Z4532 u96 96),Z292,Z292⟩,⟨(R u28 Z1424 28),Z5588,(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨(R u109 Z2314 109),Z6812,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3237,(R Z7748 u98 98),Z3237,Z3237⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z5100 u78 78),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1730,(R Z5736 u96 96),Z1730,Z1730⟩,⟨(R Z2574 u98 98),Z7017,(R Z2574 u98 98),(R Z2574 u98 98)⟩,Z3617⟩,⟨⟨(R u28 Z998 28),Z5345,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1930,(R Z6100 u64 64),Z1930,Z1930⟩,⟨(R u56 (R u39 Z2790 39) 56),(R Z7331 u64 64),(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩,Z3855⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4350 u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1266 29),Z5497,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2189,Z6588,Z2189,Z2189⟩,⟨Z3038,(R Z7626 u64 64),Z3038,Z3038⟩⟩,⟨⟨(R u72 Z386 72),Z4588,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u93 Z1486 93),Z5611,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z6846 u98 98),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3328,Z7777,Z3328,Z3328⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5125 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1813 u103 103),Z5806,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2614 113),Z7089,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3677⟩,⟨⟨(R (R Z1036 u88 88) u92 92),(R Z5371 u96 96),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R Z1972 u98 98),Z6208,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u56 Z2843 56),Z7393,(R u56 Z2843 56),(R u56 Z2843 56)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4426 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1350,Z5523,Z1350,Z1350⟩,⟨Z2224,(R Z6651 u64 64),Z2224,Z2224⟩,⟨(R u124 (R Z3101 u92 92) 124),(R Z7660 u88 88),(R u124 (R Z3101 u92 92) 124),(R u124 (R Z3101 u92 92) 124)⟩⟩,⟨⟨(R u12 Z460 12),Z4672,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u29 Z1507 29),(R Z5653 u96 96),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2505 49),Z6866,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3384,Z7801,Z3384,Z3384⟩⟩,⟨⟨Z932,(R Z5151 u78 78),Z932,Z932⟩,⟨Z1830,Z5946,Z1830,Z1830⟩,⟨(R Z2677 u120 120),(R Z7166 u64 64),(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3741⟩,⟨⟨Z1107,(R Z5403 u112 112),Z1107,Z1107⟩,⟨(R u39 Z2002 39),Z6276,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u49 Z2907 49),(R Z7522 u98 98),(R u49 Z2907 49),(R u49 Z2907 49)⟩,(R Z4144 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4258,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1154,(R Z5438 u112 112),Z1154,Z1154⟩,⟨(R u109 Z2121 109),Z6432,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z2984 124),Z7547,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z256,(R Z4496 u112 112),Z256,Z256⟩,⟨(R Z1407 u92 92),Z5557,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u12 Z2260 12),Z6760,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3199,(R Z7736 u98 98),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z557 79),(R Z5082 u78 78),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u93 (R u79 Z1595 79) 93),(R Z5710 u96 96),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u49 Z2527 49),(R Z6979 u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3506,Z7846,Z3506,Z3506⟩⟩,⟨⟨Z985,Z5325,Z985,Z985⟩,⟨Z1864,Z6032,Z1864,Z1864⟩,⟨Z2768,Z7265,Z2768,Z2768⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4313,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1199 u88 88),(R Z5462 u96 96),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2166,(R Z6540 u98 98),Z2166,Z2166⟩,⟨(R Z3022 u60 60),(R Z7588 u98 98),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u39 Z319 39),(R Z4546 u96 96),(R u39 Z319 39),(R u39 Z319 39)⟩,⟨(R u29 Z1468 29),(R Z5593 u112 112),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2319 109),(R Z6821 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3260,(R (R Z7753 u64 64) u98 98),Z3260,Z3260⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),(R (R Z5104 u78 78) u96 96),(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨Z1736,(R Z5742 u96 96),Z1736,Z1736⟩,⟨(R u49 Z2578 49),(R Z7030 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3632⟩,⟨⟨Z1002,Z5351,Z1002,Z1002⟩,⟨Z1937,(R Z6124 u88 88),Z1937,Z1937⟩,⟨(R u39 Z2801 39),(R Z7355 u98 98),(R u39 Z2801 39),(R u39 Z2801 39)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4366,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1287 93),Z5508,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2199,Z6604,Z2199,Z2199⟩,⟨(R u124 Z3079 124),(R (R Z7644 u88 88) u98 98),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R Z4603 u112 112),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u93 Z1492 93),Z5618,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6850,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3337,(R Z7781 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z906,(R Z5129 u78 78),Z906,Z906⟩,⟨Z1818,Z5841,Z1818,Z1818⟩,⟨Z2626,(R Z7131 u98 98),Z2626,Z2626⟩,Z3704⟩,⟨⟨(R (R Z1040 u88 88) u92 92),Z5376,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R Z1976 u98 98),Z6224,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u56 Z2850 56),Z7494,(R u56 Z2850 56),(R u56 Z2850 56)⟩,Z3950⟩⟩,⟨⟨⟨Z141,Z4442,Z141,Z141⟩,⟨(R Z1354 u92 92),Z5530,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2235,Z6664,Z2235,Z2235⟩,⟨Z3105,(R Z7664 u88 88),Z3105,Z3105⟩⟩,⟨⟨(R u12 Z475 12),Z4688,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1531 93),(R (R Z5658 u96 96) u112 112),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2509 113),Z6876,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3452,Z7810,Z3452,Z3452⟩⟩,⟨⟨Z941,(R (R Z5160 u78 78) u112 112),Z941,Z941⟩,⟨Z1834,Z5964,Z1834,Z1834⟩,⟨(R u113 Z2708 113),Z7210,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3760⟩,⟨⟨Z1114,(R Z5411 u112 112),Z1114,Z1114⟩,⟨(R u56 (R u39 Z2033 39) 56),(R Z6292 u64 64),(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u113 Z2934 113),(R (R Z7530 u64 64) u98 98),(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R Z4152 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4276,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1170,Z5444,Z1170,Z1170⟩,⟨Z2136,(R Z6448 u64 64),Z2136,Z2136⟩,⟨(R u124 Z2988 124),Z7559,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z269 u8 8),(R Z4518 u96 96),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R Z1411 u92 92),Z5570,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u124 Z2282 124),(R Z6794 u88 88),(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3207,(R (R Z7740 u64 64) u98 98),Z3207,Z3207⟩⟩,⟨⟨(R u12 Z569 12),(R Z5088 u78 78),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5716 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2531 49),Z7001,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3536,(R Z7851 u64 64),Z3536,Z3536⟩⟩,⟨⟨Z990,Z5330,Z990,Z990⟩,⟨(R Z1868 u98 98),(R Z6056 u88 88),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z2778,(R Z7282 u64 64),Z2778,Z2778⟩,Z3843⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4325 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u56 Z1205 56),Z5475,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2178,(R Z6556 u98 98),Z2178,Z2178⟩,⟨(R u124 Z3028 124),Z7598,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),(R Z4551 u96 96),(R u79 (R u72 Z331 72) 79),(R u79 (R u72 Z331 72) 79)⟩,⟨(R u29 Z1473 29),(R Z5599 u96 96),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2325 109),(R Z6826 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R Z7765 u64 64) u98 98),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u80 (R u79 Z756 79) 80),(R Z5113 u78 78),(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨(R u39 Z1771 39),Z5768,(R u39 Z1771 39),(R u39 Z1771 39)⟩,⟨(R u49 Z2590 49),Z7061,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3639⟩,⟨⟨(R u28 Z1006 28),(R Z5358 u112 112),(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨(R Z1948 u46 46),Z6148,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2831,Z7370,Z2831,Z2831⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4380 u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1304,Z5512,Z1304,Z1304⟩,⟨Z2210,Z6616,Z2210,Z2210⟩,⟨(R u124 Z3084 124),(R (R (R Z7651 u64 64) u88 88) u98 98),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u1 Z415 1),Z4619,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5624,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R (R Z2456 u46 46) u64 64),(R Z6855 u64 64),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨Z3352,(R Z7786 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z921,(R Z5137 u78 78),Z921,Z921⟩,⟨Z1822,(R Z5855 u112 112),Z1822,Z1822⟩,⟨(R u56 Z2647 56),Z7139,(R u56 Z2647 56),(R u56 Z2647 56)⟩,Z3716⟩,⟨⟨(R u93 Z1070 93),Z5383,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u39 Z1984 39),(R Z6232 u64 64),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u56 Z2859 56),(R Z7503 u88 88),(R u56 Z2859 56),(R u56 Z2859 56)⟩,(R Z4132 u78 78)⟩⟩,⟨⟨⟨(R u72 Z174 72),(R Z4451 u112 112),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1358,(R Z5536 u96 96),Z1358,Z1358⟩,⟨Z2239,Z6680,Z2239,Z2239⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7668 u88 88),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z4704 u112 112),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1553,Z5671,Z1553,Z1553⟩,⟨(R u113 Z2513 113),Z6887,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3458,(R Z7814 u64 64),Z3458,Z3458⟩⟩,⟨⟨Z958,(R Z5177 u78 78),Z958,Z958⟩,⟨Z1838,(R Z5992 u98 98),Z1838,Z1838⟩,⟨Z2731,(R Z7233 u88 88),Z2731,Z2731⟩,Z3764⟩,⟨⟨Z1121,(R Z5420 u96 96),Z1121,Z1121⟩,⟨Z2041,Z6368,Z2041,Z2041⟩,⟨Z2953,Z7534,Z2953,Z2953⟩,(R Z4166 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4288,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1187,(R Z5449 u112 112),Z1187,Z1187⟩,⟨Z2146,(R Z6468 u88 88),Z2146,Z2146⟩,⟨Z2997,(R (R Z7568 u88 88) u98 98),Z2997,Z2997⟩⟩,⟨⟨Z283,(R Z4527 u96 96),Z283,Z283⟩,⟨(R u28 (R u12 Z1416 12) 28),(R Z5579 u112 112),(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,⟨(R u45 Z2305 45),Z6799,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z3232 u64 64),(R Z7744 u98 98),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),(R Z5093 u78 78),(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5723 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2552 113),(R Z7008 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3596⟩,⟨⟨(R u28 Z994 28),Z5340,(R u28 Z994 28),(R u28 Z994 28)⟩,⟨(R u109 Z1905 109),Z6080,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2782 u120 120),Z7311,(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4332,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u56 Z1214 56),Z5488,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2185,Z6572,Z2185,Z2185⟩,⟨(R u124 Z3032 124),Z7606,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u79 Z343 79),Z4568,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u29 Z1477 29),(R Z5606 u96 96),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2363 109),(R Z6841 u98 98),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3320,Z7773,Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5118 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1789,(R Z5782 u112 112),Z1789,Z1789⟩,⟨(R u113 Z2604 113),(R Z7085 u98 98),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3649⟩,⟨⟨Z1018,(R Z5364 u96 96),Z1018,Z1018⟩,⟨Z1964,Z6184,Z1964,Z1964⟩,⟨(R (R Z2837 u103 103) u120 120),Z7379,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4413,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u28 Z1322 28),Z5519,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨Z2215,Z6636,Z2215,Z2215⟩,⟨(R u124 Z3092 124),(R Z7655 u88 88),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4655 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1503 29),Z5642,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),(R Z6862 u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,⟨Z3373,(R Z7795 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z925,(R (R Z5142 u78 78) u96 96),Z925,Z925⟩,⟨Z1826,Z5890,Z1826,Z1826⟩,⟨Z2664,Z7154,Z2664,Z2664⟩,Z3735⟩,⟨⟨(R u93 Z1083 93),Z5389,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u39 Z1996 39),Z6260,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R (R u56 Z2865 56) u64 64),(R Z7507 u88 88),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩,(R Z4139 u78 78)⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4466,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u28 Z1369 28),Z5544,(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨Z2243,Z6696,Z2243,Z2243⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7679 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z510 u78 78),Z4732,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 Z1564 29),Z5678,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2517 113),Z6951,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3493,(R Z7826 u64 64),Z3493,Z3493⟩⟩,⟨⟨Z967,(R (R Z5185 u78 78) u112 112),Z967,Z967⟩,⟨Z1850,Z6003,Z1850,Z1850⟩,⟨Z2742,(R Z7248 u98 98),Z2742,Z2742⟩,Z3774⟩,⟨⟨Z1141,Z5429,Z1141,Z1141⟩,⟨(R u72 Z2069 72),Z6384,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R Z2969 u60 60),Z7539,(R Z2969 u60 60),(R Z2969 u60 60)⟩,(R (R Z4172 u78 78) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27187 ok27187)
