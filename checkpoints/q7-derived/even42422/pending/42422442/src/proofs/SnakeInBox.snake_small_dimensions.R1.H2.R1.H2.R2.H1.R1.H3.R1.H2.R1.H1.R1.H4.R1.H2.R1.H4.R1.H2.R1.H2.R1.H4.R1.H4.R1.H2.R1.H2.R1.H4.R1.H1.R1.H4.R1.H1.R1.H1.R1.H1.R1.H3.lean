import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s31723 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195253) (lf 57349) (lf 57349)) (node (lf 130304007577771) (lf 9297933718055750565916) (lf 130304007577771) (lf 130304007577771)) (node (lf 13758980235) (lf 8855401025763917086774) (lf 13758980235) (lf 13758980235)) (node (lf 130307900154029) (lf 792724803814735892) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9597722763) (lf 918841536971112478) (lf 9597722763) (lf 9597722763)) (node (lf 93089501971846011145191444) (lf 7895990176750040891422) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 103367511432038389123694614) (lf 1130531058946473992) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577880275) (lf 1107986675215024184) (lf 16577880275) (lf 16577880275))) (node (node (lf 810733704834072708) (lf 963882476215304259) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1007677) (lf 1144014369366392872) (lf 1007677) (lf 1007677)) (node (lf 14832738461) (lf 1044936279022436408) (lf 14832738461) (lf 14832738461)) (lf 141304359002353)) (node (node (lf 1351843) (lf 819750793317302288) (lf 1351843) (lf 1351843)) (node (lf 1515697) (lf 9372080991117006307372) (lf 1515697) (lf 1515697)) (node (lf 15906676901) (lf 7969822176946659196936) (lf 15906676901) (lf 15906676901)) (lf 3424567))) (node (node (node (lf 1335443) (lf 3408255) (lf 1335443) (lf 1335443)) (node (lf 25841409253391) (lf 9297969746852769595420) (lf 25841409253391) (lf 25841409253391)) (node (lf 16040681671) (lf 9371954905720602493000) (lf 16040681671) (lf 16040681671)) (node (lf 9298240007367613317292) (lf 140749300744214) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 95118293049483) (lf 109962102112296) (lf 95118293049483) (lf 95118293049483)) (node (lf 9002857885867424759956) (lf 7896107270340352737310) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1777753) (lf 1130504671472320532) (lf 1777753) (lf 1777753)) (node (lf 2023543) (lf 118759604551736) (lf 2023543) (lf 2023543))) (node (node (lf 963870385950048390) (lf 15033983072) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1466539) (lf 15033172008) (lf 1466539) (lf 1466539)) (node (lf 1826975) (lf 16846258284) (lf 1826975) (lf 1826975)) (lf 3416479)) (node (node (lf 1026919682161262724) (lf 1135007169977434128) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15369576645) (lf 9298077843139431333934) (lf 15369576645) (lf 15369576645)) (node (lf 15638257863) (lf 5460875833932270125068) (lf 15638257863) (lf 15638257863)) (lf 3293511))) (node (node (node (lf 13221798021) (lf 131948912074768) (lf 13221798021) (lf 13221798021)) (node (lf 131404458745999) (lf 8265105201110486532124) (lf 131404458745999) (lf 131404458745999)) (node (lf 1728659) (lf 138552156323916) (lf 1728659) (lf 1728659)) (node (lf 140203773485231) (lf 1153012775078117412) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 81604190059559036492267526) (lf 13087637548) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 93696104703966975552176150) (lf 8855446048566051340318) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 778267) (lf 1044925283906158628) (lf 778267) (lf 778267)) (node (lf 1144050110474928310) (lf 127556637229126) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 253979) (lf 1008892084880637968) (lf 253979) (lf 253979)) (node (lf 1548445) (lf 8264952087519248678956) (lf 1548445) (lf 1548445)) (node (lf 942181) (lf 76974940848136) (lf 942181) (lf 942181)) (lf 3440925)) (node (node (lf 31338833174565) (lf 1135039055815114768) (lf 31338833174565) (lf 31338833174565)) (node (lf 15503777927) (lf 8264961099116549947444) (lf 15503777927) (lf 15503777927)) (node (lf 13282160193960348811304) (lf 129751768203276) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3539287))) (node (node (node (lf 13355901063) (lf 963856087936163868) (lf 13355901063) (lf 13355901063)) (node (lf 92487031301390908245950482) (lf 918821190502776862) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16443482261) (lf 9372081019704308629600) (lf 16443482261) (lf 16443482261)) (node (lf 132507192074417) (lf 1062946280223637542) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1543675923) (lf 918834384642424867) (lf 1543675923) (lf 1543675923)) (node (lf 7010591510958326464662) (lf 1135001672419213352) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1663131) (lf 101166881923128) (lf 1663131) (lf 1663131)) (lf 9445872513900345000124)) (node (node (lf 10551960965571011592206) (lf 95660598951952) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564847) (lf 8855355984270085161004) (lf 1564847) (lf 1564847)) (node (lf 8929278100447367282850) (lf 792723703497785352) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326247)) (node (node (lf 11611234443) (lf 810733698323644444) (lf 11611234443) (lf 11611234443)) (node (lf 110514274869385) (lf 9298167918430513791028) (lf 110514274869385) (lf 110514274869385)) (node (lf 9224444023324234301610) (lf 11812323342) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3260771)))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (node (lf 97318390243469) (lf 7527055294175667142684) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928551661581) (lf 123157516910646) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091597) (lf 101165002326036) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 13624270987) (lf 10603749406) (lf 13624270987) (lf 13624270987)) (node (lf 134702591025331) (lf 9297942726354516951070) (lf 134702591025331) (lf 134702591025331)) (node (lf 135804250415303) (lf 140754333794312) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007157) (lf 15839133804) (lf 2007157) (lf 2007157))) (node (node (lf 5838921751) (lf 1080976068271767587) (lf 5838921751) (lf 5838921751)) (node (lf 1007679) (lf 1135017065582231592) (lf 1007679) (lf 1007679)) (node (lf 8523620447) (lf 140754334187576) (lf 8523620447) (lf 8523620447)) (lf 17249050865)) (node (node (lf 1351717) (lf 11677319184) (lf 1351717) (lf 1351717)) (node (lf 565315) (lf 98967723868206) (lf 565315) (lf 565315)) (node (lf 9003074085041038983332) (lf 107761266884616) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3506491))) (node (node (node (lf 1409392645) (lf 85766403489808) (lf 1409392645) (lf 1409392645)) (node (lf 11142328850567594852390) (lf 100066027552796) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16040648847) (lf 139651399532616) (lf 16040648847) (lf 16040648847)) (node (lf 69826438291503) (lf 1153022669743390742) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 112710479093893) (lf 112163272884264) (lf 112710479093893) (lf 112710479093893)) (node (lf 1499191) (lf 9371846796239801221150) (lf 1499191) (lf 1499191)) (node (lf 6510288969) (lf 738675561106538518) (lf 6510288969) (lf 6510288969)) (node (lf 13798700558169410289718) (lf 1153049060304551992) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 5972877333) (lf 1144046259834699888) (lf 5972877333) (lf 5972877333)) (node (lf 2056363) (lf 1135039055815114792) (lf 2056363) (lf 2056363)) (node (lf 1585320401457348696) (lf 2097307) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3383707)) (node (node (lf 25841275035655) (lf 1144024264971190288) (lf 25841275035655) (lf 25841275035655)) (node (lf 13758931077) (lf 9298122879135705120814) (lf 13758931077) (lf 13758931077)) (node (lf 16040911015) (lf 6789140486433576091660) (lf 16040911015) (lf 16040911015)) (lf 3162443))) (node (node (node (lf 2617368583) (lf 138546787147792) (lf 2617368583) (lf 2617368583)) (node (lf 8781505959783715651726) (lf 8855446047466539712540) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16443449555) (lf 9298167937122211463254) (lf 16443449555) (lf 16443449555)) (node (lf 16040911023) (lf 1044931881579905060) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745222795) (lf 963865983540813870) (lf 11745222795) (lf 11745222795)) (node (lf 135802102669491) (lf 131951999451166) (lf 135802102669491) (lf 135802102669491)) (node (lf 1810643) (lf 96768163627035) (lf 1810643) (lf 1810643)) (node (lf 2089211) (lf 127557845188696) (lf 2089211) (lf 2089211))) (node (node (lf 1269899) (lf 1144000075715018768) (lf 1269899) (lf 1269899)) (node (lf 16980091061) (lf 9371756731943835041836) (lf 16980091061) (lf 16980091061)) (node (lf 1925349) (lf 6789041405042750504968) (lf 1925349) (lf 1925349)) (lf 3359007)) (node (node (lf 57728185999399) (lf 711654505716105244) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729259987013) (lf 109963242962996) (lf 57729259987013) (lf 57729259987013)) (node (lf 1080992019110461640) (lf 6789068429939049660430) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3539291))) (node (node (node (lf 1140924421) (lf 10469531676) (lf 1140924421) (lf 1140924421)) (node (lf 12282388627) (lf 1134993975837786142) (lf 12282388627) (lf 12282388627)) (node (lf 1098999269854691476) (lf 698139315229851656) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 141303419347121) (lf 8560118003799113007142) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 12013723795) (lf 1144014369366499382) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 11677319208) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389402717) (lf 1441947) (lf 8389402717) (lf 8389402717)) (lf 14093884496544902529118)) (node (node (lf 14966579351) (lf 327696) (lf 14966579351) (lf 14966579351)) (node (lf 12819292319) (lf 8265105209906579554348) (lf 12819292319) (lf 12819292319)) (node (lf 7047258181) (lf 792724803009429512) (lf 7047258181) (lf 7047258181)) (lf 3457325)) (node (node (lf 8633859947400709554314) (lf 1080949679992406044) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595131529) (lf 9372026952319524274228) (lf 128106595131529) (lf 128106595131529)) (node (lf 68726792478765) (lf 140749300678670) (lf 68726792478765) (lf 68726792478765)) (lf 3342697)))) (node (node (node (node (lf 1597573) (lf 3375485) (lf 1597573) (lf 1597573)) (node (lf 130303739076749) (lf 95667980976156) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871749) (lf 9298239977124063477814) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127590573) (lf 1153052356423565332) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 15944059559947) (lf 1144001175226966046) (lf 15944059559947) (lf 15944059559947)) (node (lf 101716973625493) (lf 98966650126366) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804653068439) (lf 140747891376140) (lf 135804653068439) (lf 135804653068439)) (node (lf 16980549875) (lf 140751985311832) (lf 16980549875) (lf 16980549875))) (node (node (lf 118209782145171) (lf 1135019269370642508) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548467) (lf 13690830888) (lf 1548467) (lf 1548467)) (node (lf 8523603999) (lf 1071964473856475204) (lf 8523603999) (lf 8523603999)) (lf 3162371)) (node (node (lf 88255274414894044026257412) (lf 1080962874132037648) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1614019) (lf 8855256906177794457646) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 7969885227341442498568) (lf 7047274567) (lf 7047274567)) (lf 3178821))) (node (node (node (lf 10000343173) (lf 107214061027344) (lf 10000343173) (lf 10000343173)) (node (lf 131403519221931) (lf 9298059818845317169180) (lf 131403519221931) (lf 131403519221931)) (node (lf 130855441318030) (lf 9298122895628379537484) (lf 130855441318030) (lf 130855441318030)) (node (lf 132507192090799) (lf 127553416003606) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 918820095354028164) (lf 138549404860456) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 65424767508503) (lf 112160789856286) (lf 65424767508503) (lf 65424767508503)) (node (lf 15101272265) (lf 16845553686) (lf 15101272265) (lf 15101272265)) (node (lf 140204310323415) (lf 7969885260326791331908) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 5972860937) (lf 17047249022) (lf 5972860937) (lf 5972860937)) (node (lf 4094074925) (lf 1144052852273938472) (lf 4094074925) (lf 4094074925)) (node (lf 193520556802136) (lf 1130538760896692312) (lf 193520556802136) (lf 193520556802136)) (lf 3457297)) (node (node (lf 100617059360903) (lf 1135019264605519888) (lf 100617059360903) (lf 100617059360903)) (node (lf 12027664485213765386246) (lf 9298167915131978907694) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 9076870068535266164902) (lf 11812306956) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3490125))) (node (node (node (lf 9597689991) (lf 711654507528044572) (lf 9597689991) (lf 9597689991)) (node (lf 132503030849709) (lf 9298239962830412316700) (lf 132503030849709) (lf 132503030849709)) (node (lf 16443400341) (lf 9372026971011221946454) (lf 16443400341) (lf 16443400341)) (node (lf 62129856946281) (lf 17181212708) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11745353871) (lf 1135002771931029550) (lf 11745353871) (lf 11745353871)) (node (lf 135802102669479) (lf 139648580960286) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827027) (lf 1130504672680280102) (lf 1827027) (lf 1827027)) (node (lf 14020088513050675347548) (lf 135255768875116) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10478164998020038606868) (lf 819741997224149008) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1564735) (lf 100067101294636) (lf 1564735) (lf 1564735)) (node (lf 1925351) (lf 81372987424776) (lf 1925351) (lf 1925351)) (lf 3490079)) (node (node (lf 57727112224777) (lf 7526983236581629083676) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259986953) (lf 9298077846437966217268) (lf 57729259986953) (lf 57729259986953)) (node (lf 131957033582792) (lf 7969669057857863204878) (lf 131957033582792) (lf 131957033582792)) (lf 3440993))) (node (node (node (lf 4899282953) (lf 89620801191966) (lf 4899282953) (lf 4899282953)) (node (lf 1482805) (lf 7527046288075924013086) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 138000521560072) (lf 1761367) (lf 1761367)) (node (lf 1085498367919587504) (lf 17181229094) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 3557007381) (lf 963880284506996808) (lf 3557007381) (lf 3557007381)) (node (lf 3825655861) (lf 12080021544) (lf 3825655861) (lf 3825655861)) (node (lf 8389369885) (lf 127555161251944) (lf 8389369885) (lf 8389369885)) (lf 115457101795695841518534718)) (node (node (lf 1302685) (lf 810742494416699408) (lf 1302685) (lf 1302685)) (node (lf 17114325151) (lf 8855446056262632734764) (lf 17114325151) (lf 17114325151)) (node (lf 7852564517) (lf 1153012773199069192) (lf 7852564517) (lf 7852564517)) (lf 3457327)) (node (node (lf 59926403915789) (lf 6420241642551826022428) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044945627757707400) (lf 7896107283534492270646) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 68726792429613) (lf 1153022669206519822) (lf 68726792429613) (lf 68726792429613)) (lf 3211631)))) (node (node (node (node (lf 1597575) (lf 3506557) (lf 1597575) (lf 1597575)) (node (lf 8707709976289488486540) (lf 7527082315773431414812) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 990904631520952460) (lf 117661166649416) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9298240007368016167084) (lf 828759098526203926) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 24740957921293) (lf 107213926793256) (lf 24740957921293) (lf 24740957921293)) (node (lf 134702859460757) (lf 7896026205547059920926) (lf 134702859460757) (lf 134702859460757)) (node (lf 9076798002144061571222) (lf 738675560972320788) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104664461493) (lf 107764488110136) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 118209782145159) (lf 1135024766928781398) (lf 118209782145159) (lf 118209782145159)) (node (lf 1564851) (lf 14362001448) (lf 1564851) (lf 1564851)) (node (lf 1827031) (lf 14496784472) (lf 1827031) (lf 1827031)) (lf 3293443)) (node (node (lf 125906229436549) (lf 918834384642424848) (lf 125906229436549) (lf 125906229436549)) (node (lf 11953832472922519257092) (lf 109962840309806) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7986798631) (lf 17180983304) (lf 7986798631) (lf 7986798631)) (lf 3293509))) (node (node (node (lf 11074117765) (lf 112163272884240) (lf 11074117765) (lf 11074117765)) (node (lf 96218744414351) (lf 8855355975473992138780) (lf 96218744414351) (lf 96218744414351)) (node (lf 7718232147) (lf 9298167931624653324364) (lf 7718232147) (lf 7718232147)) (node (lf 17114734831) (lf 1153056754604359702) (lf 17114734831) (lf 17114734831))) (node (node (lf 918828892453707908) (lf 918841537910636588) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 65424633159703) (lf 8855401012569777553438) (lf 65424633159703) (lf 65424633159703)) (node (lf 1007709) (lf 138000521789476) (lf 1007709) (lf 1007709)) (node (lf 1144050111280365782) (lf 129755526299716) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 1261056277933637652) (lf 774704900767711248) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 8389107757) (lf 8264925065921484406828) (lf 8389107757) (lf 8389107757)) (node (lf 17248821469) (lf 1099009161364930670) (lf 17248821469) (lf 17248821469)) (lf 3408153)) (node (node (lf 1035927981531652258) (lf 15033171984) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 15503794375) (lf 138550143057966) (lf 15503794375) (lf 15503794375)) (node (lf 13282160193960349040712) (lf 140749300662284) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3408215))) (node (node (node (lf 10134610055) (lf 783712101566103580) (lf 10134610055) (lf 10134610055)) (node (lf 1466419) (lf 774706000279437342) (lf 1466419) (lf 1466419)) (node (lf 14564237461) (lf 9298240000213807661152) (lf 14564237461) (lf 14564237461)) (node (lf 132507192107241) (lf 882802295128490022) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1224988445433233416) (lf 1008913530995081268) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 135801968418967) (lf 900814488306286632) (lf 135801968418967) (lf 135801968418967)) (node (lf 1728715) (lf 1071947981182058534) (lf 1728715) (lf 1728715)) (node (lf 114852565098911132447113276) (lf 1153056760509939822) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14832345237) (lf 10603446288) (lf 14832345237) (lf 14832345237)) (node (lf 4228243487) (lf 8265042159511796252716) (lf 4228243487) (lf 4228243487)) (node (lf 1990891) (lf 82472499068936) (lf 1990891) (lf 1990891)) (lf 3326245)) (node (node (lf 10920940896786378424328) (lf 9297870667660967264284) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 57730333745161) (lf 9298122882434240004148) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906726091) (lf 8560027918612425900046) (lf 15906726091) (lf 15906726091)) (lf 3539297))) (node (node (node (lf 109960357789828) (lf 878297595452440606) (lf 109960357789828) (lf 109960357789828)) (node (lf 31339638464533) (lf 94568603549726) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426780905495) (lf 10402988040) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986913395) (lf 12349472824) (lf 7986913395) (lf 7986913395))) (node (node (lf 99516339626117) (lf 1135017065582231619) (lf 99516339626117) (lf 99516339626117)) (node (lf 12416630964) (lf 963870381587218472) (lf 12416630964) (lf 12416630964)) (node (lf 1810637) (lf 17181925552) (lf 1810637) (lf 1810637)) (lf 9445881521099734106302)) (node (node (lf 303139) (lf 1080958476085461008) (lf 303139) (lf 303139)) (node (lf 2105535) (lf 131952938975276) (lf 2105535) (lf 2105535)) (node (lf 15638241477) (lf 1044931879700856840) (lf 15638241477) (lf 15638241477)) (lf 3391797)) (node (node (lf 11068532865973856059404) (lf 7527046286976412385308) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1663051) (lf 8855355989767643299894) (lf 1663051) (lf 1663051)) (node (lf 132507057873101) (lf 1153049057485979662) (lf 132507057873101) (lf 132507057873101)) (lf 3457393))))) (node (node (node (node (node (lf 286725) (lf 3277173) (lf 286725) (lf 286725)) (node (lf 95119232770189) (lf 9371720694350722990108) (lf 95119232770189) (lf 95119232770189)) (node (lf 1925323) (lf 117659958689846) (lf 1925323) (lf 1925323)) (node (lf 139104396091621) (lf 828759098391986196) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11476770955) (lf 963857187447791646) (lf 11476770955) (lf 11476770955)) (node (lf 93091568025198314593337380) (lf 8264925058224903012382) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311441748167) (lf 1098963530357309448) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577880243) (lf 140749837828152) (lf 16577880243) (lf 16577880243))) (node (node (lf 1237015) (lf 1008918473160097827) (lf 1237015) (lf 1237015)) (node (lf 516147) (lf 918844280247222312) (lf 516147) (lf 516147)) (node (lf 16980353181) (lf 1071957876786708536) (lf 16980353181) (lf 16980353181)) (lf 17249067261)) (node (node (lf 1368227) (lf 963865983540641808) (lf 1368227) (lf 1368227)) (node (lf 2105529) (lf 7527082325669036064814) (lf 2105529) (lf 2105529)) (node (lf 16443547845) (lf 8560117987306438590472) (lf 16443547845) (lf 16443547845)) (lf 3359035))) (node (node (node (lf 1597587) (lf 3441023) (lf 1597587) (lf 1597587)) (node (lf 61026049810447) (lf 9371756723147742019612) (lf 61026049810447) (lf 61026049810447)) (node (lf 13624729743) (lf 131954818023496) (lf 13624729743) (lf 13624729743)) (node (lf 1957999) (lf 7231952421693516349462) (lf 1957999) (lf 1957999))) (node (node (lf 112710479093899) (lf 109964249595944) (lf 112710479093899) (lf 112710479093899)) (node (lf 9002839869819446395028) (lf 8855337962174994251806) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287348809) (lf 16845537300) (lf 53332287348809) (lf 53332287348809)) (node (lf 69826975260759) (lf 127555697705016) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 963870386419851398) (lf 16107044931) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1466523) (lf 1135030259721961512) (lf 1466523) (lf 1466523)) (node (lf 17114587295) (lf 16846274670) (lf 17114587295) (lf 17114587295)) (lf 3449251)) (node (node (lf 8412526040113556504708) (lf 1144014369366392848) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13490495621) (lf 9371864819434403758126) (lf 13490495621) (lf 13490495621)) (node (lf 15638257831) (lf 6789041407241773760524) (lf 15638257831) (lf 15638257831)) (lf 3408201))) (node (node (node (lf 7231862348606289805445) (lf 131954482479120) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7010555477762724118670) (lf 8855401011470265925660) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16309215443) (lf 139651667968076) (lf 16309215443) (lf 16309215443)) (node (lf 16040943791) (lf 828759099465728036) (lf 16040943791) (lf 16040943791))) (node (node (lf 9961448974183116652550) (lf 1135014320024813612) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 93696104730989123407757334) (lf 123155906297886) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 680011) (lf 1071946881670430756) (lf 680011) (lf 680011)) (node (lf 1024123) (lf 129755660517446) (lf 1024123) (lf 1024123))) (node (node (lf 1286299) (lf 1080949679992307728) (lf 1286299) (lf 1286299)) (node (lf 2072765) (lf 8855247897879028072492) (lf 2072765) (lf 2072765)) (node (lf 942183) (lf 6051171642093026263048) (lf 942183) (lf 942183)) (lf 3473693)) (node (node (lf 22542605918217) (lf 16912449552) (lf 22542605918217) (lf 22542605918217)) (node (lf 8486466154191170060422) (lf 100067638165556) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13282160193960214593576) (lf 17181016076) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3359067))) (node (node (node (lf 13356032135) (lf 1008895937198424092) (lf 13356032135) (lf 13356032135)) (node (lf 12282405043) (lf 1008893184392364062) (lf 12282405043) (lf 12282405043)) (node (lf 16443285653) (lf 138554572243056) (lf 16443285653) (lf 16443285653)) (node (lf 141303419363505) (lf 1107982276497424422) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 3422724115) (lf 963870381587324982) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651925158) (lf 1144008871808172072) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956932425629850) (lf 138001058758712) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 9445872513899808129212)) (node (node (lf 10551960982613777399830) (lf 112155286634512) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564831) (lf 112161729380396) (lf 1564831) (lf 1564831)) (node (lf 1876069) (lf 6789140484234552836104) (lf 1876069) (lf 1876069)) (lf 3457321)) (node (node (lf 15772000427) (lf 900805692213231644) (lf 15772000427) (lf 15772000427)) (node (lf 128107668906183) (lf 9371954894725486215220) (lf 128107668906183) (lf 128107668906183)) (node (lf 1941613) (lf 972874286065451022) (lf 1941613) (lf 1941613)) (lf 3309923)))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 1138821) (lf 1138821)) (node (lf 130304007577765) (lf 7895990175650529263644) (lf 130304007577765) (lf 130304007577765)) (node (lf 12249124504285601153092) (lf 9298167919530025418806) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 139104396091565) (lf 1153022669609173012) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 13624500363) (lf 13087522846) (lf 13624500363) (lf 13624500363)) (node (lf 99517816152213) (lf 7527082316872943042590) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441649815) (lf 96766419492876) (lf 119311441649815) (lf 119311441649815)) (node (lf 1675407238955417652) (lf 15973351534) (lf 1675407238955417652) (lf 1675407238955417652))) (node (node (lf 47832447049751) (lf 13690830915) (lf 47832447049751) (lf 47832447049751)) (node (lf 417835) (lf 1144024264971190312) (lf 417835) (lf 417835)) (node (lf 6510338079) (lf 13154607172) (lf 6510338079) (lf 6510338079)) (lf 17249050849)) (node (node (lf 29140078370853) (lf 1135002771930857488) (lf 29140078370853) (lf 29140078370853)) (node (lf 581699) (lf 7527091332868290822190) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 7969876220142187741192) (lf 1892455) (lf 1892455)) (lf 3522875))) (node (node (node (lf 4630618117) (lf 107212852920336) (lf 4630618117) (lf 4630618117)) (node (lf 11142328842320922066958) (lf 9297978754052024352796) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 16040845455) (lf 8265105227498765598796) (lf 16040845455) (lf 16040845455)) (node (lf 13503521126143666995246) (lf 107762206408726) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 112711552835717) (lf 123156241842216) (lf 112711552835717) (lf 112711552835717)) (node (lf 31339772796967) (lf 7896125284738862252062) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101272279) (lf 747682760361295894) (lf 15101272279) (lf 15101272279)) (node (lf 140204310421719) (lf 1153051259327840312) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 3825393673) (lf 16912449603) (lf 3825393673) (lf 3825393673)) (node (lf 2056347) (lf 1144046255204073512) (lf 2056347) (lf 2056347)) (node (lf 1585320401457348696) (lf 2097403) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3244303)) (node (node (lf 56628003282983) (lf 1008918473160097808) (lf 56628003282983) (lf 56628003282983)) (node (lf 15369543813) (lf 9371909855430677545006) (lf 15369543813) (lf 15369543813)) (node (lf 16577781959) (lf 792724803277864972) (lf 16577781959) (lf 16577781959)) (lf 3342667))) (node (node (node (lf 2617434119) (lf 138551552344080) (lf 2617434119) (lf 2617434119)) (node (lf 8781505959783715618958) (lf 123155772080156) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14564352149) (lf 9371954913417183887446) (lf 14564352149) (lf 14564352149)) (node (lf 17114718383) (lf 140749300858916) (lf 17114718383) (lf 17114718383))) (node (node (lf 96217938911367) (lf 1080971124630487086) (lf 96217938911367) (lf 96217938911367)) (node (lf 105015777091751) (lf 9298239963929923944478) (lf 105015777091751) (lf 105015777091751)) (node (lf 1810635) (lf 96768164585510) (lf 1810635) (lf 1810635)) (node (lf 2056435) (lf 17181638744) (lf 2056435) (lf 2056435))) (node (node (lf 1286173) (lf 774706000279355408) (lf 1286173) (lf 1286173)) (node (lf 12684992669) (lf 7527091331768779194412) (lf 12684992669) (lf 12684992669)) (node (lf 1990885) (lf 8559928836122088685576) (lf 1990885) (lf 1990885)) (lf 3408159)) (node (node (lf 57727112241161) (lf 6346391615862070296604) (lf 57727112241161) (lf 57727112241161)) (node (lf 40136939708425) (lf 8265060178308352278580) (lf 40136939708425) (lf 40136939708425)) (node (lf 131957033582820) (lf 792716007318929422) (lf 131957033582820) (lf 131957033582820)) (lf 3318163))) (node (node (node (lf 2751602697) (lf 13087506460) (lf 2751602697) (lf 2751602697)) (node (lf 16308953267) (lf 1144001175226744862) (lf 16308953267) (lf 16308953267)) (node (lf 1098997070428668052) (lf 698140414741495816) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 141303419314353) (lf 8707691956389057855526) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 7748434236364146507923) (lf 918844280247222339) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 1135002771930857512) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321693) (lf 2056368) (lf 6510321693) (lf 6510321693)) (lf 14093884496544902529086)) (node (node (lf 12819095695) (lf 138546786926608) (lf 12819095695) (lf 12819095695)) (node (lf 17114325175) (lf 117659287601196) (lf 17114325175) (lf 17114325175)) (node (lf 7852630117) (lf 6789149491433807593480) (lf 7852630117) (lf 7852630117)) (lf 3506477)) (node (node (lf 1417261) (lf 10469310492) (lf 1417261) (lf 1417261)) (node (lf 128107668906121) (lf 138550545711156) (lf 128107668906121) (lf 128107668906121)) (node (lf 68727060930637) (lf 8560117990604973473806) (lf 68727060930637) (lf 68727060930637)) (lf 3178861)))) (node (node (node (node (lf 1138823) (lf 3391869) (lf 1138823) (lf 1138823)) (node (lf 6936768500368374268044) (lf 9297942725255005323292) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306960629957) (lf 138550679928886) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307497500845) (lf 1153011674626949142) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 24740152582155) (lf 1144021518340046878) (lf 24740152582155) (lf 24740152582155)) (node (lf 134702591025317) (lf 9297969747952281223198) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116066455) (lf 96767426281486) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664576181) (lf 140753059053672) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 100615985488007) (lf 1144026463994478659) (lf 100615985488007) (lf 100615985488007)) (node (lf 1548459) (lf 1135019264605519912) (lf 1548459) (lf 1548459)) (node (lf 15101321431) (lf 140750642700356) (lf 15101321431) (lf 15101321431)) (lf 3187075)) (node (node (lf 99517413499013) (lf 12080021520) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630403) (lf 100067235512366) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 118756383326216) (lf 7047274535) (lf 7047274535)) (lf 3195205))) (node (node (node (lf 11074084997) (lf 98966985670672) (lf 11074084997) (lf 11074084997)) (node (lf 97318524477583) (lf 9371846795140289593372) (lf 97318524477583) (lf 97318524477583)) (node (lf 130856783528078) (lf 9371909871923351961676) (lf 130856783528078) (lf 130856783528078)) (node (lf 140203907735783) (lf 17181098006) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 918828891447050372) (lf 138551552344104) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 30239992635415) (lf 9298077834343338311710) (lf 30239992635415) (lf 30239992635415)) (node (lf 123159866687688) (lf 1044920335768289302) (lf 123159866687688) (lf 123159866687688)) (node (lf 140204310323383) (lf 8560181070686570725444) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 5973155861) (lf 1144052856904466556) (lf 5973155861) (lf 5973155861)) (node (lf 4094074909) (lf 6641611587432091074604) (lf 4094074909) (lf 4094074909)) (node (lf 15101321433) (lf 140751984877656) (lf 15101321433) (lf 15101321433)) (lf 3490065)) (node (node (lf 127005875364007) (lf 1144026463994478608) (lf 127005875364007) (lf 127005875364007)) (node (lf 12027736542807803314182) (lf 9371954891426951331886) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1908841) (lf 972874285931233292) (lf 1908841) (lf 1908841)) (lf 3539277))) (node (node (node (lf 10134560903) (lf 878288799225069596) (lf 10134560903) (lf 10134560903)) (node (lf 16174686383) (lf 138548935098396) (lf 16174686383) (lf 16174686383)) (node (lf 16443482329) (lf 138552827412566) (lf 16443482329) (lf 16443482329)) (node (lf 1657386792662171752) (lf 1153040262869221412) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 783713206178758790) (lf 1135014320159031342) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135802102669463) (lf 9372080983420424912926) (lf 135802102669463) (lf 135802102669463)) (node (lf 1827019) (lf 16845684774) (lf 1827019) (lf 1827019)) (node (lf 14020088513050675347516) (lf 17181802604) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10478164998020038606860) (lf 918821190502694928) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4228309039) (lf 9297978762848117375020) (lf 4228309039) (lf 4228309039)) (node (lf 1990887) (lf 1153002877594271752) (lf 1990887) (lf 1990887)) (lf 3522847)) (node (node (lf 57728185999369) (lf 8264852999531353325596) (lf 57728185999369) (lf 57728185999369)) (node (lf 57730333745221) (lf 8265105214304626065460) (lf 57730333745221) (lf 57730333745221)) (node (lf 131957033566408) (lf 1153003977508569102) (lf 131957033566408) (lf 131957033566408)) (lf 3473761))) (node (node (node (lf 9195012228) (lf 86865915215902) (lf 9195012228) (lf 9195012228)) (node (lf 64325255864371) (lf 7895981169550786134046) (lf 64325255864371) (lf 64325255864371)) (node (lf 65426915254343) (lf 828747552714588168) (lf 65426915254343) (lf 65426915254343)) (node (lf 1153054011731837104) (lf 1153040263003439142) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 99516339626131) (lf 1080973874818842696) (lf 99516339626131) (lf 99516339626131)) (node (lf 3825655849) (lf 1135006070465789992) (lf 3825655849) (lf 3825655849)) (node (lf 1843421) (lf 138004279984232) (lf 1843421) (lf 1843421)) (lf 141304358953199)) (node (node (lf 1843359) (lf 819749693805658128) (lf 1843359) (lf 1843359)) (node (lf 1564857) (lf 123156845821996) (lf 1564857) (lf 1564857)) (node (lf 6778560549) (lf 828759097586679816) (lf 6778560549) (lf 6778560549)) (lf 3506479)) (node (node (lf 11068316684945203691532) (lf 6641602571436743295004) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 8560262138234951729288) (lf 8265042165009354391606) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 68726792233005) (lf 118756785979406) (lf 68726792233005) (lf 68726792233005)) (lf 3285391)))) (node (node (node (node (lf 1204363) (lf 3539325) (lf 1204363) (lf 1204363)) (node (lf 8707709974640019669132) (lf 8264952078723155656732) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062970472097464460) (lf 9298122893429356281928) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8855504637150434525356) (lf 972874286602321942) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 42333143965709) (lf 95668450738216) (lf 42333143965709) (lf 42333143965709)) (node (lf 134702322458773) (lf 8264961087021922041886) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076770979996205891734) (lf 1130493676355878932) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16980549813) (lf 7969876246530466807864) (lf 16980549813) (lf 16980549813))) (node (node (lf 819742003734659206) (lf 1144031961552699459) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1564843) (lf 1135024762163740712) (lf 1564843) (lf 1564843)) (node (lf 17114587351) (lf 16846094424) (lf 17114587351) (lf 17114587351)) (lf 3318163)) (node (node (lf 810742502000967812) (lf 963870381587218448) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 97926681079912863791333380) (lf 7896125293534955274286) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6912794663) (lf 8560262102494514708488) (lf 6912794663) (lf 6912794663)) (lf 3342661))) (node (node (node (lf 13221601413) (lf 117653516083216) (lf 13221601413) (lf 13221601413)) (node (lf 131403384971431) (lf 112160655638556) (lf 131403384971431) (lf 131403384971431)) (node (lf 12470512451469747699730) (lf 9371954907919625748556) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 140203907735727) (lf 792724804888477732) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1171471) (lf 963864884029186092) (lf 1171471) (lf 1171471)) (node (lf 93694038668630720082395158) (lf 117658348077086) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 761883) (lf 828752501791981604) (lf 761883) (lf 761883)) (node (lf 1144050111280365750) (lf 17181474884) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1261056277933637640) (lf 783712100156669968) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 8389107741) (lf 95669054717996) (lf 8389107741) (lf 8389107741)) (node (lf 17248821465) (lf 1108016360619688046) (lf 17248821465) (lf 17248821465)) (lf 3424537)) (node (node (lf 1035923583015338118) (lf 1135030259721961488) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13490512007) (lf 139649654702126) (lf 13490512007) (lf 13490512007)) (node (lf 13282160193960349040680) (lf 1153022669072302092) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3424599))) (node (node (node (lf 11208351879) (lf 878297595318222876) (lf 11208351879) (lf 11208351879)) (node (lf 3691421747) (lf 783713199668396062) (lf 3691421747) (lf 3691421747)) (node (lf 16443449493) (lf 9372026976508780085344) (lf 16443449493) (lf 16443449493)) (node (lf 141303419363565) (lf 11812519974) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 149534722342924) (lf 12080930868) (lf 149534722342924) (lf 149534722342924)) (node (lf 105015642742935) (lf 918828887084204072) (lf 105015642742935) (lf 105015642742935)) (node (lf 2056403) (lf 140754334040102) (lf 2056403) (lf 2056403)) (lf 141304224719085)) (node (node (lf 8117414155484147122316) (lf 1134993975837704208) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8523341871) (lf 109962706092076) (lf 8523341871) (lf 8523341871)) (node (lf 1925315) (lf 9076473698983914684424) (lf 1925315) (lf 1925315)) (lf 3162407)) (node (node (lf 1400875) (lf 9371657643955939688476) (lf 1400875) (lf 1400875)) (node (lf 12101460469257547055112) (lf 9371909858729212428340) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15906726059) (lf 792724803412082702) (lf 15906726059) (lf 15906726059)) (lf 3162467))) (node (node (node (lf 13422895238) (lf 810734798842003486) (lf 13422895238) (lf 13422895238)) (node (lf 64325255864357) (lf 9297933719155262193694) (lf 64325255864357) (lf 64325255864357)) (node (lf 103367511432038939215151174) (lf 16845438984) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577896691) (lf 972878686393663544) (lf 16577896691) (lf 16577896691))) (node (node (lf 10537312389) (lf 1135017070347386952) (lf 10537312389) (lf 10537312389)) (node (lf 516157) (lf 1008906378532012072) (lf 516157) (lf 516157)) (node (lf 2072797) (lf 16845832248) (lf 2072797) (lf 2072797)) (lf 9445881521099733975230)) (node (node (lf 319523) (lf 11543085072) (lf 319523) (lf 319523)) (node (lf 1548473) (lf 9372026947921477763116) (lf 1548473) (lf 1548473)) (node (lf 15638241445) (lf 1071953477465128968) (lf 15638241445) (lf 15638241445)) (lf 3424565)) (node (node (lf 11068532865973856010252) (lf 8264916049926136627228) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 12175328511995280900106) (lf 112162400469046) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 132507057873069) (lf 792716007721582612) (lf 132507057873069) (lf 132507057873069)) (lf 3482023))))) (node (node (node (node (node (lf 548871) (lf 3309941) (lf 548871) (lf 548871)) (node (lf 130303739125925) (lf 6715398554930970476572) (lf 130303739125925) (lf 130303739125925)) (node (lf 1663115) (lf 9371909859828724056118) (lf 1663115) (lf 1663115)) (node (lf 132507057823949) (lf 972874286468104212) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 13624254603) (lf 1080971123556745246) (lf 13624254603) (lf 13624254603)) (node (lf 93091568025198314593337364) (lf 8855220868584682405918) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441748119) (lf 1107970729612066824) (lf 119311441748119) (lf 119311441748119)) (node (lf 16309182643) (lf 14496956504) (lf 16309182643) (lf 16309182643))) (node (node (lf 3691241495) (lf 1008918477656555596) (lf 3691241495) (lf 3691241495)) (node (lf 516139) (lf 1080973869248479272) (lf 516139) (lf 516139)) (node (lf 1826911) (lf 1130537659237564472) (lf 1826911) (lf 1826911)) (lf 17249067249)) (node (node (lf 1400995) (lf 1008901980485435408) (lf 1400995) (lf 1400995)) (node (lf 2105521) (lf 7896017207143898185774) (lf 2105521) (lf 2105521)) (node (lf 16443547813) (lf 1153022668803866632) (lf 16443547813) (lf 16443547813)) (lf 3391803))) (node (node (node (lf 7158066364012550996100) (lf 3506559) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61026049777679) (lf 7527091322972686172188) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040681615) (lf 9298239987019668127816) (lf 16040681615) (lf 16040681615)) (node (lf 69826572574767) (lf 101165136543766) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 112711552835723) (lf 112155286634531) (lf 112711552835723) (lf 112711552835723)) (node (lf 9002857884217955877012) (lf 109961766567966) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510288983) (lf 1044920335634071572) (lf 6510288983) (lf 6510288983)) (node (lf 69826975162455) (lf 17181376568) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1543675913) (lf 16107724912) (lf 1543675913) (lf 1543675913)) (node (lf 2056371) (lf 1144037459110920232) (lf 2056371) (lf 2056371)) (node (lf 1843297) (lf 16846323828) (lf 1843297) (lf 1843297)) (lf 3482023)) (node (node (lf 1368103) (lf 1008916274136809488) (lf 1368103) (lf 1368103)) (node (lf 125907571875973) (lf 8265105211006091182126) (lf 125907571875973) (lf 125907571875973)) (node (lf 16577847527) (lf 792714907673067532) (lf 16577847527) (lf 16577847527)) (lf 3424585))) (node (node (node (lf 2617319431) (lf 1597456) (lf 2617319431) (lf 2617319431)) (node (lf 8781505959783715651750) (lf 117658213859356) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430134419) (lf 8855446079352376918102) (lf 14430134419) (lf 14430134419)) (node (lf 17114718439) (lf 11812503588) (lf 17114718439) (lf 17114718439))) (node (node (lf 96217938911371) (lf 810743601377476654) (lf 96217938911371) (lf 96217938911371)) (node (lf 101717107957927) (lf 9298167906335885885470) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608356753915930) (lf 1130537657895387172) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1040507) (lf 17181491270) (lf 1040507) (lf 1040507))) (node (node (lf 1302683) (lf 10469212176) (lf 1302683) (lf 1302683)) (node (lf 12685058221) (lf 98967589650476) (lf 12685058221) (lf 12685058221)) (node (lf 106994141370981130044981282) (lf 6124958618387998687240) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490077)) (node (node (lf 57727112241189) (lf 17046683664) (lf 57727112241189) (lf 57727112241189)) (node (lf 1646665) (lf 9297978767246163886132) (lf 1646665) (lf 1646665)) (node (lf 132506789404873) (lf 1153040261258608652) (lf 132506789404873) (lf 132506789404873)) (lf 3391835))) (node (node (node (lf 1122313) (lf 1008913529384468508) (lf 1122313) (lf 1122313)) (node (lf 12148170899) (lf 1080950779504033822) (lf 12148170899) (lf 12148170899)) (node (lf 1098999269854691524) (lf 139654083887216) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 141303419347177) (lf 140749300875302) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10134659219) (lf 12215148598) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 900815587817930792) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810525) (lf 108863463579718) (lf 1810525) (lf 1810525)) (lf 9335178535360133824700)) (node (node (lf 10551960982613777399822) (lf 123151745089552) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 2089151) (lf 9298077842039919706156) (lf 2089151) (lf 2089151)) (node (lf 7315726437) (lf 8560027915313891016712) (lf 7315726437) (lf 7315726437)) (lf 3375405)) (node (node (lf 11745452171) (lf 918820090991149084) (lf 11745452171) (lf 11745452171)) (node (lf 119310502125705) (lf 131953475846196) (lf 119310502125705) (lf 119310502125705)) (node (lf 68727060930667) (lf 1044931880103510030) (lf 68727060930667) (lf 68727060930667)) (lf 3178857)))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (node (lf 130304007577741) (lf 8264925057125391384604) (lf 130304007577741) (lf 130304007577741)) (node (lf 12249052438445024641036) (lf 9371954895824997842998) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 132507057627309) (lf 17181081620) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7453250302387237781643) (lf 1134993975838007326) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702322573477) (lf 7896017198347805163550) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804250415255) (lf 10403020812) (lf 135804250415255) (lf 135804250415255)) (node (lf 1675403390463279156) (lf 2097328) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 100615985488019) (lf 13691805772) (lf 100615985488019) (lf 100615985488019)) (node (lf 94905178124558540946620442) (lf 1008918473160097832) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8523604055) (lf 16845930564) (lf 8523604055) (lf 8523604055)) (lf 17248952545)) (node (node (lf 88255274378863047984037892) (lf 1144009971319816208) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 614467) (lf 7896026214343152943150) (lf 614467) (lf 614467)) (node (lf 7449944167) (lf 8560172030501967134728) (lf 7449944167) (lf 7449944167)) (lf 3350935))) (node (node (node (lf 4630683653) (lf 86865915133968) (lf 4630683653) (lf 4630683653)) (node (lf 11142328850567594852366) (lf 7527172387765978988572) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 130856783528134) (lf 8855401037858544992332) (lf 130856783528134) (lf 130856783528134)) (node (lf 140203907735787) (lf 1153029266813255702) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 112711552966797) (lf 123158389325864) (lf 112711552966797) (lf 112711552966797)) (node (lf 31339772698647) (lf 8265060166213724373022) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564384969) (lf 96767426347030) (lf 14564384969) (lf 14564384969)) (node (lf 140204310421687) (lf 1153052358839484472) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 5973155863) (lf 16913031292) (lf 5973155863) (lf 5973155863)) (node (lf 9224227824150015983770) (lf 16912449576) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 193520556818524) (lf 1044953871208480856) (lf 193520556818524) (lf 193520556818524)) (lf 3375377)) (node (node (lf 88859811120682653817520134) (lf 1080976068271767568) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412634141899923931268) (lf 8855446057362144362542) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577781927) (lf 91268860657676) (lf 16577781927) (lf 16577781927)) (lf 3391821))) (node (node (node (lf 4764917767) (lf 139646432993296) (lf 4764917767) (lf 4764917767)) (node (lf 8781505959233624260750) (lf 9298167905236374257692) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16443400389) (lf 131955757547606) (lf 16443400389) (lf 16443400389)) (node (lf 9372026984762366017710) (lf 8560118002699601379364) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10671480967) (lf 11678277678) (lf 10671480967) (lf 10671480967)) (node (lf 135802505339063) (lf 9372026940224896368670) (lf 135802505339063) (lf 135802505339063)) (node (lf 2056413) (lf 138000521805862) (lf 2056413) (lf 2056413)) (node (lf 2056427) (lf 129757942218856) (lf 2056427) (lf 2056427))) (node (node (lf 10478020865789331144716) (lf 783713199668314128) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 16980091053) (lf 7896026213243641315372) (lf 16980091053) (lf 16980091053)) (node (lf 1876163) (lf 1152999579059339272) (lf 1876163) (lf 1876163)) (lf 3440927)) (node (node (lf 31338833158153) (lf 6420178592157042720796) (lf 31338833158153) (lf 31338833158153)) (node (lf 57730333745223) (lf 8855355988668131672116) (lf 57730333745223) (lf 57730333745223)) (node (lf 1080992019110461640) (lf 6789077437138304417806) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3375457))) (node (node (node (lf 4899086345) (lf 1135014318951071772) (lf 4899086345) (lf 4899086345)) (node (lf 16308920467) (lf 6420241643651337650206) (lf 16308920467) (lf 16308920467)) (node (lf 1098999269451923604) (lf 738675560167014408) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 1153054011731837160) (lf 1153022670817132582) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1220629) (lf 918844288233209928) (lf 1220629) (lf 1220629)) (node (lf 1515577) (lf 1144009971319816232) (lf 1515577) (lf 1515577)) (node (lf 8389369933) (lf 118759068229720) (lf 8389369933) (lf 8389369933)) (lf 14093884496544902398014)) (node (node (lf 14966579343) (lf 139646432772112) (lf 14966579343) (lf 14966579343)) (node (lf 12819226783) (lf 9298122878036193493036) (lf 12819226783) (lf 12819226783)) (node (lf 7315693637) (lf 91268592222216) (lf 7315693637) (lf 7315693637)) (lf 3359023)) (node (node (lf 24741897609229) (lf 1134992876326158364) (lf 24741897609229) (lf 24741897609229)) (node (lf 1044953874296258756) (lf 139650057355316) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 68727060930605) (lf 8707691943194918322190) (lf 68727060930605) (lf 68727060930605)) (lf 3195245)))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 1204359) (lf 1204359)) (node (lf 8707709976289488486564) (lf 9371729701549977747484) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130305886822541) (lf 139650191573046) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127393965) (lf 792724803948953622) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 15944059559941) (lf 94560953106467) (lf 15944059559941) (lf 15944059559941)) (node (lf 134702591025301) (lf 7379517371482252951582) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061571270) (lf 828740405016592398) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16443662517) (lf 140753461706862) (lf 16443662517) (lf 16443662517))) (node (node (lf 118208171532423) (lf 14362001475) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548443) (lf 1144026463994478632) (lf 1548443) (lf 1548443)) (node (lf 1843423) (lf 13288824902) (lf 1843423) (lf 1843423)) (lf 3227907)) (node (node (lf 125906229502117) (lf 1135006070465789968) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663171) (lf 9297978763947629002798) (lf 1663171) (lf 1663171)) (node (lf 7986864231) (lf 127552476479496) (lf 7986864231) (lf 7986864231)) (lf 3227973))) (node (node (node (lf 13221568645) (lf 109964249595920) (lf 13221568645) (lf 13221568645)) (node (lf 131403519221927) (lf 7896125283639350624284) (lf 131403519221927) (lf 131403519221927)) (node (lf 130856783495310) (lf 8855446073854818779212) (lf 130856783495310) (lf 130856783495310)) (node (lf 16175194343) (lf 1153040261929697302) (lf 16175194343) (lf 16175194343))) (node (node (lf 918828892453707914) (lf 139651063988264) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 65424633258023) (lf 9371864810638310735902) (lf 65424633258023) (lf 65424633258023)) (node (lf 778333) (lf 747687708499165220) (lf 778333) (lf 778333)) (node (lf 140204310192311) (lf 118760409858116) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 5973155849) (lf 711654505045000208) (lf 5973155849) (lf 5973155849)) (node (lf 8389107765) (lf 7527055302971760164908) (lf 8389107765) (lf 8389107765)) (node (lf 17248821471) (lf 140754334449752) (lf 17248821471) (lf 17248821471)) (lf 3522833)) (node (node (lf 127005338427527) (lf 14362001424) (lf 127005338427527) (lf 127005338427527)) (node (lf 98531217821732469624815622) (lf 131953073193006) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731139051561) (lf 1062946278478807052) (lf 57731139051561) (lf 57731139051561)) (lf 3162451))) (node (node (node (lf 11208302727) (lf 89620666974236) (lf 11208302727) (lf 11208302727)) (node (lf 16174686381) (lf 139648446742556) (lf 16174686381) (lf 16174686381)) (node (lf 14832836757) (lf 139652339056726) (lf 14832836757) (lf 14832836757)) (node (lf 202317723713644) (lf 1153049058962374692) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 9346855575561) (lf 1008905279020367907) (lf 9346855575561) (lf 9346855575561)) (node (lf 100617327796375) (lf 783720896249823272) (lf 100617327796375) (lf 100617327796375)) (node (lf 2056415) (lf 972868789379727398) (lf 2056415) (lf 2056415)) (node (lf 14020088513050675216444) (lf 1153049062452035672) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 85837127663780156267462668) (lf 1008893184392282128) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4228309023) (lf 9371765739143089799212) (lf 4228309023) (lf 4228309023)) (node (lf 1892547) (lf 792716006916276232) (lf 1892547) (lf 1892547)) (lf 3178789)) (node (node (lf 10920724715757726105608) (lf 8855148809891132719132) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 48933166948361) (lf 8855401024664405458996) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449976939) (lf 792723703900438542) (lf 7449976939) (lf 7449976939)) (lf 3490145))) (node (node (node (lf 109960357789828) (lf 878296495940796446) (lf 109960357789828) (lf 109960357789828)) (node (lf 29140480991253) (lf 8264916051025648255006) (lf 29140480991253) (lf 29140480991253)) (node (lf 48934106488855) (lf 1130504670667014152) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153054011731804336) (lf 1153049059096592422) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 10537312403) (lf 13422362691) (lf 10537312403) (lf 10537312403)) (node (lf 3825639465) (lf 900819985864507432) (lf 3825639465) (lf 3825639465)) (node (lf 15101305037) (lf 17181311003) (lf 15101305037) (lf 15101305037)) (lf 141304358953183)) (node (node (lf 1843357) (lf 918828887084204048) (lf 1843357) (lf 1843357)) (node (lf 17248542905) (lf 9298167914032467279916) (lf 17248542905) (lf 17248542905)) (node (lf 15906709733) (lf 11812274184) (lf 15906709733) (lf 15906709733)) (lf 3277107)) (node (node (lf 11068532865973856059428) (lf 6715389547731715719196) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1044953874296258696) (lf 109963377180726) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 110016382146554406048989228) (lf 17181032462) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3375473)))) (node (node (node (node (lf 1335435) (lf 3359103) (lf 1335435) (lf 1335435)) (node (lf 8707709976289488437388) (lf 8855247889082935050268) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854107422429315212) (lf 9371909869724328706120) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298240007368015970476) (lf 1062946279149895702) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 42334217707533) (lf 107214061027368) (lf 42334217707533) (lf 42334217707533)) (node (lf 6936804533563976614036) (lf 8855256897381701435422) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798002144061472918) (lf 747682760227078164) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16443547829) (lf 1153029269094957112) (lf 16443547829) (lf 16443547829))) (node (node (lf 963857191810515078) (lf 1144031966183538774) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1564827) (lf 1144031961552699432) (lf 1564827) (lf 1564827)) (node (lf 14967038111) (lf 16846225512) (lf 14967038111) (lf 14967038111)) (lf 3326211)) (node (node (lf 1026919682631049378) (lf 1080963973643681808) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 11953940559313576148996) (lf 8265060175009817395246) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040927463) (lf 1153040260990173192) (lf 16040927463) (lf 16040927463)) (lf 3162439))) (node (node (node (lf 11074183301) (lf 123156241842192) (lf 11074183301) (lf 11074183301)) (node (lf 131403384971407) (lf 9298077833243826683932) (lf 131403384971407) (lf 131403384971407)) (node (lf 1761491) (lf 131955086458956) (lf 1761491) (lf 1761491)) (node (lf 16175194287) (lf 6789149506826970382372) (lf 16175194287) (lf 16175194287))) (node (node (lf 25839664226311) (lf 1080971124496269356) (lf 25839664226311) (lf 25839664226311)) (node (lf 93696104730989123407855654) (lf 9298122870339612098590) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778315) (lf 1130504672546062372) (lf 778315) (lf 778315)) (node (lf 1144050111280234678) (lf 8560262135479863541828) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1261056277933621256) (lf 810733698323546128) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 1548469) (lf 9371729710346070769708) (lf 1548469) (lf 1548469)) (node (lf 1153045214564942040) (lf 5239505895649074839560) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3375389)) (node (node (lf 1035927981061849222) (lf 1144037459110920208) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15503909063) (lf 7527091336166825705524) (lf 15503909063) (lf 15503909063)) (node (lf 108807456308923179341512744) (lf 118756651761676) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3473751))) (node (node (node (lf 13355835527) (lf 900827138327379996) (lf 13355835527) (lf 13355835527)) (node (lf 3557187603) (lf 810734797835272222) (lf 3557187603) (lf 3557187603)) (node (lf 16443482309) (lf 138553498501216) (lf 16443482309) (lf 16443482309)) (node (lf 132507192107185) (lf 972874287676063782) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 149534722342920) (lf 12080144436) (lf 149534722342920) (lf 149534722342920)) (node (lf 135802505322663) (lf 1008900880973791272) (lf 135802505322663) (lf 135802505322663)) (node (lf 1728667) (lf 101166881374235) (lf 1728667) (lf 1728667)) (lf 9445872513900345131228)) (node (node (lf 1302559) (lf 1144001175226662928) (lf 1302559) (lf 1302559)) (node (lf 8523341855) (lf 7896125292435443646508) (lf 8523341855) (lf 8523341855)) (node (lf 1925283) (lf 1153003977105915912) (lf 1925283) (lf 1925283)) (lf 3227943)) (node (node (lf 3154485291) (lf 774704900767809564) (lf 3154485291) (lf 3154485291)) (node (lf 119310502125765) (lf 8855446060660679245876) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040943819) (lf 1153012773601722382) (lf 16040943819) (lf 16040943819)) (lf 3195235))) (node (node (node (lf 13422895236) (lf 900806791725080606) (lf 13422895236) (lf 13422895236)) (node (lf 64325255864341) (lf 9371720695450234617886) (lf 64325255864341) (lf 64325255864341)) (node (lf 103366625961301253300994070) (lf 972862740790706184) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16443662547) (lf 1044936280431722552) (lf 16443662547) (lf 16443662547))) (node (node (lf 12147990677) (lf 1144024264971190339) (lf 12147990677) (lf 12147990677)) (node (lf 499755) (lf 12214255656) (lf 499755) (lf 499755)) (node (lf 1810589) (lf 972878684984377400) (lf 1810589) (lf 1810589)) (lf 9445881521099197104318)) (node (node (lf 352291) (lf 1135001672419213328) (lf 352291) (lf 352291)) (node (lf 1548465) (lf 138550008840236) (lf 1548465) (lf 1548465)) (node (lf 16443613413) (lf 140749300629512) (lf 16443613413) (lf 16443613413)) (lf 3359031)) (node (node (lf 97318390292645) (lf 8855211860285916020764) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679563) (lf 9298077847537477845046) (lf 1679563) (lf 1679563)) (node (lf 139104127639757) (lf 82473304375316) (lf 139104127639757) (lf 139104127639757)) (lf 3539313))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3162487) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130303739125901) (lf 7379481341585722294300) (lf 130303739125901) (lf 130303739125901)) (node (lf 1679437) (lf 8855446061760190873654) (lf 1679437) (lf 1679437)) (node (lf 132507057823917) (lf 140749300727828) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11476787339) (lf 10940039198) (lf 11476787339) (lf 11476787339)) (node (lf 101716973740197) (lf 95668115193886) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610110881991) (lf 140747891343368) (lf 122610110881991) (lf 122610110881991)) (node (lf 9224480056519836713138) (lf 15570698344) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5838725143) (lf 1008918479804039244) (lf 5838725143) (lf 5838725143)) (node (lf 516123) (lf 13422362664) (lf 516123) (lf 516123)) (node (lf 6510338135) (lf 140749837656120) (lf 6510338135) (lf 6510338135)) (lf 17249067233)) (node (node (lf 1466531) (lf 1080959575597105168) (lf 1466531) (lf 1466531)) (node (lf 1153025970829459632) (lf 8264952088618760306734) (lf 1153025970829459632) (lf 1153025970829459632)) (node (lf 15369543845) (lf 7305793433487435923464) (lf 15369543845) (lf 15369543845)) (lf 3440955))) (node (node (node (lf 1089541) (lf 89620666875920) (lf 1089541) (lf 1089541)) (node (lf 11142112669538808283150) (lf 8264961085922410414108) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 14966907023) (lf 138551887888456) (lf 14966907023) (lf 14966907023)) (node (lf 69826438324271) (lf 9076626829067826954262) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 95118293049477) (lf 112161125400616) (lf 95118293049477) (lf 95118293049477)) (node (lf 9002857885867424645268) (lf 9298059819944828796958) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5973401673) (lf 1130537656821645332) (lf 5973401673) (lf 5973401673)) (node (lf 69826975031351) (lf 1153040264211398712) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 3825393685) (lf 1135039060579942512) (lf 3825393685) (lf 3825393685)) (node (lf 1400987) (lf 16107044904) (lf 1400987) (lf 1400987)) (node (lf 1585320401457348696) (lf 16846340214) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3514795)) (node (node (lf 30239724216359) (lf 13422362640) (lf 30239724216359) (lf 30239724216359)) (node (lf 15369609413) (lf 117659421818926) (lf 15369609413) (lf 15369609413)) (node (lf 16040911047) (lf 792723703766220812) (lf 16040911047) (lf 16040911047)) (lf 3457353))) (node (node (node (lf 1543626759) (lf 138549404860432) (lf 1543626759) (lf 1543626759)) (node (lf 8781442908838841073806) (lf 9371909845535072895004) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14564352197) (lf 123159664394326) (lf 14564352197) (lf 14564352197)) (node (lf 140203773452463) (lf 972874287541846052) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10671480971) (lf 819750800632234030) (lf 10671480971) (lf 10671480971)) (node (lf 101717107957911) (lf 9371954882630858309662) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827037) (lf 140754334023716) (lf 1827037) (lf 1827037)) (node (lf 2072827) (lf 8560262136579375169606) (lf 2072827) (lf 2072827))) (node (node (lf 1269907) (lf 1134992876326060048) (lf 1269907) (lf 1269907)) (node (lf 12685058205) (lf 9297969755648862617644) (lf 12685058205) (lf 12685058205)) (node (lf 1892581) (lf 792711608869699592) (lf 1892581) (lf 1892581)) (lf 3522845)) (node (node (lf 31338833174537) (lf 1144052852273938448) (lf 31338833174537) (lf 31338833174537)) (node (lf 48933166964805) (lf 8265042163909842763828) (lf 48933166964805) (lf 48933166964805)) (node (lf 132506789388489) (lf 1153051256375050252) (lf 132506789388489) (lf 132506789388489)) (lf 3473755))) (node (node (node (lf 1140924423) (lf 1080971123422527516) (lf 1140924423) (lf 1140924423)) (node (lf 16308936883) (lf 10603528222) (lf 16308936883) (lf 16308936883)) (node (lf 990910679371776148) (lf 139654889193596) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 132507057856689) (lf 101166210285606) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12013707411) (lf 12214362166) (lf 12013707411) (lf 12013707411)) (node (lf 9076626847213796245654) (lf 1008901980485435432) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510321741) (lf 138001998282822) (lf 6510321741) (lf 6510321741)) (lf 2089087)) (node (node (lf 10671546511) (lf 131948911853584) (lf 10671546511) (lf 10671546511)) (node (lf 12819292335) (lf 9371864818334892130348) (lf 12819292335) (lf 12819292335)) (node (lf 7852597349) (lf 1153011673687425032) (lf 7852597349) (lf 7852597349)) (lf 3391789)) (node (node (lf 15772016811) (lf 1008892084880736284) (lf 15772016811) (lf 15772016811)) (node (lf 128106595147913) (lf 9298239976024551850036) (lf 128106595147913) (lf 128106595147913)) (node (lf 68726792478797) (lf 1107982274886811662) (lf 68726792478797) (lf 68726792478797)) (lf 3211625)))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1335429) (lf 1335429)) (node (lf 130304812884133) (lf 8855220867485170778140) (lf 130304812884133) (lf 130304812884133)) (node (lf 12249124504285601153036) (lf 131953610063926) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 139104127590605) (lf 1153040261795479572) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1155085) (lf 1135014319085289502) (lf 1155085) (lf 1155085)) (node (lf 134702322573461) (lf 8264952079822667284510) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804116164759) (lf 16845471756) (lf 135804116164759) (lf 135804116164759)) (node (lf 1675407238955302964) (lf 1098997068146311256) (lf 1675407238955302964) (lf 1675407238955302964))) (node (node (lf 118208171532435) (lf 1135019264605519939) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564861) (lf 1080976068271767592) (lf 1564861) (lf 1564861)) (node (lf 6376054815) (lf 1130531062973005892) (lf 6376054815) (lf 6376054815)) (lf 1157564759124345056)) (node (node (lf 88255274414891845003001860) (lf 1008905279020367888) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 680003) (lf 8264961095818015064110) (lf 680003) (lf 680003)) (node (lf 7986815079) (lf 108860778528776) (lf 7986815079) (lf 7986815079)) (lf 3547567))) (node (node (node (lf 9463472261) (lf 107212987154448) (lf 9463472261) (lf 9463472261)) (node (lf 11142328850567594819598) (lf 109961632350236) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 122059348295822) (lf 117661435084876) (lf 122059348295822) (lf 122059348295822)) (node (lf 16175194347) (lf 118757322850326) (lf 16175194347) (lf 16175194347))) (node (node (lf 774704907278172292) (lf 1335336) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 65424767508519) (lf 8855355976573503766558) (lf 65424767508519) (lf 65424767508519)) (node (lf 123709622509769) (lf 828747553654112278) (lf 123709622509769) (lf 123709622509769)) (node (lf 135805995245751) (lf 108864805060676) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 3825377289) (lf 17046683715) (lf 3825377289) (lf 3825377289)) (node (lf 1548349) (lf 17046683688) (lf 1548349) (lf 1548349)) (node (lf 193520556818520) (lf 1071975468972752984) (lf 193520556818520) (lf 193520556818520)) (lf 3408145)) (node (node (lf 88859811120685952352403462) (lf 13690830864) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630279) (lf 123156980039726) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 828759097855115276) (lf 15503777959) (lf 15503777959)) (lf 3457357))) (node (node (node (lf 4765048839) (lf 139651063988240) (lf 4765048839) (lf 4765048839)) (node (lf 11879702701) (lf 131951865233436) (lf 11879702701) (lf 11879702701)) (node (lf 14161584277) (lf 9298239994716249522262) (lf 14161584277) (lf 14161584277)) (node (lf 1974385) (lf 1153022670682914852) (lf 1974385) (lf 1974385))) (node (node (lf 11745222791) (lf 13087653934) (lf 11745222791) (lf 11745222791)) (node (lf 101717107859607) (lf 138549069316126) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810587) (lf 828753601303609382) (lf 1810587) (lf 1810587)) (node (lf 2072701) (lf 17181769832) (lf 2072701) (lf 2072701))) (node (node (lf 10478164980977407000588) (lf 810734797835190288) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 16980091037) (lf 8264961094718503436332) (lf 16980091037) (lf 16980091037)) (node (lf 1876131) (lf 6789068426640514777096) (lf 1876131) (lf 1876131)) (lf 3473695)) (node (node (lf 57728185999397) (lf 6641539521041959993372) (lf 57728185999397) (lf 57728185999397)) (node (lf 48933166964745) (lf 112162266251316) (lf 48933166964745) (lf 48933166964745)) (node (lf 128108541542600) (lf 82472901722126) (lf 128108541542600) (lf 128108541542600)) (lf 3408225))) (node (node (node (lf 40134926016521) (lf 1144021518205829148) (lf 40134926016521) (lf 40134926016521)) (node (lf 8929043885775664726162) (lf 6715389548831227346974) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1098999269854576788) (lf 747682759421771784) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 9445818464107210014896) (lf 127554489745446) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1946329107) (lf 963880277192015939) (lf 1946329107) (lf 1946329107)) (node (lf 31339772813353) (lf 1008905279020367912) (lf 31339772813353) (lf 31339772813353)) (node (lf 6241755165) (lf 138003206242392) (lf 6241755165) (lf 6241755165)) (lf 14093884496544365527102)) (node (node (lf 8191210140077751713934) (lf 783720896249823248) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325167) (lf 9371909854331165917228) (lf 17114325167) (lf 17114325167)) (node (lf 7852564549) (lf 8560036922513145774088) (lf 7852564549) (lf 7852564549)) (lf 3408175)) (node (node (lf 33538124849165) (lf 1144000075715117084) (lf 33538124849165) (lf 33538124849165)) (node (lf 972888033719779464) (lf 9372080995515052818484) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 62129722466349) (lf 9076626824669780443150) (lf 62129722466349) (lf 62129722466349)) (lf 3244397)))) (node (node (node (node (lf 1335431) (lf 3473789) (lf 1335431) (lf 1335431)) (node (lf 8707655931444491223180) (lf 6715425576528734748700) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1062970472097464516) (lf 112163608428616) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9298240007368016167116) (lf 1153012774138593302) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 24740152582149) (lf 94568939094056) (lf 24740152582149) (lf 24740152582149)) (node (lf 103915996881045) (lf 7527091324072197799966) (lf 103915996881045) (lf 103915996881045)) (node (lf 8191327264458147414166) (lf 10403037198) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980549861) (lf 140753864360052) (lf 16980549861) (lf 16980549861))) (node (node (lf 118209782210711) (lf 1135024762163740739) (lf 118209782210711) (lf 118209782210711)) (node (lf 2056381) (lf 1008923970718318632) (lf 2056381) (lf 2056381)) (node (lf 17114603743) (lf 16845946950) (lf 17114603743) (lf 17114603743)) (lf 3260675)) (node (node (lf 125905692565637) (lf 1144013269854748688) (lf 125905692565637) (lf 125905692565637)) (node (lf 1728707) (lf 8265042160611307880494) (lf 1728707) (lf 1728707)) (node (lf 7986798663) (lf 129751499767816) (lf 7986798663) (lf 7986798663)) (lf 3260741))) (node (node (node (lf 10000375941) (lf 112155286855696) (lf 10000375941) (lf 10000375941)) (node (lf 131403519221903) (lf 8265060165114212745244) (lf 131403519221903) (lf 131403519221903)) (node (lf 1071978770662473870) (lf 123158993305676) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 132507192058031) (lf 1153052356557783062) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7527046286980775231620) (lf 900827139401121836) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 65424633258007) (lf 8265105202209998159902) (lf 65424633258007) (lf 65424633258007)) (node (lf 761939) (lf 1130494776941264932) (lf 761939) (lf 761939)) (node (lf 135805189939383) (lf 127556503011396) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1261038683465875464) (lf 85764591550480) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 4094009373) (lf 7895990184446622285868) (lf 4094009373) (lf 4094009373)) (node (lf 15101305049) (lf 140754334580840) (lf 15101305049) (lf 15101305049)) (lf 3375385)) (node (node (lf 819750800901554310) (lf 1080987063388209168) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14430052551) (lf 9372026949020989390894) (lf 14430052551) (lf 14430052551)) (node (lf 62129453998121) (lf 1107982274752593932) (lf 62129453998121) (lf 62129453998121)) (lf 3359063))) (node (node (node (lf 13355786375) (lf 878296495806578716) (lf 13355786375) (lf 13355786375)) (node (lf 131953275027628) (lf 9372080982320913285148) (lf 131953275027628) (lf 131953275027628)) (node (lf 16443449541) (lf 131956428636256) (lf 16443449541) (lf 16443449541)) (node (lf 202317723697256) (lf 828759099599945766) (lf 202317723697256) (lf 202317723697256))) (node (node (lf 1224988445433233416) (lf 1008905279020490804) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 135801968418983) (lf 810742494416699432) (lf 135801968418983) (lf 135801968418983)) (node (lf 1826971) (lf 1044926383417786406) (lf 1826971) (lf 1826971)) (node (lf 14020088513050138345532) (lf 1153056759033544792) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10537312397) (lf 1080950779503951888) (lf 10537312397) (lf 10537312397)) (node (lf 8523341879) (lf 7527172396562072010796) (lf 8523341879) (lf 8523341879)) (node (lf 1892515) (lf 6789077433839769534472) (lf 1892515) (lf 1892515)) (lf 3309861)) (node (node (lf 10920940896786378440740) (lf 86871887822876) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 57729259970569) (lf 117659824472116) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040960235) (lf 6789140487533087719438) (lf 16040960235) (lf 16040960235)) (lf 3514795))) (node (node (node (lf 109960357789828) (lf 783715955963707422) (lf 109960357789828) (lf 109960357789828)) (node (lf 64324987412517) (lf 8855211861385427648542) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426915254295) (lf 891797947497889800) (lf 65426915254295) (lf 65426915254295)) (node (lf 1153054011597586608) (lf 891813893100847160) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 12147925139) (lf 13423370312) (lf 12147925139) (lf 12147925139)) (node (lf 12416639157) (lf 918834384642424872) (lf 12416639157) (lf 12416639157)) (node (lf 16980386013) (lf 17181311131) (lf 16980386013) (lf 16980386013)) (lf 9445881521099734106334)) (node (node (lf 15033680028) (lf 1008900880973791248) (lf 15033680028) (lf 15033680028)) (node (lf 1564849) (lf 9371954890327439704108) (lf 1564849) (lf 1564849)) (node (lf 16443580645) (lf 972874285662797832) (lf 16443580645) (lf 16443580645)) (lf 3375413)) (node (node (lf 11068532857727317475340) (lf 7379472334386467536924) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1044953874296242312) (lf 8265060179407863906358) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 139104396091627) (lf 1153040261392826382) (lf 139104396091627) (lf 139104396091627)) (lf 3408241)))) (node (node (node (node (lf 1597579) (lf 3383707) (lf 1597579) (lf 1597579)) (node (lf 1433647) (lf 98966515908636) (lf 1433647) (lf 1433647)) (node (lf 1062970472097415308) (lf 123158724870216) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 9298226494919463764140) (lf 1107982275423682582) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 42334217805837) (lf 98966985670696) (lf 42334217805837) (lf 42334217805837)) (node (lf 9002857885867424759972) (lf 100066161770526) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798001593970114710) (lf 828747553519894548) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1135041812513980596) (lf 7969885253729721565240) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 963870386419851410) (lf 15033172035) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 2056383) (lf 1080987063388209192) (lf 2056383) (lf 2056383)) (node (lf 2089183) (lf 15838961772) (lf 2089183) (lf 2089183)) (lf 3350935)) (node (node (lf 1026915284114751620) (lf 12214255632) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13758963909) (lf 112161863598126) (lf 13758963909) (lf 13758963909)) (node (lf 16577798375) (lf 1153049057083326472) (lf 16577798375) (lf 16577798375)) (lf 3211591))) (node (node (node (lf 13221666949) (lf 123158389325840) (lf 13221666949) (lf 13221666949)) (node (lf 131403384938639) (lf 9371864809538799108124) (lf 131403384938639) (lf 131403384938639)) (node (lf 1990867) (lf 9298239989218691383372) (lf 1990867) (lf 1990867)) (node (lf 17114718443) (lf 8560036937906308562980) (lf 17114718443) (lf 17114718443))) (node (node (lf 25840603766799) (lf 11544059948) (lf 25840603766799) (lf 25840603766799)) (node (lf 93696104730989123407855638) (lf 9371909846634584522782) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1007711) (lf 972867689868099620) (lf 1007711) (lf 1007711)) (node (lf 1112522164304265398) (lf 118760544075846) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 237595) (lf 819740897712504848) (lf 237595) (lf 237595)) (node (lf 1548461) (lf 7527082324569524437036) (lf 1548461) (lf 1548461)) (node (lf 843877) (lf 6789032397843495747592) (lf 843877) (lf 843877)) (lf 3391773)) (node (node (lf 8486322024707295297670) (lf 16107044880) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14430036103) (lf 7896026217641687826484) (lf 14430036103) (lf 14430036103)) (node (lf 13282128667113555558440) (lf 127552744914956) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3490135))) (node (node (node (lf 11208417415) (lf 918841536836894748) (lf 11208417415) (lf 11208417415)) (node (lf 7717953587) (lf 900806791724859422) (lf 7717953587) (lf 7717953587)) (node (lf 14832672917) (lf 139653010145376) (lf 14832672917) (lf 14832672917)) (node (lf 141303419363561) (lf 1044931881714122790) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 149534722326536) (lf 1144013269854871604) (lf 149534722326536) (lf 149534722326536)) (node (lf 135801968320663) (lf 11543085096) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056395) (lf 101166882185272) (lf 2056395) (lf 2056395)) (lf 9445872513900345131196)) (node (node (lf 10551816850382935736334) (lf 94560953106448) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1564855) (lf 8265060173910305767468) (lf 1564855) (lf 1564855)) (node (lf 1990851) (lf 6125057697579801018376) (lf 1990851) (lf 1990851)) (lf 3309863)) (node (node (lf 11745468587) (lf 783712100156768284) (lf 11745468587) (lf 11745468587)) (node (lf 128106595147973) (lf 123157382692916) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943787) (lf 828759097989333006) (lf 16040943787) (lf 16040943787)) (lf 3228003))) (node (node (node (lf 1006739467) (lf 918821190502998046) (lf 1006739467) (lf 1006739467)) (node (lf 64324987297813) (lf 7527055295275178770462) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038939215151126) (lf 1044920334828765192) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443662515) (lf 1062950678941237304) (lf 16443662515) (lf 16443662515))) (node (node (lf 12147925125) (lf 1144024269602144328) (lf 12147925125) (lf 12147925125)) (node (lf 499739) (lf 1135007169977434152) (lf 499739) (lf 499739)) (node (lf 16980353229) (lf 1130522266074546232) (lf 16980353229) (lf 16980353229)) (lf 9408965512754617893054)) (node (node (lf 417827) (lf 1144008871808172048) (lf 417827) (lf 417827)) (node (lf 2105533) (lf 139649520484396) (lf 2105533) (lf 2105533)) (node (lf 15906676933) (lf 101164197019656) (lf 15906676933) (lf 15906676933)) (lf 3408183)) (node (node (lf 97318390292621) (lf 94568469331996) (lf 97318390292621) (lf 97318390292621)) (node (lf 15772262603) (lf 8265105215404137693238) (lf 15772262603) (lf 15772262603)) (node (lf 139104127639725) (lf 1153003977911222292) (lf 139104127639725) (lf 139104127639725)) (lf 3178869))))))
set_option maxRecDepth 524288 in
private def p31723 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40561af82e4a02719842e647ed901e1fb221ac3fd09c510c621884d3086940462b7868c8f07207c3c1830c883f13e420f4fed8b423fb2118c2310659403e2a885caa01b145429e500b8cf61ae2791c3831e5d11be0c18f2288d711ac264846ea01300c403950078aee40162cf85caa00713642698494a00300bc0394fff805e01d27fbc39100763fda7d1c17b1f453ff62ea85f48df3175437c4ffb82ae02c27fcc5790b951e861198f668ebf1d7c3d04ff7882a0eb27f6c5791fd93fd628c84e2873b0e241ce4ff382ae00dc0584ff18cfe0cb216ec6670b950b5e16b82dd06591e6640787dd0a891c6e38d8798900f20344034fef8b420f7c7f54e51806e055c04181ff015d391672283851ca101160bd80451f4716647d14fed87be17227f5c5790b9d3fa6399874a9fcf079c196459782f6166c0d641bd830606f21dac38b0b2e11cc1da4fe5887a127a3b0c53b096511e623c87608f27203c3c94fe38d7a1afc2d28f7c8ebf1f2c3af4fad8b4a1bcc7d68fe18ab2193224ec3890ade0e721d8c38b0761126e24d84d109393f7e21e84989fbb19ec2c185608f271e4c1ce47e9806e055c7d444798f1a1fa42dd42e98b2e11e41da42e785ce0c641744fdb805e3ec2404c5770b9d1d76019805700f10306060875d0e5720243954fd9801a002408d4fd780120472153c3eb00f50a8e153831105453f560a086c50a120d743768eed02c53f4e28c83b709293c8e0318f229e5f0dbc7974123805e01cc00980b2823f048c00a811e9fa3060401c819a8c430ff4217461d81ca04022a4c6210a9218727e7c6c309da02747c085f303f23f3640b87698ff61da27e5c435085a02240694fc98b2216fa7e3c1dd04593f162c381a2889f113c2714fc3810202ba166c2cd05920cb27e0c09d1b813efe1b382e09f7b039408e4fbb8a8e3ee62a4864c9f6f027451b4fb581fa0a827d9c08101a53ec604080b28d833c34196868304dd1af635e85530d813ebe7448e8b0ca23a1a0dfc5ad037d3dfe1b08f7e8f170c343c7878a90470afc411878190161e027d6c5a50de61aea7d5c215043a07840584fa9810202c2343c43f0d0d1e7e3cf8801901e20027d3c18503c200927d2c6f30c993e8e15781ac9f43005c2b043b38b360e2c1d94f9f8716013c1da48038fe6200a7cec26306593e6e0c185a90ac13e6607381008eb71d6c3f24d0583be090a653cd0504f2329a7cbc64b01a610ba7cac5610d961a0427148138b3a172a388c0ef000e1d5440687108e43204c39087cf0a553e4e27486d087370e241cd479d901a1e720c6c17903191b4e36186d29f23014c03a46d18d861b4233ec6cb0cfa138a7c7c56907a616fa7c6c1df010e034a7c5c69b0dc102e629183710df902d605a800b01713e2627c839f08313e1e364851b0d6a1bea7c2c14106aa04140b14f838d2e1a442b04f81867217cc36b46e38d920d9428b87070df616941a184f70dc6175c7ba4f7d8a2e3df27bfc1df049e0922779c4ed0bd63bca7bec6c90e0e3dee1b286fc9ef311fc391874c9eef13fc3714f758d8e1b84371867b0afa15827b9c2530cdd01f60c080330b0a0a4c0d0407b80fa002403d4f718a5a1bbc7b7ceeb0f991cee405873a9edb0dbc37f4f6b83060b3c0de4f6986d6001222ec44d08ba138a7b3c1830b4606ea3acc2df0eb108e6043823901a53d96135832c9ec7098c1714f6182ce034c00d811c9ebf14c451d8f5d813a27fa7adc0e502411bfe36486fe900b13e4271471b8e3620127acc58700820eb27abc7cb0f313d560b3811b0036034a3acc67b0d7d1c7e38f8758811b052404649fd813602744fe4f5389ea3ce61fe84188e933ce43a44f518c460922394c7490e523d3e3e6852c9e9b160430d4f4b9c420e0c70c4f498d9206fc2d485ad0dfd3d1e2d681bc9e8b192c79f4f4381d2046a7a0c0e502353cfe1fe84329e7b192c79dc0d104913ce640f87cc9e6f03ec07a80249e6b03440ef82489e6713e42334f318f7e14b2797c6c90a3e192c37e4f2d830616bc0df47ef90121fba795cf2b18b218345ba4f2b8c1218545b84f2989ea1062793c6c70dc53c9640787929e4716bc0de4f218fde20243ca47b7903e1eda78fc7330f9d1d9e40a87668f7f3bc43e747bb8fae1efa391c7230f753c7627f841c9e370cfc7854ee58ef6202c3a046f98a8a3b943c840058d921be2000c005000215a41cd85bf1e331e4c40787e68feb1fd432a4f1783be09122e9c45109c517462e885470ba53c5677188189e27023c2f18f0a903b169435d47f5903a207c3fa47f981fe0ea423747258e4a1fe2780c3371e013c4677588109e1f0bac190824c9e1b06140c3832c9e17077c10c47db8d8e0d3430a86e48e7f1b0c3ed4733902a1cfa393c7270e651de640a87789e130e541cb84e29e0f0a1c77e4f0581da1a242344f038bda07e2780c4f10bda1b5a77fc2631dfb077c1a2832c9df704fc27881508fb713c436a475b901a1d6a389c7130fb615123b8c7fb0ee13be611687f50edb207c3b64ef781ca009277ac43d08d13bce32a86d70fee3bc640a88129ddf207c3a44eed904a1d463eb87509dd7207c40e4ee9811e0862773c34504293b9640687da9dc71c9c3a24ee1827e02640a98edf81b63b7639f88150e5d14c62988b63013625ea298c099013e26ba297c531096a14ba76dc4030859) (ReplayFast.packedGroup 6 0xa9487ac321042943ce18d8214a1e312f42074a518be62942877c3610491112622484e2a1db1a9c37650eb84b61e0a85dd0bb081543a6874840ca1c7438c09b50e98f5e1d0a3ddc7bb10491e363c68818a1cf16140ce50e5902e1ebc20750e38e661ce2870c21303c6185a86fc03f1ec143762be869f21b7156430b50d9807a066a86bc1030d420b9286ac5f31b8d434e04e80bf02ca434606d90cf8e621d3a406c57910193bde02c8ef6a19b039c13750cb8b3a197c2e550c98af6172a83fc05b20fd431e3c1876503f1431601c819ea17300f485c467f8cfe09ba84dc5870082426a861c1bb1dfe06f2860c03d0b0a0a6c0d050bf83d20cb2243c5df03d1120e243848309c542f61a0815aa1771ebc3d447f188461fc285cc57b216f0a440d050b587fe1782859c26305c942c62d083df101142be2d083e30b9d42b62d781ba831f00b413c818ea15716140d050a988b20a8a853c3451e1542962bd819e9feb10f47fa50a389f24092850c033205d427e0198216a13b168c2bd909b837a06ec0d08eff033d42662c381a0a12f161c0cf50958412067a849c0330335424628c8f3ea11f0ab40d6508d8a321252845c051205142262809058a10f01448005085806601ca841c60d0ce1420679c83fd098e10b283fc23f1e0141f61b482e48897115422547598b5a1d62230c39508c141ee10385db20cd41e61af8386a0ef14ac3c387cea0eb098c14e50738b5a06ea838c1e70ac13fee26884d90865174e1fe84051ff5118623085d2a0df12944da45b98fce16e2836c5510c2d41ae290816ea0d3177c833c08303d141962528c4ca0c70e0c72550618b3a15d432c85caa0bf0e046d4505d8cc2204a82dc4f920b30ff420b505786d60cb282ac52502ed414e40a900ca0a30a54232504f82ae0232826c02d0739412e27a8416a0930ff47c4504781ee03aa5f8c5670b7d2a8633d901c952b2a54550810517e12a56084810715291c56290836902dd030e38a80c2a08b15e41d650398c7a10c280bc263053d404e2cf85ce9fbb00b424e4fcf80aa01da7a4c59f20151cae7a48e428e2b1cac38a45c388ce136420c45c180aa3c0a29fc5c30a7e17027d1c57f20493e2e291816e9e1f1004046475f86ce3c3a2dec5bd0ad200b43f38f25073916f62b485bc8b2f169c1e143b387661d7c2cb4f818aea17227b0c57f07593d5626884d9085d3d2672481c91c753c0e11a8f018b5206ea40ac4c710293bce28a86209dc316bc1e1481f8b420f0a40ac4cb085d20361c8901690171b0c77947fb866e3b823fcc03720711fce2c98fa28fc70ce47e747e180b23d523efc0591ec11f5e0c18f488fab0ce478147cb80a201ca16fc05f05bd1f262ce901285bb15d416e47c787223f72174c38b05d11f163618f808f871b1c7c546e38dc63df236cc4f90ff1054609f815082bf05040af4165828205920c8c6c30db105e60bc8190831f05e40c74153827e054a0aac13f02a9053609f814c829f04fc0a7439987120e620b1c14102c505860a08160835f05ec0d746eb8d8a1baa378c6c50de11bb636286ec8dd31b14374478f8d863c0236ac6c30da91b5e36186d68ddf1b1437747538f1e1d4a3a3c78f0e8d1cd63c787348f631f5c3ea478d8fae1ec238ec78d0e391c663e587188f5f1fec3d747a78ff61e9a3b1c7fb0ec51cc63fd87308f4b202c3d2477b90161dea3c3c8150f0d1c5e40a87168f5b20543d64789903e1e223bec81f0ef909863f982608877203421d4785901a1e122a2c7e30a891ed63f085448f571f7c2a244c58f9213123d4c7c709891e263e184c48f0f1f14262443b8f6a10ea1fdc7ab07f51e163d483fa861b1e2418647758f0e0c3238bc785061909863ba8260800f1c5c00347158e2a001a38cc719000d1c7638e8006a087014c8004597809e165a7e2c1811f891a1e36586868767013c1d94f778d8e3dda7bdc6c91ef53dae02f8f6a8473016c11c40eb828e03aa0f4c18503d11bde36486f68df71b2437d46fd8d921bf20ddc183037506e60c181b882b7050c0ad41a38302068a0d0c181034106760c0819c833f06040cf41b7830606da2f0c6cd0bc11b8636386e08dbf1b1c36f46dd8d8e1b721e1c393078509be0c3826e833706040cd416f828a05ba372c6c70dc91cfe19d873e875b0e441d64f4780be3d1a407c51f101d1f762d587dc8f43016c3d04f8786d63e1a05cc6c901713cb60318f2c9eb30e447ac47db89fe1f6a820c32106360b8a7c7c0250aaa06ea3c9c43d09291d6e1e98792835b164c0bd875b035908760298f8e842f085c189821ca07f132c219503d80ae01ca81dc6510b7140e60ab8101206f006c05750358bae185a819c03507d940c6018902f80a601ca7fbc57f1fed40b61e2807a9dff0d9c77f47458e8a0c343eb8788a057015403942df81ca0b7a814c03500e50b7e16f8120a04f0b14196502587fa106a80ec5a520393e3e090800d00e51e4e01687931f1d3e8e0e48fa30eb71d6c2df4f4783060b7c7a3502389b2127a810c18305a216b40dc501f8a42117e1fe842c889f117c22747938fce0e242b48792a03b1bcc35c41bf80be060c16f81bea037055c0805019819200927b6c4f30a79203e3258f6c8897112c27147f1884e138a3eec39300c2124c1e1462b8c5615143f8880f0fb9405e01f83ad08be10d27b8c5091ee1)) (q (ReplayFast.packedGroup 6 0xc8c26e900509320bac64282b908ee300a01fc3e718de2a6401f8ca508e700f466a403f8f92199c2ba814709ae13740a2900518e600fc8288009023a12542d085ca807f0aa41f38575200a32142cc90b918da31f40a38143007e31a40808c8304e215c433c868d0ffe201c3548fed08e631da639c4d709ba05147a0811f00c2125254cc7c9099e137454c846918d3138426b90b1237d2e360208cd495331f248d5499b9a3e0e041f38b8d1532266c64c4a9998e62a6463f4b8d87ce1f2466a803d171a31cc634813318f92e365c68d2d026a34025c6c1d3193e04c467e47c987ce138426783810f92160466a820b0072010420c8cab171a08cc6544cab8cce403c8ec4b8d971a31fc63781c918e532a627087c919aa002426b91d48f930e041f384e109ae32941198ca918e62a643e48c7e99530f9c1c08ca50466138426b8ca90f923262654c3e70702329411984e109ae266c3e4c7c907c610ba652cca518da31bc0e08c72992733640e18cc28e371c6c8084b8d971a324a652cca5039a071c65a4ca5999e070c65d4c999a02074465d499b83a6266a649cd010396333a5c6c1d3038e335a54cc1cf03a631b24cdcc7f039a33023e4c6670b463e0223ac5810422067a1f3c3e700a6051c0a184d7099e0514674811d00f605dc1c284af0a790f9e8eb84750062477403d83e7238111d664c82a708ea0fa48d54475a3ae2e34657857509c2135c7e7807700a2015c23a87c9199511d665284d709ba125c8eb8323063a0b8419382ad1952090c6768ce5192611d454c899a995315d427084d70f931f2421b4ca59956070465691db19512e368eb8ca5197e2e34657ccaf193e04a467e4cbf99d232ce2d182dc971b00cc5c68cbf025a32a25c6c1c1171a32aa652cce90cce0fac2e84c99a3ae477c0198c99194a340466081c119ad329665281cf039232d2652ccbb038a333a64ccce90b82329464c8caf193e04a48e58cfc993333a42e08033039e32648e58133197d32966598ca5024e34028efd1d723bb47746808cf123b633040e0902b19ad477667491d723b647740e781c52056333a8eeccbb039240ac65a51db806633528ecc6670aea186a8ebc38119d13356105914e971b2e3466a51d59e0610ca8e8c4e109ae05240a280d3046e10b28e6c4e10286133c0a480b5015e00ec20b42338466016c78191cca38747448e151d38aee11b28e8cadb013227928e7c51102c9473627084d7192e10b28e5c4e109ae01ec1f2842ca15b13c419d86d6992f018c85645318a622512646cc97191a035463c51c989c2135c2194c9d828605140bb4b8d8252327254ccccb195a0c74191814519be0b841568a99017e2e328e3c3930859471633285caa38724dc4b1809f12bd470627084d7237f418421651bd8b46172a24ecd111a0612748cf8d38a1ff144487f5169807a45a28ddc0f1170525be04f896ea373156430f51b7807e18728dac5d71f350fce1c8839307e541460a38143099e13748288100a367163c2df51b18326084a8d7c5510c3d16ee32885ba96af161423649f793ee026c5ab51ad806a00c423351ab899e137423351a99a2a0f3c68c51a789d245d62859174a34b0e4c21b51a38292051406951a1820e05823e1c4fb06921f0a8cfc2930339467604f8152a33717e43028560a3330e5c1c98496a32f15fc2be8464a0730edc0689038a32b1b342eec5dd09c5464e27590f8a323043c08a8024a31f1424362813f09d61e1a8c6c43d095a119a8b4c29b22d1462e0f28248a3130e441ca8416a30f01ac06f518589d645ba8c1c4eb22de3c7c295518189d645bc78f852ca2ff1d24297517d8a5e036c8bdc7350fb145e6054815aa2ef13642698498a2eb05940fdc7490a5507de0fd82fd03ed45ce7758eef06ba45540b2862322e302ec21b50238a32408c21b4fd5887a14641db84ad1fa6125c35081031fa945be19b809902a545b675b8d9507963b02241c483085d45ae1a786e0a25f140c89751698b0a068a125c64b048f092c18d82468f8b139c39087c4a2cf182420b51638c76458a8b2d0410489458e1b786fc9fc313dc7f051618eda089a8afc5ad037145760ee87e281d71114075515b86863c9a8acc05b036d455e23784308fbb1f7477082e2a2ab0d7428886eea2a710140465151811e07ca8a7c581033d442607691089fc31c2c79345538aa63f828a6c4ed0dad452e0ee90c6a29306c417c4f5181763d428a3c7830eca07d28a2d13d0459450e28f8f7aa283017c0db513f8b02067289ec7510ee544ee0d38226a25717b419c878f013244aa0aac76b1dc6055289cc76d045944de0ce91358b0a1604372513383ba07e2898c5f309da0642897c34f1e4d44b627687c4a24f1d9c3bc9126a2573f340fd5129878210c2893c1f906160a12892c5e30dc9448e36d82169f7f06c47df47bb8c0e17ec2b0447f8f7611fa880c7f50caa12f488087f6a2431894377511f84c60a823c6c6a102060b9a205c78d081544762c183aca23706e47968645086144662d481b8a22f3bac3775115888203aa889c2130b020682888c33b09e2178c36b510f8db60852886c43d092d442e1de8560a2131a2415042bd834e0af2883c05b0049441631287f4a20717ac36850db8a96436a3fac7f50ddd44063d6840ea1ff0d7437690fd9dda059287dc6a7189943e60788150a1ef) (ReplayFast.packedGroup 6 0xc8466b5277886211bc12652759a0249ce7768162a1af340486b8162a4db148431e926ca4e3132426c841ca4df0624151526d81a23cfa935c187240518ee31d80b89ea345547a891cea417192c90552698d9a078c19642b382823bbc3b682b30f05479628891e489831304114526795821f5453a5151868e1b0c3b3871720a209648a88c34a4cb17b40ee81f4a4c72dc484d8a48a4c31dc4117521da43a2eb292fc0ad23f949761a2832d053a496e0c98fa6a4b3147c37e5151853a14040c4915102b5495e393876aa4ab2ce484d8a0ca46f48dc5a747d7819a1f5a929ca63229a2c5a928c1db0429493e27886d6a49b09643c1524b86b2059280cc0cf203149260a382651df9491e278833b24760542909c0cb2425491635a82e4a48703e48bc524185e6069c91fcddf22b2395a91ec1890539453605f83592299446e8ac911aa4773c5439f52398ed21d0a91bd09b144d48d651387a917ed48ce0c98fa8a4633ecc0048fb0a45f3b6c218922d818e07a2915c44f054148a627e8f08a0770d14101903a8cd3086c3348212a44f017c0dd45898b8e06542c44f219e4217d289cc1dd2272426a912c76d0e79488e07980f9004946f627c91bca4431a247dac3471f69487e1a283210516084a0acc345053e0a840ca81591e12158290ec0bf15811f5e0638024837f06fc3eb805b0821486e0d28f62a433315c5b990971495485e1908313064e41c290ac32106260a7a909c0c5004946961ca91a485bf0b7c1504bff97fe041c54d471b8e363f72908c29f054200f40cf520f8bda2d7a906c4ed09e228da905c36f2342077c0688ce51e8e0932904c34501fa13f40ad82110545481e20185e0a40b2b0485c8aaca40709940125201868a3bf478691ff84ce1582876c4f9073e43b42325139a2721cf2159c2270566057a63fc33909e231fc84d51fd8a02056a152c3e7054947ee34482a4a3f31cec09d516b8d6645aa8fbc4f9082d47d626c842ca3e700e415251f1848a47b412451ef87fe10040f451cd899e13848e6841aa0e33c34838832ca14b00e485251ed80b606f28f5c6890da547a6133832ca3cf0e441c983eca3cb02fc0b251e3834e30222c4c3a10d3a16228f0cbaf017e2b0a8efc54b0a8e1afa8e3c395238d46ae1a291aaa3bb01ac59051d780e60fc28eac01b02411a063408560a39702ec081906aa38b014420851c1834e39928dfc055036d3c1e0ef834519d23c1c10951bd873e105a8d9c08703d146ae10a82870659468629183710dfd467e07e815aa33b0d1428080ad02b60a4410b516b8d5a1582828c5f320a145362878164a2631ccc3d45121869602b410c5109815a428a883c0bf190943e61b4832ca12b00e484a50f18216143c0b150ed89b2105a869c34501fa02b40ad50b98bd64532858c08f2049426e278916ea12f1e3c2788f1522dd41f636685db0659414604e81f8a077055c14e50118c5e18d42b0500f84c641f2802c51908653fb61a28251032a077c10a4fe1813a461a7e7c3b7093518c631886370ac13f161ac90d29ee31b147b84d1189fa34427d1c35b224133661fe8cd898db16346364fa18ace46ca7c5c50f23413e0619990f88ba700dc2e9443b871e10ea130c17f04c10fee1c683fa8f0b0e343c24f79866e3452680c5111a0133c61ab8cf09eb7145479f4cc38a2a330a64cc33b19313cc627a902489bb169426e4ee18b0a467a174c3392261013602682e899cb148467243038b020c0a073c28f01cd34ee02090969a730d0c7f04d2f8a0645aa696c0631dc1347e0208fc489330d747778eeb0a2234040b186a10206126268cc4e70a593456277919c9a230f9c2c081a11a0703ec0ad4d0186ba1bb267ec33b09e21ccc778815122121cfa678c50d21d933b62888eef1dd6058c15886ec8f5313bc3d44ce586da03440b74cd99f46106266bc2651949333e28384eb0a55332e08b8714998713d429e4cc19ef2058a260ceeb0dde1bac26082b50f0532fe0b290cf01b932ee287810702c532d6252852e9967142c362852d1ee21f343118eef1efe02ec0b24caf8a5632b67b786ec9957148c1b886fa995318e405c4ca5848a09240409106993f0d1487a829e993313c40a94c938c1a0862643c3fd0cfe106a642c10502bd320e0a98c7f8e8e206c36b4c7d89de026c06d872d0e5e3bbc3d690f102c931de255853c8cff19fc2194c738c2a3dda637c72902c91ea604d81528cff3ecc02e842c88270dbc31d800488230dc47c542ab8556089a181c0390422068a161c4110826138a160c2c306060b0217fc30105fe1ea2073c0e70cfd31b62b2903a98d313e41fe8ff49533014c7ad46a980aa16b484d4473828e0524354419d9a3e33a41058581062a0c8c23982a10339266e643838519d1228668a8d0b078e346244ec1470292228c45080249137051c0a4889b113a0092403c0191f411ffe30b80ab0c31063e2b9818e8f9303c40a646a9830200e401244dd8bae1bcc32d864c893b3cc436b44778f7e1b5a01fc03f19d111d667881d319bd0f9e01c847485bb15d48e2403f9a3e266c1f384d705ba168401f862309c210b21f3c6670aea401201fd061196600fc2ba87c919b2324c6978d3b038e33541058b8d1a06009c0ce8d11233e09c41ea8d39093a19e438d403f8cce15d48de83e7007e31ac63787c918fa199c2ba84d7063a))) (q (q (ReplayFast.packedGroup 6 0xbcc0828d569b97372c37a80bf26062a6a97acdf90b954b8e2e5923f8cbe10c26fcc3451bf11ace6a386b31bbd379e6388ce303a633ca6e5cafb24f6372c91f82b11bcd497635692f104c64bd4356834525e2098c0a28c9700be059c0b4810d037615542d492e324ba0cb407f8fa6a5e70ff421b52e389be10da644c055191135ee03586251af51bd66a3923f0d67074c6f246ada5c6098c17092a905c60d142308387261e05dc0ac86ad2646338a356c34504c64c7a0acc34504c6050c93486a1115a22ac93d8a6321fe2c94364916b0d661ab437a9299032a4bcc0ac5323999a071c638530f84c60b840a28167021a044c9548b2104c60d149878d7319c6395c6ef81c301aa0cb472182031b5d4c3e131925aa5e715f410b525b868a24840358d6918e20704196925b1ac14b8e23092e325e64c3a990cddf0fc2386298dc59f0dfd3e367c68fb304314c3e5738b8f260701ac1798d72a5e7302469b8b20a5c711848058c8900a601448f08c091bbe372c1568ddaa3eb0edc28c842ca017322476cc053256d34de0d382f31cad32261a29009200201cc0c9829d0642084a230c38108c11dbe28c91f488c3317412a84611db2098c3b7900b070a322417285ad0376016c02a8d369a97350c6a481cf1a9534de13183451a6e172c6fcc1950aee0a7a69bd1e11bf132261c2900b18ba118476c876f04c60d1402f8f6703761554979817702864bbc644832d03fa4a947d34cc79a1234dc0e78cc69913342469b81d31911402e230838526063b64131846118ba1dbc9798385028a0d1480581131ece4b8a805c14504c60d1417285ad0376016c0b784d50a3a0cb40fe900b24294b8e0358d851b3e32240e7832d03fa359a929c5ad00b606ea3b7c263034a09541a28ae7163e1dbc93d8a6306b24b2c59286c9070a3e1c929874f0ee208bc113862303b64b8c7bd476f84aa2c7c0d28345070a05c44f3876f164a4c0e65580b91e8e41fc208476f84c60d6c3128cfd10421dbc7d1822f0a1a02ec6658b169db3118464b8255037244648af91bf036e45642d1805f261e4c6c1c280051db24bf681193029db337e497e921d017e2b1c8118625156e1a9c76c531b99b60e14002530fa5e211826fccd4d1bf2074c6f84461975e0d14987826308c209540bb82e30d424c6c364931fa532467a98ec62308614c6e62f9319243a43fc560531986b64b34561530f88c22c841c2930f18114c5e6f893131b094c3e1799317150601ac987531785e6069c736531380a24c4c03953158b96204c2cf8004a627002c0695305a61a4c14541806b26230bcc987c1051c523f646c25305a60a4bea986d2fd171d4c2e3119142a613326476e80d6a60f14441ae8e2902c60abc3a888251a014c160d392fca6072e3c5d28bb31506042e287835d19e2042c93952fd980e2a6c60692cb86b24b3266dcae7163e2bec5318b2506a64b32230c14525fa098c17182e1022e4aa41c281691642118466d92ca88c30d14131926905c61b2435986ad1e1a0cb40fe829d053e1a74230856099b70d1466d832d03fa0a7c97c8f490392071c6cf4cdb9912071c66d52fda5fa2eba871c33b21c63bea980c28b06594bb603592eca5ff0fe420752fd964230240d3838525f70bcc73652a9868a014c9548072a5f339b46b881cd1c814bde7718c98a5eb0b942d681bb00b641aa979c34520564aa60c992a8a5e306dc8ac805f20d54bbe1a2819301f20a72976c1a705e635aa975c6230df94b4e05392d2a5d316942a986baa3630d146be80550ffb46c403947358e6a1ff2973c2e30de31a843785261817e479431292610e9d4b966748efea5c7135c19652e180b23e32776c1df04863c5c05d86231dda473a96fc5a304894b760ca8c9ea5b744648af8004a5ab098c6b98ce325aa0b84172805520e54b5613181450226043496a52d980aa06f28d8d00123614b5e0ef8f3b0e1d4b56804925c8c8f191c6c252d3868a055c05092030539378e34a85609b6736cc6bb80d51bc54b4600980b0a59f03447bf52cd8c4a4794776ceed22a919061b78640a59701ac6c252c980d635f2963c50d1f454b161a281ff233d434e28090d29fb33f6481752c384a2077c79d4fed8c0e3fb279dc36d1e754b060538212a57f1d3c05f8771044d4af608282bea577035c95cc08f233f13f48cf52b780a241aa95acfa722a54ace2888f84a563017c81152af801206da956cf55092d274e4e98ab70f5231a455651fb9df61cfc07691faa557089c18582baa55300c414e52a797622b148838c0aa54b0994072829ca5034a0460552a38d6a1bfa950c7690e9d45163129144a53f29d48f28b38a53b0694173529b975e479456152998286449681d832c9e7718f479d419d899e44940ce527f8c4649fa94bcdb901aa37a291ed23d03e5191e8df8e6c8c83191c3209200a52b023c04e815b0a0230e2949c60d042d44a63248025203244a2948c51b0d7d4a3e14e832d0312076c0f9528d83ce481a8fad1f5092d48b61db83ee897f3bbc05f82b3097e05922efc32d0822177c9165253a4a62b9a945cf091ee94a261b78647048a16b48d041bf86e2148c88c81bf23414a1e36d82a2a50b18e492c5283834a02ec1134f778c123dda940cb23034e2ec293fc0bb1e7d42c627c90b0a4fb292c3d48c36a4f72b9c05f8a62a4f30edc2184cd78632) (ReplayFast.packedGroup 6 0x1d0c3b481f30faa0624603829f06a649329a6d32302994d2e09f86c306764d2c04c81dd21361cf43a1876903e6062414f82590f064a14998534b81e62b745a7806b26930bcc0d38646a4df03b4937534780763f0a9a2c2f300d604da9a1cfb300123f0a9a0c69b26694cfe62f8c5706b61894116528f84b24a3a99ec06b15cd4cd699a8a4a85d30ce41748fcd20a14cee344923aa673148479f53378a3a045c0b75335a6661a2491d8c5ca66703cc5b953258d8a4c92998c35306b63032975c3591dde1db40b2822d0a0a4baa997ceef097e4794606501584c64052996c36525094cae2d686baa65317b4369530396ee29d49658b70a37f46fc8f281a5260548ee91d909aa64f0d943828386a64b0aac8f25323a47207ca155c74b0e9e1c5c3b882aaa63f073c72f52998e8e4a6298dc09926114c3e131846124a60b92983c35906b62b1a982c36525ed022626f8089080642fa981d13d044d35be2be85770cd935ae5ba80991499357e6b58d5f039e35ba97ec4330c6a15848cd8583082d4bee26d84cd08cd4bde3829284a4ab2ec45068b3924aa4bd604c87430ed207da971c73d06b63bbc8f252d78ed207ca96ac5231e114b462ce931aa2e31eb4398840f01b60fe48b84cc18a1e3302880c35b0c4a440295bcedd01bd4aa6800802f25a14a5e028805504854a26190828d0429496e1a282170536056a879c6c7195602e429185a525153226384860b21e60e1a079c0f3070632228e2d02f256e01ca359cd7d1cca070c72540f381e61b1c3598c9d1dfe03cc1a286b306c2093c1c3870303be1b1c92d818704ce4a2494b8171255208fc2d481bd0032017c8e2816f236a131c96a8214a5530d141b0824f070e1b1c92481df1efe47c42aa92a8a52f1acc1b0824f01e60d141c3870325121b1c92d8267030e49240ef81770a064b0494b85a9037a006496a82150c2246d296ac267068a065414691b50dc94b061a2819325814a260ef824301a24a22954d2130326084c10a80ab0fd24a1a94bc24f03be0d847bf91f10aaa4062944cc5f24eb1ff4561525b83be0d148d8cce906591ace07986b31af71c0c3e146b396421acc1c28c898f8603ca37ac2f318111ace07983450d6605141b183870e121bd41319269175e46c4644923518be35ec62b52358b5219328d8c6f504c611849548113021a0514490925b00d64b5237acbaf18124bc469b46b381e61b1c1a291b1070e1c240bb81430dea098c1969275191208e491a86b2a4eb317c8df8ac2a3630d7c079817706f244bc30586f5a61a46c40d38ac305e61bd472b51b197662e3c8d88a82a4e7147c37e86fb0c7e45aa930c3450d32184436f52358b464bd28fcc013036d46fe288835d04c60b8c23086a1020649d237ac1a51e5a06e488c915f22b206dc8df85a300be1bd405f92fca3630d5462b8baf034e49821a8c09b029d03ce079836106a13bb619d87a89bbb188c8aa4dd3a3f21d321a8c0f306ca0d426adc33b1df5324e1dc843086a303cc1b980f306be0d4479681a51dda06e488c915f22b206dc8df85a300be0d7c1b18d5b06f2324a6adcb8f15f62a6c05f86f49927324c93d8a63020a374a649cc930dea02fc8118ac7156e01ac6ad4c9395064c0c5734351a3623bb4079836306be0d4418d8c5d068a37745c78a9b181a02fc8f2874b0e9e1ccc3988c9315f60d1403592ba9927289c19d8c99192648d292ec7bb1c2f481c2b04c93811e324a6eec0f306c60de41af8ddd01e60de497d80f306f20d8c18c81a715060bcc03581051c524aa46c24ddda4f6298c59290ff020a385c3f08ddd055e37c270bd3071c2d46c6079836306be336c1bc93049ddb0ddc0794d5b8d4e04246ad4de785e63a0a3abc35d0a2249cc8aa40f381e61d5c6f3824f03be2c8403591b09bcf0e0c776834501e6093c1c38757030605dc0a18de703663bfc364870f1fda248492e4de781e63bb4127875719120d141c381df21861c3c590863d1efe47c402d85a315863024179810500d6355c6f392490235497697286cb0d9a1582861c64b101e16b48f84eed868a03cc12783870eae4b5c0a281df0d924a2477f90c323da017c208475781e6093c776875701e547ee1e48d8e8eaf077c12180cf03be1d5c92e4eed87060d14079824f070e3bb478b51c58012004c1a28195042a084c30980b09ddb192c31e870e8ffb0d747764757868a1ff2230c26305c103ce23080f30eae413617b91bf0706497276cc0532389380619d91fa8eaf03cc23082f707061d5c7008b2100d63b645c78a9b017e3d5e6be80511bd13b660358baf23c2069c97180511bb538061c18e009cb301ac76c92e29c77023c97b4e019db249723abc46101e60e0c17b9297164230240f5827100d62ebc0d392e31c76402403d80731c020f1401380351cb215cc0bc87571eae4132641c33b09e2320a971c1a71ad14a6640d8190a52f064c039925da5922c826fcd2971af9372e7758cf08d5b1f5c835415981ee1f5a079c6ad068a11841c38c9724ba32246e5826301e6168c6fc81bb00b64b8a079d25d08c21ab41a28177070e32246e5826301e6016c02f82e502b21ace8f086b281e705dc1a28c891b96098c9778143192e06ec2aa85a91642379c94c832d04723e9c079815b098e132c21b4dcb834a06e48af81b722b2168c02f8dcb15ce2e3c541930380d6)) (q (ReplayFast.packedGroup 6 0x4bc48e04191887a11b423484ad1fed015691e8baf01e6064402a87090e064c0c0ee930705d22b0a159c74d0e7604e20c8cc5d097205c4159836501e6442c5d786c9068e4ccc0ee8339097e17b40c884bb06a62a6c1318fcc89770ce43618347233e023c9338769102e1b5c36984bb0d1241f486341918bda0ce40ee86c3068e050c0a080bf06b2064440888170f061da46f7419182820ce436186d70da612d434481650e961d9c38b8259032112fe19c8baf03ba1b0c88582b309720d1c560921d02820d6425f8765233e03f46f6915104c61d2c8838c06897f0d640a08eef097e1e0c8a6815f180e0964622810324893f368cf8fb51bda3f348f5510b80aa1c141594907886610c4201910a920b24144838024a47b05c425c42b3897205c491e82b2a48344540cf523d84c612e490dc34701e646fe8df919ea1af14441ae90d6a37f0d1c8b0c157218b4454862829ca28b44b47e693408567317402a8385228a12e41a380f30d862ebc5b98339233e03f404781dd260e12e41a3814318be478494d8ac318120acc3a58141264a1d9438b8ce3251d45161bc8054a1af3bbc77590d6a22b0a742c282a0a1f31a8424f40898a4210c4216816b011141f612c8fb4a02b01840904def84b2467c6f6c347011e055c91e4de78fae099488a4cdb87fa10cc31792fc990f178c81246eb84c643e2260c66f23c901563e1805485d302fc62f933f227a47920c8c29f065a06240ed81f480ab03cc02a84b9068e06441b282b584ae0e1a0c8c055097205c40798c8703222ec45628c6118b2077498380bf0569064607984b9068e05c402a8c8703220ce45d781dd05d22b04563862519b613043b28dec89834c1c3618eeb0eda13043758229261a1a8490d4cdb8c4a077419c86c306320d7c14f8a9b031213043b2926485d312e41a3817100aa03cc66d419198ba12e40b8805503224ccc19c8baf1bce2b042f682e89bdb4ae493342e9a6160ba45604de783ba0ce41b28689017e4bac408932903ba0d640a083391bce1d2c07e91509bcf0d64883914d180e3e1c622419180aa12e40b880f3190e06445418ac515822b1c19c85ed0c4a0ba68f588170e4a19520c8c0f3097205c402a8c870d12379c0ee9307017e40540c88c6118b20ad68a291e4832302fc98380f3190e077434484b9068e050c15a826303221d2c3a78ef10ee2089c0d282e30d420ba487f8c5a85d30ce4344932883230ce405f81dd23ca05940af8c5b096a040c2f68461032206948b08810856b321c19c86c3017e4c1c0ee8141253e4c343a5874f020a0aac38b877104b2089c15a82e90afa41f430c42e983ba4c1c11686230d120ba471487e11b9a37bc6f6811f0bda146424992f31869405605f8171260e07741af929f0e9e1dc4116901518c2189462c501582e24c1c1af929f017e07740a086c306724c3408282ab06ee4c826f3cbb117662eb419c851106ba17b436988111dde3bac95981631a022e3c08186a12029336e12b838706be336c5738de7171d336e05f8cdb24824c32643d3031671015699680548cdf1d441864055990e01548df84b9068e05c454180f314c6353403582630cdd46fe25c834702e2321c9998055028203cc6a6825904c62ebc0ee9307253e4a043a586c306721c5a6a6c29f0b02484202ac4b902e20154561466fa6922a6a02acbaf017e12e41a38171260e4ccc0ee8c8701e619bc02a874b0e9e1d343b88781045a188c6a68263053e48442bd866c9a9b1d9c05f81dd028212e41a380f325021b0c19c90510e2e46fc12c829f054234ec0ab841e80ab02fc8f2815f253e2c94081826300d6118498782e50b5a06ec02a8d4c8cdf2ebc05f84b9068e05c4983933303ba321c079831906be0a7c908929f0af61d3c3b8822d0c460ddc3375341813a17cc0fb52bf8e9a1cec09b4c87a65a321a953c06b1645321e64385e309722ebc1a38171266607749538ac5067247ac40b8769257207e2953c4b9068e05c45d78c870bc64ccc34492b9017e077498392a7067207e43b287691dde205c0b284b503214aae1a392b8a37f2c348df8bf6a53f47948838c0c990f12e41a392b9190d46fe08281a705e64aaa643d32d01e612e45d7868902e24a7c95381dd05d24afc56184b90a0203cc94f92a70672077498380bf265e0d7c8df80d70e5a3bbc3b68165045a14143118c86a37f02fc03591bf16494cbe05f9307265e2c84396806b01ad4a9e9838ac518c24a9c59152bfa60e30ec5568b0d254f479405f9330a5032b149539281257d4a7e9838a7516ee2b7405f929f266301ac86780d6897312e4525526f870e0d8c0bb47d589fe182437244b9827e1f541a4934126b22ebc9ad870326660cdc04c81dd24de4d3412c826326621e0c36284b918b645bc3a187692266178c2f786e509fe30ea880c4ef013644029aec6c718d14d6e3e187d4a6b31f549abc7090f854d5691c81f8a697069417144c186b61db426047d58faa292a851c5e321451f5662e8baf26960cf49a09333013207743ea826326994d4e1c28e02a6974d2c62e526f866e1cf43b2814d24de07ca9a6c337053e0a840c480ed26994d4691c814ca6972ebc19e813f26821b0c19d93330132077484d873d0e861da40f98189053e096418c82630f064cc4382934aa69f0264926c1dd03e51f560ee8099066e04fc361909b0e7a) (q (ReplayFast.packedGroup 6 0x34de8b0838506f205dc9788d36a66b03c46b991fd26a534de69b8baea2c34584590533383be48de1b6910aa2c345840028361070e093c91b8be118162dd46b582ef03164ca2997c0f125020532994cdbb1fa2393a91bd16106c20e1c127907d180e48dc97a825b000a4ca46f78f3d21263612994c005248a4c960c59298a48b37849225299866a4a6484d52f5800a4c9291bd329180f00145e08a27180e2d3c91b85ed03164bd2994c00505de4c9650d8b41212e2f7292ac00524aa2e1a84cc04121314a6607892818e821dec14052559672062c92a5161981200146f9916124ee069c8ee86469f3300c47cc5277941a4cf4922c0f11b0a382c8fed009006200540805161800a2e1c0d3806b0c8d41f61298361070d3cf64fd818b1c9d37ce00282f305ea2f026a6c361049e0e1a670c8191dc63e0266ec00d002a01ca3a8c4f106764a6464c46f58432085401c90aa8da7007400780b08d1f00e401b829c8d17302462f86a7188d150634785410d151a4e1b68f3c83db18f4068836d24ed03ce0358a62800b00143698750800b00143a8930f01e503e602883f081e71d4407981ed01f119be1a48d4d0dc90ba66f98dbd01aa364a0f7c2a1007a0a7a0f6c34904c61a6c6a6930681f34c441c28751000a0d841a486c7193a3c3407986f519c23374174850302e24a0434986e51a9a0964190826704ca1a640ad8daf051603e404e8e4303de07b4337860f248919be5568bf718760d5433792b28d33055c1f382a28d2703cc3a893110dea0e1417481712502140c002836106921b1c64e8f0d0d261a6436d907d02ae45849a9832104ca47f425f9245a64a09247ab80190c8547f609193211ae6046c922507d82b645a494742e98ea24c4437a80f3070a00141b0834902ee4ca483e8daf05d213fc8fe86e4a6531a6c3a8532592424062990c013001202ca988c7c30ea14c3e3818f2ea61b007c00880aea61714441ae8162a60f0d2434d84fb0dc933b61ae8ceca39f0d748e753038b8a0ee41f852fd89f2107426c846c8deb1bd459051db8c7a3cfa3a8cc5d23b600143a880f304a605c490c4d71839235c2118c1450d9208c405c52dba09a15828edd1db04c605dc07982f7237d30d62f98c349e8b148c0688f44a47b07940518f0ea3b71d441c0838523b62c8c37a8ea4a3b700143a8825323b605c491e51dba3ba1d441c08385000a094c62b80f325b617b40bb8b210dea3614755854923b612fc72780732056014402b8e6d086207148308ea8a5b703cc53a8b4f26222b7295dc57b0aee0a8a956c3b7238314649564751a3820bdc3a852658afa187a8f9c0d1219d1d468e0800507063cbc3a851578212041455b4fb78c4602ec1234751964201ac0798fb702e247045b9837b0ea20012867c63d048d3776867815e8ea32c8462f8c0915864acc082874f0e9a1d44398873b104a4d14076926501ae02ec6ee9151a2ae091a2acc5590aa21afa7dbd1c106e600140bb915123820dec1b98383000a03cc99a8fb7090e36e27dbcfb7006e47ca95cc4ad087a3cce1cf8f3283330664151529f8b5a1afa8f4c6f323d1499e0c281830489486e13191bea383470493382632435431e80c90c6a537100c7fa52918a361bfa947ce7f1c8607c46d751bf868e46fa940ca75169e04146f091eaa1fb45541ae851121f949ee0e88d72a4cf2c8437a8e78a483490414e5265811e02740ad8501186d316e2888cbe9583301c62d82b7158147ae6b98fd91c3147068e08c5c9fcf1b347f351e984760b8a8e0d23d000a18f48f5800506c20cf40bb826301e647a434482a1053e48440c0803d0a9a47028f4d1e9266547ae8f58c5ca48b049470c52439bda35ca321c6430c9215828f5d1eb247b03cc90c51fda2a235328f5cc5d266600141b0817701e647ac83e91fd1495487621e84ad09f20e7c23251fd813231fc6d785f30dea49b458651eb8d1247a691d8a4a856f3bac6ee86c506aa05047778eeb239e0adc05d878303b609228e0c0d119ca462c086c113021a00928a8c321221703446728f5700be090a863c247231606c401242b786ae144468082b702c541f67e68fb6a09b1b2c8f44fcd806e00e41514f579eae09227dbcfc3015e004c0f2918b1eaf090c72cc5a90379121e5b9809914950ba617489fb01362d7a043c087090d37be03589e69bdb40040178013015d37860358adc953701ac57d473581be1cd432a48179aea378406a8db08fc702ec99b40558a06050c89790f30bae02e2002c00500aa1b4e1c187c285d302647db400585d205c400244bf8a020d1c92144b9a01240040ad400585d2015407982f706e60e0c25f92db175e12e40ee8005158a0d64940400583ba01541c1837305ee0d1c0028a9b15f602fc03592eb0e5a4aea002c3390d86077402a837307060bdc96d86c901e60d1c0a183530da649ec53192eb0282441c3b2874b0e9e03f482887170ee22c3412c822d0a020cb4311815b010607a47bd80050ab2154494846d387060e048e044b987060e0417b84b8897f03cc02a82e907060e0417b834716422dcc5d781dd260e01ac9408339209a470454d80bf265e1f8c6be8f57011e30dc80491fc89771ccc8b744b9969e470456e42e980aa05dc07982f707020e0c1748363175e292c6048b2125e2026403581a71cb236ac8008d6885d30d8c59c8b4f15ba) (ReplayFast.packedGroup 6 0x30d69948e4f1d56023c86c929502b6140461a4eab9d5644fc7275353a1ce44fc36f52bfa57e058a997cfd1033600cc69f4d6b964229345ba8d6b1816062c12d82ef06664cba732c2251cc94d3e1638ce4889f0ff4227841c90cb0db443244998a3212629a6c14318d14d2e08b8ce4a69300ec7d8534589fa3fd27cac5ab1f294d063a6878125794cfe0ee83310e2d44863069120a57b096c17892bc850b03b41425319a6322eba99ec2f10509483e3a5874f0e2e1dc412c934b044d30d661a85eb241d30d661a8b7098e70d346395337869a0cb299ac01d002e034a879c3710d92051478690f2a64b13ec99242bf85e20afa992c33f06ca1b240a28f0d0e0643ce8ad85ff21e54c6e0a28c68a5e3178c10b50eb86a643aa973c33301e24a069408f80a54f147c2b0916b0c8a1bfa951c3fd09f2138c33e844d0d3e15f420e50f1867643c2942c03702011a16342844504dd49f61a686150dea1f6a117c24f06c20cfc117428384b60a0a81fc4c7207d49de615809b148109b6365826d0659495600d800d016149167778eeb056d490e19f860b0e1248e627d8f26a4330bc414051e9866a42e28b0c36322670be41c347e38666315c61b927d01361cf43a18eeb0e624b1c06d87e3188d442e0a286c70a4213fc1fe84e31e121f6c30a8441089a3c7405580a5021a1ab2871c5470c99208e0848822849b3bbc77591cf22aa02ec311824ca1470e0c6d74f998cf61aea7a8c5e322b53b96772814c9e7b0dac9514f3b8b421582789c4ff0c12409277dc70119513b667758fa29a2b44cc91c8d148eeb1dec3ba4def8e8a05326f0c2f101e205343a0877b050a1a2427d86e09aab0c848f44c7586aa1df477782bb02be069405d82429583023c8514087847a021a432c77d0f06076c67280d10206090c0d282ba90470d5c353882319e11c463828ca88c771c1431d41ed83b63cea065cb21004f0014065802717c229346b5833301e205343a18731230d009e01381ed04a60e14065800525ea0bd438889fb149217b479e913f1d551c46002931b248907b6065800503da1c44992486385ea062c9784711819607b438882f51d051c46065910b03db001450d8cdf2485032e0bb8145004e07b41af800503be0cfc127838701962f8417a8ac0819707b41af833f004e093c0ef8177000a35546f0886310ca37bc17a8d73019631d410985810e2131d60ef900101a23b62065c1df1e16032c63a4de1866a0cfc12784f11536378467086d69bc31cbc0358de09db306c41214d5583be05140028a1b09e20cec54d806b0e5e378436b88191dc63bb477d8c991796023c78582130c2606840198c711ae60cb40938d5502ce3a7616a82429bc3178c785808f01bd31d612181b12001032e06581df028a3c2c10a9001007231d490982690659235e01c88d58af606823e4cdb91fa2392a388c033034115ce3828f2e865f3bbc77590d706420ada117c1df153620843a582b6804f07b41af87c9065e0e140bb8027149a00145f080f105ea4a9c6c28e0b00624712013ca4b000a009c66f8bdf23ba03c46c28ed90e21009e11780051ea2009c03580f10ae6040c83580cd0e2336148048e0a8ae701ac0bcc0f121c5009e12b81eb11aa235c5ee8be300d618946c28ead0b8239b48e281a9004e00bc0198031006a36ec7278e0b1d3a02442b9871102f108be0028b8705ea49da115c22f060a08aa197c005065e2f8452692a705ea3c4a197c7c903da00148b0925525ea3e6419a8ce3065e1d0c3b4921905ea37827ccca4905ea3e62197c35f070e0cbc67187430ed248645b951619496458469b5255967249542f68baca40b15ec10b47c9800a481412a928517c22ec45268b751ad60ccc3b5d2190ed63b8c3e45285a40a09541c281ed06be05dc5259285067607b400292e719c61d0c3b4933524320bd49225335800a2ce417a931b8316026499452e7867604fc3618005170e2d045f1909b03ba01ac290835b0e7a1d0c98d8eeb0f061da405d825920a24cdc8358bcb17a6044c79f850d1e06188c9734dd9839a3762992c9fb031637bc17a92f19ae6424c72152439682026403592431b5d48660c5934ea40b3d4473c5161867e07b41af838722173d4400291dd26693d460028cdf85ea2f7a0f6ccdf13ce07b419f837d15ba026457d800515de0bc40788daf0ff2380a789cd7301e237ce8fe8e0299c713c47c04cdf83da0df41bf8df31d0507b60f68b2095370cec27887331de22a6a0f6c1ed18b92b06671832d149a00145f092a719bd07b60f68c08944f0d8456042b786ba3d420f6d161070a289c1b080051a6e0bbc15b81ed1e2629248858f9993f6062c2f68e43227e39fa789d161144e0e1469b82b705de096c1b09325221637861c280051bc24cd20f6ca4b0e0a0adc12d84f118be0d5c0f6873d1f0107b609f83350d861e0c0ed81ec99bf03c46b98f9926a50ade525933d24324cf4177833506c23c4c15b8ac183be4bc215bceef1582337c67182b7158e274c6258c69187643c67768f152171274e1aa90f0856f3bac15b8cf113a62adc3a38c691036481299ec3610e0a292c99f8c5f267a1cf484d8b72a67f3c4c62f933d866a0adc561510b83be442a978d0c30c963c5a789c33b09e21cf44088a9a9a6f00145ef4a9b99323c4c36b4a27a2c20e140028df31a6e2f045138a9b2669))))) (q (q (q (ReplayFast.packedGroup 6 0x1fec7028a2c9c0f0d748ba494b9c0e252a9afcd75038e396a9adccfd12b54a261a280cd06c63e9c895523b95da3c4453551ff868a4a227dcc00f0022002c29080891db647fa571c4c71f712b864b48ae30a1214ac3e78ef113d6460c39f8ae095c727bc598923b15c532be2848cae95fb0abc57e4e5d9c8e39740e18d76a6b313fc20b51b98a9646e270dce1b1aee04ac73d5223868e49ac150829f0302488a9a7c501082d4d069a0894aa6933d641515341926a3de44a95329a35e0f0c2168edb09b2132c30f869d08d94c961fe91f71fde10b2823c265208d4c5698a861f004a1a7407b846ca62b153c2ae861ea35f151c8d752758b423fbc2e7854f0d3a11ac07f927483f7142c0fd8160a6233d1c1234fab852611b24e9c217042a3eac190868e930726044e98982a5333d6494c52f58d1e02c2978c4e909d6139c51e52ed80b6393296bc4e909ce26c295ac4a509523062951cd3b2533119c14d8464a4eb03dc012525f87ee0e7c1d0861e8017002c00480d28893114c22451c3a2fa27768e1809b013a277214cc4cb09b20514233846501fe03dc14c8f0d0fad496636b896b16261ea44f6511b81fe0562883d19b001e3f0a87bc73302a5423e3998f78a0af3afc76483d11b25393628f911b20e60dac37f4e3d8302160471e861e9c7f0d1487b4e3d868a08140c991068e931d240b14d838a1607ec0b14d658d92098c82b404b8096423a6afcd651c7a360c0e281d11abd38f66b281d30392357a6c1cd63039638f26b2cd651b0607040e68d5e9b0739a40e18d829acb393471f81c71ac9493e2548b069ad3493c72b8e5f03a635a2927d24f1af207246b9524f8396071c73e52038ac2499c3bf51e380b2016c23051e189d2139c55951dd87ba0f8c23686710d3a187a8eac4d907fa4d242335157868e050c895cf0d220f480c19650dd8f6214b2855c60d22113ee6265842c9ea341343dd4f1186b245d2703d12d12b5381604e917c9bd7136421b4de78d2a11b26ecc4a518062e9c9768b189a3f347c6bb812f1c0935ae0b38de69a97386c6bb81251c0934de3d8852e9a3f39ec6b981311c05345625483db80da0f6a681c01323a908861ac8141044133de1a584fd02b603d432392b51e6d337e04f85ef1a2927ee0a289fb02dd33262678f51007d31f627d8f830dc131d6409859d1f71316619d87331de23264927808f25e1301e7d18f1121710886777877d0f06057c11082ba97bb3c4436b42858d120a12162c9b9004f001401340f3865a0b14121402781e60d947978c070a3e1bec350802717b9301e01380f31e5e3e1c8f08ac323ba2ebc62383590a1e32fa5ffd15717fd2f765ef8ac3175e30241ac9341220d2dc61aa93408d3f161434f4a4986d6496211cc23905ad1dfe99a877f0ac127ee118832c85b303546e1405586e2050c364834f1e1a0152169c3d1076508c616c8230804f05c401340cba15606842c086de804f05dc0658027264a03ca065c177019603cc1b28027067e0e1c0028cab22c20b4c20880cd13f642145244b1f8af64c52524d1dd019635f24fdc0f319560d94013833f01962c840029161070e0b4435980f306ca009c19f80cb000a0e1c0328e071a6d032e1c080ca8037006c00a80d28d033c2434084e28197032c0bb47c986b202fc63e477f900e007c06947359a96074c6ec45df9bae37ac0e88d4a819703cc0139325019508f621483ec804f009c0bb423181d20af2013c027068603cc002823122c203cc7978256846302e4655814506ca08c41c3823d0bbd08c629180b91956095c11b823105b205ba15ec68304dd009e07981770172192c013423d8d920b24169832d047a1042013d3111642009c17687c906f603cc0bb80b919561a8468f8c9d06ca40842ef82bd25ea2f8215ecb211ad61b0c603825b0e6a0d4c0d382bd19921dfc399933f19c627ea39acb21141a1cd459c45df8d920b2416985de8f9331645248bdd16e21f2458f833b253202643a1830b25ad316e1a5925e8fc7041463a4735831644aa079cc5f01e634da323c4fd0696029c681448781364adc3d440f3890e43743638c57067e001432381430a0634bc89785e302e21f8c0ef8361049e0cb49318387011e0be416287fd1e2e03cc31187348fc7121c86e8c5b0c8f31cc363833f000a191c0ef8361049e33dc1c38177065a4d3c17c464782ee00141b186470fc60be2323c363000a2c8466f91dd175e1f8c8f186468fc7292c3f18baea1bb121c19f90dd02864a8c1b0824f02e20e1c00282f903be33e419682c524e94c6602f8f429a23344410952a3a1ba315c0b89318a1bb05dc24380cb164200140358e078a420e0467c8363028a381c6be91c5005e00cc10b8e4b04fe3a5c95190dca4c7056c860821298b72ebc1ad817123ba2b0c8f08c5aa3fb02fc65f50e786b64792755c51d1fbd347e1c08026865f0d9c1974b1f963e062c5b84c35a1ce44fc7e88d1f21b24bf23e4d26318b1121e69b848716e60d0400287c926a630d4590818b0702392a61ac00506821f249a98b2103164ca23e4c005186a2c840c587c9011e02747558c36986b0d040028b210316337c61a4e07870235f48fe8e06890f2dcc59080050316121c1a193531c960e04994ccdf1c9d121e590818b000a032c24387c8a52b0bd47274eab868214040ad838121b2392a3e4c3810f91) (ReplayFast.packedGroup 6 0x38fc32f863d0c6a01bc31080b5022635a49278db312d101be835814500c201bc2cb8d69249e25a46778db318d202d271fc0410a42152c1b18383067a3cfc702c521234a41ac0a284330862136426584df080a018494c8f0d254a009407f84671ad60a741d5869504c6241c80a454b8082152a6b5c4d9099611a22a5c521028a0cf4384836307060e1470284ad1c36197c31e86350c5e152c21783f1072a137c20283a11e1a07a496d454b8c6a18f48358521028a0e4c210854b1ad61a5422d844920220c940c0829c8a9741ac2a5901d0112044c7b190149c37469479f8433086213642658403080a0f8c1dd83dd23ba19c407f93149c0b14841b1906b070a0e0c384833d1c0a10cc6a584030cca497a702c65f0c5e0fdc1fa83f307420edc6b58695154240447cd8f63004240526b5c0892422098c80a4d4b8a4205148d28671192610cc21885c707be136426584df08061194696cf0d1bc532b686e88248e2b32b4296468fa22e1f32230cf470e2a457a132c405085d044e88c81bb06d2044c835415984ce4042037cf2d199634b2020c5250082196c31e86350c5e198c037815904ca0e0c64f81950efe099c7da817682b3010432d866300de0d143b0842b0852109432f87050a4a031c066817106c60e0c347907f02ce35a4230924f1a9613e48fb9189075205626a5c167018e0d143b08299042e064c0ac8e851d7a12ca570d1550dde25341a989508ec306048be45b1868a08549198218884f140c372406f87060104331862f0c6a18f432f865b010e109419e837900de099421391cd23ee0e9c2d842658d3a1a543bf406f867a4c1c21480c7019a05c4132868f017641fc6b4924f00de25a2347c3f507e2116422b8391074649ac15045b1a09a1dfa132c42509f247dc1d48fc32049010602083830a4a09942d88255019e0d840bb926703be09147f68345028603f40218647209a1a3c10892d3053a155435d468f8ce208542d1909d24ba18161c986088b631494020817704ca4d84382837904aa0e0c30286650bc6010499a804324123ecc34486950032016402e805b23c61eec6b485b10d7a1dbc250852f0f9e3bc47c98b2c8c0b099412a834500820e0c3388f8d00ba2b8c304860522124152302c52504aa0d147c6805900324cd4005817706f209541a28143008618148ff91248c13135426f842c8c0b03f495d80431c7e3ed4101826724ba17141d6846b08da134457045f989d2139c58944279c0a010c82a426580820e0c29282650ec205dc1c286710086109c34d86091c09109e02183470192033c1c2867119d20de49338d4b0d1e0ff430285f9240612fc1fe839f07e24c0c1c984272336488c36584488d1f46bc7d886bb0d1d352e02184fd01fa0d1c8ea89f71fee4bec2338ff5072e13442208025097e4ca24fbd1e7245d1d862928265008205dc1c2867101fa13f40219231082a3ecc1fe805d0cfe0fc426885190966119a132c38500820e0c332826507fa13e481291f7231202041d4839f1f8603f43b080cf24d646fa3b0c67f1f66146402c8761256a352a132c5250cca0de419e838500820e0c132928d02ee499c07e8043257638147d8869500221a3c2b0832125bd1aee190826323e1099629280412462010c0bb4089801a099407b924080870d1c8cf4041811214941c2804102ce05ac06680d10a4205141c191c70ce227dc6b4804307fa18342fc842d23660cf40b8904d0d7612cc1de88af23351aee30683fd1f120ee4883404382d6059c1c180cd01a201041c28521238e27dc6b486710bc6022425080c7028a02ec35d852f0f9e1eb4778833d0e1205c4978896900de010c04780b10d1e3f34192868908923e4c1fc840f1625010e334815901fe064c0218457054501be978806e8d7705ac0b38383019a03440208705070a14848e389f708c235a433880890942051405d84ad0d7a4d9419e817112d2470c35d86d3040e3d4235dc66902b20e8c021466983020614334404381fe064c0214089870a14848e3804102ce05ac06680d1070627dc6b48089249e28b2044c3f7074622bc0ac404182ce14841c1866b0cca471c35d80411ad62b840b8833d0a42471c0b380c7028a0f8c044842d0532136426f8217208e064c9444ae195c21d826b5c54f22364aea570c5cf202620362d08fe4811314848e380cd018e03440a283e30b8a171c0448fb924d51aee2909324808319940b8833d0a42471c33580c70706010414c82170302064c0ac42998162064c87a868e82b305646b540418cca4c1c382817125e20cf429091c70cd6059c0b580cd018e03440a2838313ee1aec93a8ae3011210b43b7832524d6136414c92b5101a010423486891d422b8235dc4610e0a0cf433585c50d76386c6eccdd920dd4db61ae8aeca40712cc28c8c69238e10b436583bd24054dae25489a6a6d31104823536780e204ea9b2c3b90b614d8e1eb8eb4a45f0fdc92f83a30d9a176c89546bb8a42051421e83b71fa648bc82686ba8dd7051437553618c164c1a763c3970abe155435d84949d7b0e5c2af85550d76127a758ceb11d7a0f2c763517d830a08526c8c3c91b213ac61e883d71d613a8673d8d77039a391a717c5810c3d38167e68fb0945b364c717812b1d4127de8ac9073216501be29787d30e62470c8be80dd145a01bc4fb4a2d8a5e1f4c39880dd00de)) (q (ReplayFast.packedGroup 6 0x1a7a79dc173023d11e636686cb07263cea022c47900890e6e204839a8b7715942dd404f99a6013c68b50838d9a1b2c0c083910b0e1582774c3431dd141a62f5849ca08f411c4e085f31359411e2f785ed13613f262b483c91f9116fe2c985be9d3b0c8474e503b8c4a3dc280ac0bf2029407619c85ed093919063648640a02b142c2748c6e9fef142c24e42b3820a3e1417882b2900b0ff44024d67a5f2071c0e08d669fd33b1476583af1fd13e7e1048d3a8b37166c7cf4fe99d760f1c7624fb989e611926b6c1c11ad93dbe285852d1ede34027dac18b05ea390a7c9c4d9099611927c7c10108d51c5628487149ea30d0c36f4ef5820a0d546c14ee98e161b8275ec4f309563bd2750cf811fd232ea411c25b1045335e133864319ad396e32a87250fa538fe27589449c7b149464e8c689c370d0c3848f769c2f4554702cf6f0a5d37ae2fe90b49bc7183c34b86e48e6b1c0c7c34461a4a611822efc7350bbd37661ad8cae86a313bc1a84db389d248326cdc333232532ce1ae8cb2994b499c65244838a32120a6c8c51122e51f761989126893b13a424e426d80c21f720a3c14704d9362e07f829c9a5b15dc96e487986b621e2347c5090d1e14aa68fc4a516d533de19c86d499df13a4275886c99270cdc0a942078a12142c53541bb83063e3a041cd750386396a037c5090a16141c55f4041870a324c0dd862f0c6a18f432f865b010601bc02087050e12081c1fe84bf269e442407e8457074e2b861c185f9833e0a8a103c383068e050c2508379040e098c02180fd1f6a46fc88a86950ec240ec2b0832d072a0e4c26a842e840f188c10392d715c1081e31191191ad217e41034c9380de4152570c69912b214ac3e68eef1dd62b847c289a2840f299c285852b0f9a3bac8aa820724752a8622b82a0930702fc78846998a12142c4ae46699e2a44b22c1ccfd19320c8477443f3930625321f1c0bf24950f7e5c08eed1405081e05f8aec837701bc29283790e1205dc1a38c9d01060e0c1038041086219c40dd83931e1a010c07e83e70d320a74344857d0d2a0c8413182491e5a35a41ef8d1f09650f7e2f1839309421c141dc84ad0f76466c70d85f90a0a14ac3e78ef11f262bfc5348b3102162c6a103c083008248fc1f185a1072601bc292838303763fec81f84b302ee32748028c69068e03f41bc8403257634b467741bb89aa137c21941598a32125a041c08304aa0f7c03780410a4a081c31e863502b205dc1c183791c0a325c0dd81b900be098c17291c115423ed20acc083040e196c1ef838300de14941f983f702ee18bc31a858301fa05622c1c3450ec2160c6f1420787be020c1c1870900de010438284310ce2420c7bf8c970bc635a42fc820713d62cbc284852d0f9a1f3c77787331de2496417d833b12d62b3c8f28aea840f020c1c183df210619a40208f7f0862325c6b4867119d20de46d984310726324c1dd82068cd30d1400e8181030e19a47f9829c840f0d143dd904d040e33da1efc083068a01bc02085250cd6197c3328431207e1d841c985a107060de46c88d8b02ee050c0ab83de9b17085c0ca85ce87bf0d1495d815b1b160f7c81d904c9b23149403780830082197c81f8431072616841bc83830cd60d1433287610776171c8e48d8b07be41340bb81e125de40ec92d92229a3f14644834c9f89a237aa4fbc013001202ba3a4c7490a59152e2d7856087bf061c2a54083870601bc020852501060cf431e865f0cb605dc64e837909fa03f40219069209a27dc1ef83fd23124d3c1d390110302061c14e43df87be4c847aa843d0b2d27de1f983f7073e0e8c1d080b3003a40421efc46908ce1a7401d83ac8107020c037852502ee010c07e84fd070a01047fd84671fee19c40208431010601bc292817701fa0e0c2d092bb0b9d020e03785250e1205dc02180fd068e0de464e8385070601046498431076e0eec1ef867113ee497c041918b0d9a0cb41318f2d1bb2347a1efc39301fa0d1c33292bb07be4bec8df8f0d0a95274e2548c288a970c841338e1682273d1c24a406f80821494037854b0cb6198c0898c9f07060d143b0852106c641ac0b884b30916188421789d3072a10146c84c9f8226152c331865f0cb601bc290814500820e0c0b88c9f085e0fc41ca845708b2056264fc3450ec20e4c21083dd23ee274c0ca90110d96099c34a844b054105661a28761193e0a840ca81588227152c33186350c7a197c0208d9b0706044c702cd691b67493c7424d9b8a96198c03783450cb61d8432f8521028a0fdc1fa83f308420e0c1d090110d96099c34a922a9b1715840f1925c8a970104292854b1b66362a6c8c1932321362e2a580410a423cfc037834506c60e0c70249d3868a274a6a5ceb11b1636446cd454b8082148479f91a500de0d140a28c93086610c426f8403080a0eec384825506c60e0c786854b07c619c471e87bb04ce1a5414f454b808201bc2908f3f086210cc26f8403080a0d8c1c1834504aa0514786906b0e120eec8d28d4b0cca38f41fb92a507460092037c0410a4a152c0378e3f0c5e18f42908145067a0d8c1c1906b0966122c310842f072a137c2028f0d232207a407f904d1d421a748084ea189b2132c6774e3f808201bc2a585251b670d8c83584b3091610c2677d34908d901be02085210a960d8c1c1838502e2) (q (ReplayFast.packedGroup 6 0x299c2db8ac88057175c8718616800713dc7744001805633ec0198d1b0002420c26a831f064a136c0018d1d08f2167c2d1849505c604b40998cb1026a328c54c8c7a800700ac67d80331a36000c86081331945000e0198d1b0002420c84c82710ac634942b380031a46013463685b4809b158c0009083213209c40198d1b1a4a159c18b802b064a0a842d98cfb0fce1f94400879d0d1a19e469385ab0b5a345c669804f025a07240d6859b19620aa4675847115320fd42c340038b4e16a42d28d17009e000c6934045800a2592019c02b0002426418b8325154100ae1c18d2a800719e41da879f0d1900063f680010ade3482000c04d1a1a00cc68b84791a3a15a42b180011a4615046364001800633ec0198d1708f234740268d0d0ad2158c36686c90b4e150c000864f0c9a33ac1048235191e334c78c802a800301340c086cb0d9a00cc68b83930b4e15840cb819508f234740018cfb0a8601146928d0d0ac614fc3f387e51e4a3f7465180010b26163c6698d2700c63d1c658812b201231ea000cd251a1a3c947ee8ca3099a136c000839b08c9000667d8d1d1a4a34342b483890d8e349c33c807d08de334c0bd87f3055e1c4c00085e715fd01f618f832505c60b940318fbc800700cc68b84791a3a01146928d0d0ac601f4669846f00c60b4469380031a463c0c67540038b1e19e42b483890baa31b43f38f250f32000c1ce407d8066345c0228d25009a343403e819708f234742b48563065615063f38f2500561e42195c5bf039640f463d407d88f234742c9817b0ad20e241c985630d9a137c365832b09aa13340c08f9511ae15846938ca30b4e19e47ee86f91a4501160198d1708f234741c98d0d0ac61b3426f86cb0656135426681810b0a43042a58f950ac2328c2c585a71a46194434f8d2719a615a418f832519f60b8c0e482af008a2bd43ad8c7b07ca346a026c0331a2e11e468e87ed0ac60134647854100fa34822a1c1d3039233ac63d85c119a5150636686c71c5d01f668686c708123104686856900563c943f38c6d1a4610246958b630bda33ac3318c3c809b00cc68b84791a3a34343f6856307ce00e47e88d21033e09c42c28d25009a0a446518fdd00fa1e5c40185410bd617b45b1404d8066345c23c8d1d0072067c2c28d250a8e0f9c6908d0d0ad20e243f685630d8e01343ae8b2d0d961b242a190b51a4d150e7d086790b1e1f942a18adb112a179c38945438bd217cc452871287371b2c36490b480fb15a47ee871b1e4a150c2dc40338fda00cc6478ceb075e137c26a8590809b33ec0e98c7b073633aa019c7ed009a34342de8d1d075e00cc2b7807d1a4215a42b184df09aa00ac79287e719ce43641488cfb0392334c636856d1a4515be2b78cea80fb07ac68685bd1a3a15a42b18d2100fa348c2ea86510c12323c2048f21005501f603e8791991e18261048cea80fb16f468e804d075e0ca426f831709aa023c10c856d19a607241c08cfa806715a42b184df09aa1614675856f212a3484647840900561e543f7803303d62bf4691856d19a6072c0e4807c806716140cf8ee1006633ec0e98c7a80fb31ec03e8cfa8b7b0ebc30483af0b7a197c69545bd8d9a167426f84d50d921934217823719d5164601c82091f6210ba2b7c6cd0d8e1604105861e809b0134686456da0fe10ba026c5bd0af616442b6856f005a03b42b18ad925f60e7434f879119f61e740978c7b00660fac7c89013196201346934ad981da339a2dec56f01da133426d8b571a3a16442b6856319d64254647802b1e4a1f9c7e445918ade1fb42b186cd0d8e34842c086170c9e33fc68e85910b7915be65190c109b6133423287ed0ac606042b78d1d0af634c46908ad90812323c84a8cea95b31b3436586c70d922c0c45484b10ac234ac2e2870e8adf328c8608d250fda158c2c88d0f1a4233ac2b78c8f07362b622b7c56f00563c943f38bf09a6315ec36686c719fe185a56cc7ed075e158c3639095041215ec1f88b09160617cc56c439b8412048a015c02b0735343e01e8cd519d533fe3328d2a99cf133426d846c971b1b3436482352469235e01e90b68ebb136c26684648ac70f14816875d1eb2158c63d83cb1a19158e2b18d168fdb137c26687ec8ebb137c266875d0fdb10641f384168ebb1d74816856308b233fc68b475d8eba15ec1e28317064a17442e7859d0fda0f9c85288d704122e343398ce707060a82673d02d0ac6115c6738cff98f60f3c68d4b8d8eba0f142e887ed07ce137c26684168fdb137c26687ed1a7610623f6c4df099a183420d475d9a3a158c8168c7b07a2345a2c3c5871eb116ee6868d1b078e345a2b1c3c50eba413c23c83c50ac6343c7ac858708f233ca2c3c4df099a2e347cf841a8ac7413c1e283d90ac616ec0e58d0d0302161c2a58cd28b77343484185a71a46420c2c587ed0b7616d23f6cf59080e34ec0f587e70fda16d457ec5d50ca217d22dacd21171a33aa2b1d04f07261b3426f832b09aa13340c085630b6a152c7ca8cd31a1a0c7c1929099213a0a4c22b82e319fe2bf4698504fa09e0f5c1e2875d8eba31ea827cd1d08f306042bd84789f7b0e4c26684db01ca0094232832909be122c7de861d018e413a2a5c6cd0d960e4c2a54aa188b22a8285ac4890d7142762b38d248d3f1b2c363869e9e333c642df469f8526) (ReplayFast.packedGroup 6 0x216c415845310da102c3fb88530bd60514402885e88a71c0c49084a10fee178c7a8845322b514de0ef836f0d92156c2a68011067e093c10c82130c2e2a6478381a088571c0c639423f847e08dc325851f10ce133449386c912220904465892110ce13ac25088850b563c42120c145089508fe11b8911108a14dc3a442378c46156c2aa83910c9a23c42cd8237047e241412089210a2a3d4c27a856d041a33ac6748f088483219c442892906ba13ac7b8423f8aaa156c32688f1046e221449489110942188c1c98395047e10bc28a8e17124108fe2cd855b0a9a0e541c8842b114a4d3c2f38618846f166c2aa855b0c9a23c42a68393072a1fd428a84f50ada10bc120823f046e33a478486c70c3224143ca87fd0b691fd62cd85550ab6193447889110942188c1ca839112421fd457e934f0bc61fde72d852e8feb14245ab8e1707220e542808419011e4d3c2f1890515fe21d43fb87670fea0c1417d81f896af0e541c888a50a5e1f347759155115a1e5257fc39507224d3c2f1865495fb0e541c888a5115a16d257ad0f70f9d166e488832b0b3518e629c883e8b83000410a45bd8b7a17022cdc6390ab6153430b870f1da6166c49646398c72145428c89110aaa15341c9801900220e442598adb8b96475a31cc5550ab619341ca8393085e1b1c11b8ce91e1213dc2f388f102ed112e1ca8391072e112c224863890df21bc363879e92671b1c4994ad9866e337a499c4fb1e1116d62da8932912714242858892954300041948317049e085254cc3430e060e1a488c5550a9a0e4c1c889110b960fb2488c1ad11ed24161ca83910a0202b420c48f187260e5429080d1085d236600c801100e5230e1278590915b18549ac48a58ab615341ca8391261a106420f88a189fe1862440c7750a123dc429682fb06ba1f3c4178853226222022d5c5ab10852256275879890df13943ba81431e11215e42d84cd11a5211628f839300320e5400f8f97085920fe1c98391107e45b41e483d187a2362241fc39307223abc2b78ec0900312940838d828fe7050c364851f24511fb684787ce8e9305143a447e790d61f96266892c8f2b1e54429479f89d2139c48847998a523c7c6cd4797828614047844795899a223a3c8c2f30316096c973477589d6139c42f475d86b247f23adceef07c51a7e3848d2f069e140c34f815b0032004422d81ad00e623dc1c9839107dd1d2636492d48dbf0d3430586de89ab13fc26a45ad872a0e4430685ac8e37358c1c08d608e2f1c24389c60b22b51be63ba82808d3f004400f8e1b0e1202cc305912e8cd30d3c0ad466385ee41e2150c33d054118e627d846c8c1313ec23345e78d8e050c2818f088bab3aec2048dc28543098c17b82a08b83217c43688570b1e44b22dfc26305ee0d7c17045bd899a24444618f790b773c7c29745b990ba23b404f88b682c302ec0b045ad8a0202b420e42cb89e60b2a26ac3950722459a165c2cb0b5a145426a865f0a790b2e28a82cb1ed916d6266886e85971c2c26a851507260e5421785550ab61c1c32680d10c4602ec0d68175125a0b2c43790fd10a516ce1278f1a8b5b0e4c1c883ed035a05d442e851509e614f438582cb11f516ae44280bf1195166e49285eb1219164e41584cd109516461b08d04835b00441e2801900ea06b22c7cd371031161e75883cf07b20f5475943c7878e0f346c641ad835a161a2c5c393072e42322c3cd9307260e4475a83cb1d7d161628583550e9115b627a918889ab14548e344cd859613341958393072215b445084d48adb0e4c1c885ba89ab0e4c1c884d51fd106b60d68393072215b22b7c3d723f5158e27c8418899b0b2c1e28019002201e416584cd0ac515b66c48569878e363a2b1c3c50aaa15341c983911b12363c1e48562899b0b2c2b484cd0f9e14bc0d6c3d50359133616583910e663bc42668c99215a023c2f1841f00e222a22b4c2cb00e222b2266c2cb078a15542a683930722133475783d10ac7173c8b6447988f2356a2a1c6691ef115062a08eec8a73006400880748a6b05f40bf871688170d6480a439d89e2102c856432b8a7614cc29b8d291a563c22165c8f7059612c419542cb859623dc29a8539073914d6165853504e220fc0a58023003200441c8801f09f2150c4828eed0e8e206c39f86891f1d150e165853911ed14fe19e83b584c60bdc67e439d87220e5c1ce42bf84b60afa165c3b5121a14fc29784a1059514fe1da890d07221f3c3998ef1193242b404785e3083d0ed629f83b50f9e13363998ef11932102485643b589e214bc29684a10a0a142c2838509099a150c1c9839507691336266891c8a87249487888448a83026c874453f8a7e13c41ca83911242150464c87430e661d1c3d787cf103614b485684bd0bc610348fb890c8a8323dc1ca808f0a823e2448645418136211229fc3911d76343468584d48a7312c44904535907e001446c44d58a6a14e478444cda3320e4c763811711250e761ce846488f33c5485643b58c7210b2195c391072e13cc195839d88ce0e6e34480ed248d0cae1c883971f710c963648c68863f178c168c08f19050b2e1ca8391072e13e423291f708321a242f1808f0ea108d625288f0835b0e4c1c883cf1d5d065e165902682f7175c2ed824880fb151c2a8861a809f0fbc2e7404d867217b427486d68067)))) (q (q (ReplayFast.packedGroup 6 0x3cda2b0c0111f4d157e0088f9a8ab700447c1455580221b8a2a6c0111ee914de0088560804b004401244cd8e1e009a260c4e90a121c82248d07305ca06da072c0e5203510de40c8ee31b350e560008437072a32f221bc001039e072465b4395839e0714668439387260e5459f85eb16850e562f985ed17990e4e5e88b470bde2f9a1c8cceb070a34aa13ec001072232f4662827d19350e46653827b04fe3282165c05720510ade363870919920cb211bc365252105b619083130539008e0c581f6803f00442c091b4803300347eb4011846e1304008801f109e00640b88592803f0b2c49084c102da20e42738011056e210c01182370a1214b43e68eeb1f464b3c41840198a460902008c4c100460e541c88011003220ac26688ad1095006600889050045004600882cb1242130441c84e7105e008c00c801f0726034c248843680230b2c49084c11072139c15b882f00460064008801f01620e4c0698537086f32cc427439385962484260883909ce0adc4218023046e0e4c1ca8f7f086e20c428f83592076213a260c4c102db0b2c0b68023120a05da29cc35d197612948bf44c182da130415b802305962484492888b126224341ae92cd09ce32cc46744c1908a05b611b816d0a4609040b887e682db24c429c802302e2153411b816d259e13020b6c02302e20b2c4908509028a08dc36384ff10d63c24275816d0a5a3dfc3e68ed9119d153615b89248a730adc49288f10a721894467453991e20b2c490852110de3dc41ad88ce89ab0d6c88244c18596248467785b5085a215a25dc06b01b9124611b802306563dfc0a1833f0aaa0064364880f047206f211fc35f047d11de17b8f62889714247d1442d86b640ea20cc36515310f266f48e651d290cae1b0824f1e2d0ade19587e7260a24c401182cb12420cac0b883c9260a224c29687cd1dd63bbc20c81df06c2095415b888a883308dc2ad85550a9a0e4c2af877f08610f2601182cb12421e7c2d68cee872f1424296432ba486008a120c7031ef508fe17b90b2846b17b47fb41fb86ba32ea0ddc4e919ed06b61c283831c9235e40e68e7c833f12ec3e740b78e5613540e0931e80f302fc8d3407782821b141ae84c080472304011823707260e44840823707262b8c1c8802320b2178c21880bb072a10b428f901f00ee47d403c82cb1242249470d8795094202dc44784e9067211dc29740b7894202dc48c891d09d2381a05bc107094207ec274892c80f3193c2b6807791ee01e403b85550a9a172441f4079804601dc03c80191ffd01e61ca83910832090420f407780ee008c11b839300220e4400f80af210101de011839507224d3c03b853907260e4441f86650e9101de1658921260a008c70d8605072a0e4445b88ff11f614242748339099a21749a787970bc61b5c40c87b109d20e4c1cb852b094208d42c5849102b1008e0cf8393003200441c8807900463b0c75c80771b2e0f2c11f40238596156c2a6861b0c3e008c8ec8665033e1a7c05b81ad19d218142598519089502de008801f016e16e46e14023833e156c2a680230032004400f83c90c3e186c3cc82530d3e335405980770376391441f88a30b720caa1e4c079033e0e4c1c88ec31d723b341e4823f91da22dc008801f01663f0441a4079833e08dc2f185bd00f2170431c823e8b831c2433640798b7a067c00c801100f21dd22dec19f0aaa15342e7423f916e23b42f788f2833f1534008823f033e391211fc55b0a9a08fc30d85d50b820e443f28011003e16f43f98eb710a622e420487f490a7004400f81f10feb02cc6df47f3846e1fcc1c28e8a8fe716f41c983910fca0fc411f82370ca222f40f883851b623f6c21845bd8ab6153411f861b0b7917561c883930fca0fb425082cb124208dc1c98395125a243446087c50a0a10b22e0c0110722007c8978ed3016e17542e08dc28fcb153411f85550b9516f61c28e88847f0e4c00c80110722475c11f87090ab616f48ec8e8c8b7b08fc384823707262b8c8ad423f91b208fc165892107260e441f784a10b7908fe1658921260a08dc2ad854d0726006400883910d3e187c46c83ef07e212840cf8e45047e1f943398d75039a0e0c73c47e584a619ac7b38d99038639c211fc23f0a1222d23ccc2370ab6153433a86710e12187a302c2370c091e561c98019072240041f7477591da22dc2f988fa8e431c8436b45c183e222e22d5c3290b81020e0418e4489ab395c0e28e7c865736b40e28dbe846f08dc49082cb86560b2a11bc7950a12135411b86230b561dd434f81710f3e1f923bac5ab0f2a142426a86230eea22047b8852d0fe60d6c3e68eeb0a121e644698171099a216a3f9c1450a4224ca3f2ccad0f33455443c86ee8f2b08dc98289308e933aec76283cb1b3101e603c883e8cc70cf433145e78b76366a2d5c63d046d166e0c58da68ac714243cc44d5846e0e541c884d5269e196c32e8e8c89ab08dc26a8237260a188c1ca83910b6a14242cd84eb1ee214b417d87cf0e66054c04785628b3708dc98285b50a12188c1ca839110da13a47b8852d05f61f3c77886d70bc647da229cbdd22a909062ad854d1142186a11fc89911521f144594237846e1fcc488832b046e188c488823f0c96114c28f86c90fca09040bb456d8aaa15341c9801900220e4456d44539242147c36484a1072e) (ReplayFast.packedGroup 6 0xf740c28187070a0d0c1bb8835056e22aa440c50b1f8921e619987a890eb12bc7e74081876e02022c3c1831cda3ab46f88e29044a21dc08288c687bb05d438581850d8e0d0c0c3858710720ddc1968cc909ae34e40b9887509ee14f42ae854f001e005c00e80731336323403691d101a6227412783dd1ea6186a43ac70b0b0e1b1c0078185002e061c43a8173068620e483e933506ee01cc646832c90eb1c2c2c3838110711ace03986b2908f145c37e4839830a06041a182130105175e0a286c70bad20ce2268827817e43423ffc18703020d1414e47f58e661f3c32047e98a163e12334c1450cd11f968e78fb722a91e7e6ce8e35024a383a289c51318ed1d46274852a8da702640a646bb872231a2334c6c906e23c3215cc275267d0abe28186688107020c1af86bb06c20d8c00b80210236060c4578887119a069c0828e14855b1b4c15682af1c310ab615c82ad1cad1b4e74082ad1c3d1aee041835f11c91ac6462835f06c2231c1b180170042046c08282f106e638a21e4c62307910dee258900c81070e4404141f1830606046798cb9038a3332041c083030a061c1a191b0810722fc1bd837f0682020c3588db9030207c472546b1801e0074057437b830a061c8d8408399d23c34041837a8c630bbc72744759c8635cc0e18e5686f70d0419e8827108e20cc2788ce12159020e6748f0d0682003c00e80af067a060c0c0883906f6020c6d38dab1b5e070442a889f116209ec3a840838306060404184748c0b06140c3833f2361178630a834d0ec1175e1b183431e1916c63998ef10fe9164605f8dde857f1a9c15f4587801e00740578c730da515a66848f0c89a7050c363834f1e19131e35a880e88eb225c04c8854862717dc23a86fd098e134c79383130bc111d6187831b1e4e132c2f044738b823da220bc6b10ded09261b381df0492050c1a5832d04d209ac00f80a1014e00920cec09d0136280a031d04712ea25e42f5897c808b33a41c8836103be0cf47868efd033a011403143c785f62bd20a4c1491ab238940978dfc829305246a8812b1c11052609381251afd01161b0833d070e05240ce82110546077c826857d07220114292829b078e49242de80a701a241521e3c211054615f436d8f0d2492175c32d87ff0c2e18e40568176853709242dc8242808b06740a48361067a0e1c022829b04224a1a14dd307008b06741b083911dfa0cf478681df008a018e773819500721f92022c19d06c2077c19e904d07223c340a49249070e0844151857d053602b405280ab082a18043cf85bd0c0a4a5c03185b90c6216741f88591016e18e402285690a760f1a14dc149033a0844151857d05360d841c88efd0c2e15442eb86ba85370674047836103be0cf482683911e1a49241c387090e1a3fb42d680051efe16f405380ab1f9a16c44dd89410d12178c3a8419d87223bfc1b08efd03be0cf41098193033a1eec0648f5685331854387428b81ba45ec29641bd800a26920cec33d03be084c1b08391214e16048268f0d0c863dfc02d832a8293077c1c8833d06c2052490f91b082930e441b0924903be0cf41c380370b7a06f4773819521960d840ef81bd1dce0cf41c8828b065a11cc0a4806380ba018c121414983be06f4773833d06c20e44145832d08e6133c0a484e1082e116494b829b033a4b940ab838707ea32743838299235231e214cc36103be4a5c26b81450ad235a423a805f18d6443454a414986c2077c0de8ee7067a0e44145832d0292055c14c456990f2297a0dec39119d23bfc1b0815703be21d42a386130fd206f412143c78b0e352c2b483c71b0d06f600981bc835b06b444081cf24f522066b081d31c8521e65858b09045e278a43ac361072233a477e833d1e1a00dc3f240b18a6e169c2ce83ec8027004c00480b090df14641db862090db4a840fc486b83ce37aa251c4a30a5d219e3258f7e90bf45ec06e485d894a14aa42dc7dd0e95215e2a686fa90a71ac435585368c831294667444d8a160f8a219c4ff1bc61b1c0a28521100a10fc1fe84330c4219042d3844d0dc919fe1a7850301f645e2320c3fd086618842d391f681f30ff47c4839f100a10fc2208537004a19041dc867f0c42167407c484f876e056200fc1df04863c2c00f82129097077c05080c922a5211628b870706ca1bea421c5e325fd20fe23491b708c91bde28d86f6907b1ccc7788d5b1e0a1b52107c6450c7e14da102c205041e0cb2158c59f0d0614da156c2b1055a398a157ce1f055e385241cc00f002e01ca41ac027107902067aa8fd28023020401b801090631a6c0c893068a9b169479385d70a99169e2eb85a70a6d20be06b8edd02a51fce28887f290571cf440887f5993242b404785e31e611fce1ae8eef1dd6473c37780bb0c463d6a3f3cea71dae0abc73946b98d7e359435c401180223bda3f2c01119ad1f5e00892228f770044935479f802244aa3ccc01122ad1e5e0088c7c821b0044086479580224a9a3bfc011218d190e00886428eeb004466d47498022241a395c01120211ab600886ac8e43004493946e38022406234fc0110fad190600891288c730044909463180221902302c0112401175600890708b93004490b45c1802245aa2dec011194911ce00884728b7300448da45b580221eea2d6c0110c61164e00891908b1700448cd456d8022)) (q (ReplayFast.packedGroup 6 0x20c17f83e102e60dbc441887d10a2223441684a709e215041d2887f0b621e8a1b7c8450d421c1c04182ff07c20e3c1b789171156041c66083591e5e23421b7c7071efa0bfc1f0836f11de218441d84f100da192c46480bf07c615043fd930911c6240445d808f0ada184c798436f908a1a84383850f0d8605041c7838b071a041c24087b90f821e1c3a984f106dd0f6e17f83e111ea24541ed885502e622222e1c70b18e50bfe25582fe881b02fc06d43e386a6041405f844285ff05d417f85c306f50bfe0b983e310d204fc277839d05fe101c1c4838f071a2124414882d1a721b1428885e321750bfe2778389071e0e3404d840d0f661ebc3a387a905fe05cc44485111256020c497486b8e1a0dea2a0c389071a1502171c38105c50f8e1f18cc31215170e386892287c71c1c497817512161b14383870b071e0e340b9886912560f8c09f85c287c70f8c4444829906e20a4435839d109122b634d87da9157245c25388f88b8720ac2788788888b0e4498d44439bba03721edc4a712290e961c4838b07b50e761c4838d07390b461d1918c847b0e7c2e1868921da3e4c2f182d11f1105661db81590ede470422184450cbe08f42c983a50ab522a634486d7111f178c87643e182e60f84444485182e605d4428486b810621321f0c3e109ee12c4385900c87c30f841894859a00647d21f0c92b0e0e0f841f1c511125d0f8638383e102ea21a21f0c6c3096205041c7838d09e20cec3c487870e7a20443a58d5b1f021b547c2868901da0f8498588df054223a21f0c129024a049c1c1838907163a7c74d83e11b010dbe41483e310b2192c1b748578bd642b21cec5eb0739215628788550f821d4c0fd4855871e0e2c083847c90a71474886482780d60bd409e4347867a3e72101c04301fa0d1c8df820305391f1e00289ba8f2f14bc8bd9186854b4c1c34d82a4838f3aa46cf81c71ce90c460ef831104d20854447803900411e5627e818508d919fe04d882707c50f061fe834f0b9219fc0a184fb0d8e138c26485c110d611040128569247a4bcc1e080208eeb1acc78f88788ec313b41cb45c389f2491c39f80ed103238ec2e1474980ba207a395c4fb0bad1b8e30685b28d67139c1cb46ad86ca0d0c27f800e8d3f13a495a852a837b06f45e34681807a2352120c51508bd003e007824081f3003c07c45d7801e175a302c00f0c09004600780108867003c2194473801e11ca2d3c00f0b4d083e007820e8cd7003c42940b1801e02c22a6c00f0a99092600782488cd3003c3404665801e1e5a086c00f0219190e00787948c73003c42a45c1801e190a2dac00f0ee916b600787488b27003c395458b801e1ab22b6c00f0cd115a600786e28ab7003c34f4557801e18e22aac00f0b81153e00788568a6f003c2da4475801e16b21bac00f0b2507c6007858a830b003c2b64183801e1f1a0c0c00f0ab5020e0078554804b003c29b4021801e009200bcff10dc1003e01085570a9e15a40c188af030202dc33585cb0cca003c00b808300e611d2041c8af0ad206140c082f511b63b9c04140218cd622bc2b4855701060cfc010876105ba07c2010c66b0ad20dd4010466b915e15a40c1800f002e060435944d78cd6199c897431d863a135c37e48a79ace39b472781c31b0922960e08e7491473aa473681c51c9d22860a186ba913f142480e489d8a16407244dc3851e5d15a61c283810ad2060c0078017030201cc6b388ae8ad30e141c08d070ad122668588c988f1b3bac77785110f1a058a2b4c38506ee0df42b44847820643e21b7c36f108d225e7778eeb26161e363c68d008acf0db408d44758306060423a411388de044a16dc24f2665030e16d82d50659012e2b3804a808f011c03f80c285270a4c181489384d203aa264c43f1009125e26483b7207220543f08496911f09447854427869e109a443c5770aea1b72442c00d001204823fac7f51b3521de1b58d548eff0d9c3bf420580020812418c4fb10610c6618c8e9c90470bc441146a98002331a289c0010d510dee2798512862713cc1bd42b18e020c4a0c3c187056121c619f8d4c88ef0d7c23b40e5806e03922e4c4ff1bc516ae18d85c8862f0c5c2d5454b8306152a155c3530555215e363928a81e70d9c079485586d2442a427c34b24c51dfe933877e8e9314643a4483986de430a3cac36b0f2920d619c90508fff15d4696472186aa4af2358c34d21e519a61b587208b930ca42e446058a36214c37d45d78a3603e61a183650481007627589eb0bae0f7433f8143068613946f1801d02ba1b1c6348605073e3ce482c80a30bfa03e428f8b190a722cba302d24f0a4a12cc03d8b070bc301b46ce83851aed175e2738b108b0f10f4256884e84831c0c42b82408abb1b1c9a644d38206408a1eec4e9165905ae0ef912082371b1c99b40d386de0cb2010c60501050076363800f002e05ac1a6801d09a63c340a28605070a20d41278c731992226c453887110aa026c419401d87ba05ac1a6855d0aae060c00b8021030200742eb837306ee0de41b0835f191220e42f080d30c9a3fcc3ff811b0cd20f242c38e37024e3842334c3610d6221da26ac50909a90f760b5834d0cd20f741b2888482d7003c00e8887015e134c1bb808281a7005c00e816b01a5222e0208004910f0f742eb883906ee22162698176906b) (q (ReplayFast.packedGroup 6 0xc043028aba8b4f1f342d346058b4e17763e68eef21ce2e9a2d3c761215630ba180c9b5157a2ea48738eef0f9a1acc8558c3080f301e462342ab97a62da458b806b10c506ee1c1830080f3142403c8c5316d640746264133957a2ea49658c4e80f326d409982530556094c1bb8381070a26d455d835d037601e419c8ba7063a047c2ee8e28837726d45d48b1b017e01ac98b413382ee06ec2d382ed1576314c2748605023e300c08282f11dea2f5c09980fd1bf51816274850916d60cbc19c87cd10221acc34f86d7185e0e7c2f190888b4f26d4155cabb06ba01e42d38c53067205043628ba71806439c05f81dd0555169e176835f18a60ce45d3831d86ba050436290e7017e077487f86a1241d01e603c8b3686033a5c7708e4a8377169c55d81bb023e17747a541bb96d6314c19c84e90a1226d458c806b06020e0c1978d730f9a204403d86b30a5606ec36b8c2f09420c72180cb190cc635f45eb90930601169e5d385a7023e18c41c186051c3118c67108605957617760828c028b4f26d41ad807903ba169c1c18abb21ce02fc3a790ff1bbe1dc435087df253a089a2d3c35f03ba0d6c36289b50cc633d455d90e7017e1d2c3a790ff1bd21dc435087df044e0694175825900ee4cfc19c8bd880f32db468f807914e515360c586308a8314dc18845138a061c5a287c08f055d11765b88f84874b1a6c1a486d90ab610ca1cdc33f1aca0bdc2aa819524290e3e1b68f3481d303a41c740558e06015218cc0e9049e230c18c838f80be04821c6c60b0a421b1c0a287db07fa11749ac438b89f61ac21b7c56d0d3a098c17b8195053d0c76344888e861f1c1c79743078a0618543ed83fd015a316c231841c8603062c72542ff8fda3462098d1a108521042094c129074a0c1c098892b05fe128418084a50952246c47e843d061e244c90e839b1e650c3e1808129026224ac187884c86030c044448145060e04c449586c3074a13ac09f831d07160bfc250813112560e94183850709520dbc480823d11dd0bfe1d2830709d60e3c1c6813112561b0c09f9077060204a417f889110620514426830f0d76244a1cec4ad04790bfe098892b073a0c1c0a582ff02ed0e761d2830709d60e3c1c686c3027e41dc283833b063a0e7448084f90a5e1f3c3998ef1098b326420bc6d7011e321a1cec31d028a0dbe36487b8863b0c1c1878711073a2102187c307074a13ac2a04131860e0e94275813f071e0e3418784c5026203e42829076861f04a449784fb06020e9407c85d70a46143a180c301061e1b0c495430f860e0e94275850b027e0e2a184c7cf0a590c061d2850b02520c1c275830f0ea614ac18087cd0f9e3bbc399815101da0c247c08f8511be23a4150c69b05410c263958308861f0c2421e84fb09420dbc262851b0a26465c18786e10d220c5437b841706390c562a685a709290c3e28d830f062a1bf48ca86048a27146c21e84fb0d8e1b747938697061e0c5430285dd0df91316094892e86df04a4381892e86130c241b783a48613245418383a509d61d4c18488008713007c7bf413189f60e24381854f1a26115c6994129874a142418384eb071e0e348c787cf0d8a04fc83b84a110421904254891511ea1d441d2830709d60e3c1c686c5027e142483b84c50e8e3e0446e833d231e1f3c320891509420e2417d835d06ae054444488e701da04c40948133028a045c17b82630b7e3aac6ab8e230a260a72418c3a50a0e142448d482d8c7e1812316c3430cc917662e38676898b0c1c1d284eb027e0e3c1c686c50a12131224cc43d0931153e1a187030dc10c7636486fd063a0c3c2a784e30bb23c9a158c62d05611ece8d0843d0a461ecc208420f874e0ea410783e31e7d0c1e18383a48f833bac3a847a7811e03b415747878a3a0dd40b74011887a21bc1fe8f3300223e22183c30710d11d461db86ef0dda188c35088588abb028c0548020890315dc2ba8426860f1204495830709020dbc3a8855d1216139c28486c50a5a0e3c1c687cd0f1205043c3475189fa1294495892f0bae2452287c4a5110512063c3850b0d8613a40a0838b871a0e3c3c48f4e86df129448a4307890221a428783a50ea220b427485090d8a0e3c1c6875320ee0c1c65786a109d214ac3e987a707120e2c1b781711a2a21f421e87c0905b1b144168171110520b627487528ea3120448a850f074a21a441681711112050c9ae8831106e0e241c58fd50ea223aa418c6c509ce1d4a416c869028605c4446882d0d76243a416c50f02820e9428486c5071e0e34273907690531fc424f47c1895a3f4a0c8c2af0a06064421344218d6a108479e47a581fa20c4157450f90d2143c3d2892b125e21a43dec5030bad1ee6634890a8f6710a424f44218842127a3d2c48112291e8e28183da8a1f0e94287878782e222223a9c38f071a050428590768ea3345429787a50fa1143e2858141071a0e3c36184e90f0e1f3c3a8448190d20e94287848087c70f8c402450f820e05c41b784fd06821d4c0ad80ed008621ec287852e8ea7023c3cb88728a1f1f4439d882710e512061d2838b071e141c23e87230fa214ba1f1c4410ab503e627d80f887c3147c35643db8a3e03e21d2c2ff123d0dbe0b8882c85ff0f6c17f83e1071e0e2c0ba836f123623f40b98891109a143c08384a708fa1ef43d383a486df) (ReplayFast.packedGroup 6 0x55c03e89b5004e039c95a9049136a05d403e8027025a093c0738d1f02ae370c04e8c2e81cf0c7c03e8d2f08b63b2a03ec5a7025a0d840ab817502e20c7c28183430d8e26d41c2838300fa1b6c42780430d2e1a4407382ab08c61a5c860806f157609ec428852d1e3a007420083ff030a06040da80b710263d248b240e7a182050c08f80e70d7a0cb42ea81e5030a06d41568af9169a2efc17a928e80fb0e0c1c285a7025a0d840ba8171063e140c4da8427106e215486c807d055601bc55d868309424ad413d88510a5a183c2fe839f003a119421f8025036602dc409859f22c91a0e297827b8f9a0cbc62a407d82ea311c07d80f5070a0e0c213883721b20d840ab850306861b1c13d84a120ca4ad48248c4700de1af407d80f50bc6050c03e88510d061f4c19081e50e4a1a1c2ea81850caa465c1dd85690c46327a13dc175188e2aec2138383070a0d8429787cd1dde3bac13d84b30ad241240bd807d0c36120442c92d9035a2c6242cc0b70fca2c7242ac157008520de0ab834303be01146884683988e01bc42887cd1dde2aec922883684f739ec7238e8f04f61a0a427c24f03be213a2d3c12d06c20c7c281800e825b05c418f85a706be0ddc1bc8373023e34bc22d8e831c4204b474845a782ae05d40b8831f0a0626d400785a710aa412495a852f0f9a3bbc42c8aba8b4f26d40b88175063e140c00788550b4e01bc42887cd1dde21662268ba68b4f2aac27385a690ab312c6228ba525962ada428c83b0a5a139c619400f8686147c007484d88ea19ca424d34720b10fbe1cf84b107dd210604786f68cfb06c43af40e981d2090a2dac3fd0cfa16d241dc6b3185d20de7c28c04906b029c01045a78b4e2afa418c09d0bde07e2415c4eb09ce28d2308c06b05ea04ea2ffc6110bfe0092410cc5121f6300216bc2d71e2d1a0e5468bbf19da2f6a16bc2d70d064a7a094c56b02511d867768f1f0ec1206e19981528993178c938412982523ff2107c6c90a461324107480b8bd61352282c50500de19a638291628a8b19a42a247bf89d214b43df912c8b071ccc2c147f383a635c2397ca430e5e291a3f7cba716d62aec4408c2e8f6b4b8c77647298a161ca4226472f948210b450545fb849e18f433985fb0ce90c7e18f8c5285fb1cb439792eb0e660bf43d447ab80f6357a3a3c56b0d1a200c36e46cb8d963d9238cc6cb099117d62fa81298fde1c62023c129008d001e09480068e3b04a438e471982521eaa2a2c1290a891b7609487b48cd304a438c463b811e3cc218fc63b063d191681b811c8b63111c402431f80f21d1c522831f02e60c3c4158abb0fe6315218fc079148a1d1c0b989b50dba0c7c2d8882b0e5e0c4c405431f80f23df431f8645108a1d1c4da8a4502e61b7428a84f50d920ff4334856d19b20e9c18f4669a3be34a433446dd8e0e16c4415872f0dba202e55d87f31756307405f87eb80da03723a3cc2f0fd601e4522880b136a3bb43a3881b04a61c3431e91110ce517ee1298ce90aea0cfc43881df1efe0cac2fd85a323da00943658196901730bc4da8eed01361cf47778173260a2aec19d84f1174e02fc8738b1d00d620ba3f6c5eb081d1fae5228c2f136a43c462647b984aa4c9a3c4cdb5070a371a3c2c5eb1016195417e82fb1df11d4e0ee88348def01b406f46dd896208f231dc17500f118ae86891ce88773fec220856882d709440b54079988e01e4629843b0c5605c4905863b136a3d145228c4d212e43c45ae462b8876314c03c89b50dba05c4387862b10e203446728f7f118619247b5462b8c562daa36ec43b18a601e40b8926d2586291436ccb6b0a8630ba21dcc5300f210ec0b89305148a26d462690f1185e19e429787cf0db23bc488846d9a1e230bc3e7873311311ae61cf84b31ad51ac682686b88877314c03c89b5087631542748c4d085a2e9a21dc1710876315218fc31f20b119e6250823d256910ee3588ba703d613a4284852d0f9e3bc439987cd1dd6193c361835b1ee21bb43138a45027e3bb464c8d5b0e7e42b404880ef0ad619e42fa87eb0f0a10ec3c446b189d2142429687cf1de21ccc52291811dda32648568ac116b91a7e19a90688c63142429687cf0e661a7c21686308d3f2f546cd8a428c63282c6cd8b848c5718c42848a47212e31422f4c8a90da91656094833906ba13a42968f710f9a1f3c7758ef11a0233dc36b86790b2a15ac2f4862a8c6340748c08a428b0b3bbc77592450fca07948a4802087132a6c3e74301815a16ca03ccc4700f232740bb89b5060218c46298abb0d3e226c2748585189a300c28584e90a5a1f4c398901d0d920d841a08b6b03be0cb41358b1900d6037c06e808f01760e2234fc50b09d20d841a08c51203a14b45b787cd0fa6077c1278eef0e623e146028b1d00d6037406f80bb011e3dfc7858213003e09ac1024631936a314c55d840b174d161608285848c0b2c645b58bd700d617760c58d60872f488467b430180f24c1462a4133817e0d640358cbe80f3311c03c8177136a0c04099824f03be0d842ee8abb248a1f341cb45dd83be2af492287cd0d6614bc61884a9015a0ff47c48c1a826704cc27485a70bba0e5e27483968b4f2a042168ab8860301e40bb82550602077c1b08605157649142d3460584aa05ac1b081df157a30c492287cd0d650c0603c8177136a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x55a098c07b0e0602142428385070604c40e787ec890b41fc976413187061c140b88167019a04c40e7907f1c9904c6927852f0f9e1ccc51681450ba214641c88131087a31a43d986f315c63b6c33584851f5e15f42bf846d052a03b4581835113c5121659489e91dda2c3a0e9cccb255e1e1a042c07b0109055e92789eb0bce2bc2042c15707060e1473c8085039e074c64b923f1d0d02161c2881702ae021432f923f0b4240fc8028ffb1fde173c2e991d2810b055c38483dd10c60e1440b81570e121c141bc851902e241ac222924f0e5e3a14245842f052a00ec0424157870a174474383831cf2074c1bc86310a4a1c3c2428817067e32740bb81570a4a1c3c28185d10722493c742852f09061f343d2819108063bbc36d869108ae1bd434b81810b5a157c1de85a52082214c14a810316164c2c52f4485902e0e440a2906b199606dc6b4924f1d0a122c24284fb10aa00ec14a8b068c6317441c183851d0e39e431881d383a635d2318c3850e0618c43f6c3dd10c518c61ee8817011e17441bc85190a4a41ac318924f1d0a14bc24587cf085e1eb41fc808500760a545828b090fda2c0a431cae90e52299a430cad10e522eea42fc52f0a5a12a42848c2880eb10f48d6807510b3014c02b910c90ab147404284e28d6b1abc012463181561ad2209c51910a210c42178f55093e104c35b863090a714642188f551f5a127a35ac0a5015a1ad2428c3b71029213e665817703de055c088c11111250b6628c8431085e400c20182d885b72e244c18a9085b316947d241598b66056410a41cfa6be39e20e6c3ed07ea00d48e241c3839a35fc0e18e66839b07346b641cb91460b6c0e481cf1c81071e0e382d91b0a072c736483b9c8a20ec0e781c11cdd20ee75181c51ccd20d6803846a8d031a040fe82aa905740bc249903285b7229472a412d825a38a208ad34b05b5021628e816f022a01d43c38085102d208612781df067e444c2d94807a10a084a3f9c54720d9183e307872926da10523f7c16702ed17862f0872e8edf0e4471e45e189521782397c9e316062c2c3b08b088dd30de419646b582ee0de43c34687a1c2085a342c35b0d0906de7969159223206dc8af92b08d0b0f247b8468389160efc7ff81488c634654326460f94d6296c2168a648c0b081c3748a6b0e522bb2300cea50fc204ac71945fd8426169c46b45d5a52e40022d3c2190b02084a26dc4db0d0a0cb22c5d2690049158608885610185161612d80f126790f4e1ec83d31b1115be2f589428acf0edc0209033018d14161db876e89131ad4173441f875202ac20f4131891204c2132c1df0acd056601c8fa8818f0edc28c815906ea031c13244619dde3bac8e7927f22a910867528e0d025e366206acd9d01aa3712069c6c903be034a20ac50b18dd104e28d842087a341fc1e844019dea25621e8c26305d50f06309860100490e2e35b86af100d0b663f981c6855b217c29742ab80024c0214ad16d0ade0f44757408d822a0dd42b0808c852713a42738c4084f714bc8bd80de848b366416c8df4842310f428e8853093e12843508cae806300c415741ef814220d20ddc4ad0ea105b60d382ba81ef44648af823680fb003c82a803701ee0c7c639800f136a1f0c03e40f7863e00dc1c540b18a4a003c0bb4037863e1c2c62389b5001e0c7c3818037148a2dac8c0850918a900de1c28383006e011418f87030e16003c4da8c4703be49f403eca4518aa20ec07b8c2e806f0c7c385800f02ee00dc31c831f0e16003c3848703136a01f44da800f063e1c2c3818709016200dc64e817707060e141bc83430d8e098c1a381e125ea06ec350816d047d06ee1318db708c20b840b6c10d0326448c0f74037863e1c2c623800f063e1c0c3848037115a2914275863118a900de18f87090e061c2c00789b5006e01f6623882b0e5e01f407b86b318a903de3e7873310f22f5a01bc00f136a0c7c0dd8383070a0d0c01b816d04224c1a01bc00f063e1c2c009817706f200dc07b81210b1505b60b6910f054506ee38487030e16311c058882b0d7a0e146db8821174e10b462a40b1a4ee20ac397809b00fb30b4619842d173501be0cb86cb08ea0912007c31f001e1c2469785030e2e386c4da807d00de048c384915b068641f414982530e2e02c4331860481eb062c0dd40b1a6ae0be203ec31f001e140c384915b0bee180c69787171c3605d40b88343136a0abc8b4806f04a641f414a82f900fa02c45e98b1716d2039c61540b184a60d8428280b11575039e0c5809d1b4d02c642880f501f61f342c28c5480fb1554209406f82ea311c18f800f0a061c5c0b88e1b0fde26d2007c06f001e3a32037c175188e0c7c0b8870300de0e0c007807d055e26d40588abb01ce09ec29782ad10a1039e4da8171063e01f4157870301622aec037808f0556039c29782ad89424ad479984d107810aae037808f136a2144073c7cd0fa63bbc39880df1f0a01ac57c40b1811e039c55d400f863e01f4157817502e2140c4da838522b6083412b800f004e01bc1578d2f0afa023c34882ab0a5e214425092b50bfa02a420a8f33016210ea155c7d30e62037c0358b18825b049470540e790662e9a007c31f0a060ddc007407d82ea0c7c28189b502ae04b403e80271a5e116c073884f1d2236e495a8d1f013a412461740e782ea) (ReplayFast.packedGroup 6 0x4a6a169c957129a10b44ae42c998b602b42fe41ef83be4a5c0f74081867e077c0e18361049e0cb40cb80810656169c2e041ef83be175440340a7849e33e2040c177014e07bc3cc826905f1007600e8081049e3a3207bcf8701ee071c58f88a68523071c34088a6850f050c192401d8ede00720d0c4e918cd016e33a86730aea016c40685ce81d712a45cc405b8d5e1adc164402b83260a1c14880eb0ab500760d082d3003a01ec02883dc803b0b4c171800b00b600ac040852506ee0e0464e82550f4202ec8a1833f003a229c0fe88d50556108202dc52500b605dc171c2d302ce0e040408e331b3204ac752401d803a183a02dc08105a605c428c805b0702071c19442d385a600ac93c807a85a70b4c0159005099602042188c97048a0824106915b0702229c3f642d3870209540159005080a0d8c0e9851902de05c42658081228610c41db848b048a082410684db22b61782015c02b034101ce5298beb0ac6319a015c02b04aa020403985d118ea3e1c3f0858680e700ac21480bb05a6019403d805100e600d41f684a105590b4e015842920fe0b8c12a85530702020417482a91b323b3c7388ec5038e0b4a174c4290a3220743f08fe485c70e0401580811f0e18046cc421b862e0cfc8d58386838b37546f281c51bb508061b2882c83870d7c365402b805606860408e8c82930e2c175408d8a161172015c25501020cfc0a481a100560824106801320023c0c7dd905d0702357c91c83ea80570ddc0d082550292154c0e1833f0a4a00ac0bb80010a320514665816f011a0cb4087819304dd00ae12a81491f7641742a981c3067e086c2dc802b0a3202041008145199605bc08d810f0f8609ba0d0c171028609540a48fbb20ba070c04081a10412080491a8b8d08064d12100c0810702072c19441a18a32095419f820104363eec02186470341080612a85531f760cfc0158d2f0a060abc22d843d0629052628c81c301020cfc29286c906ca3e1c37d80f70c7e19ac0a48201032a4984171801320020954040838105d10b8e040863f0a320d9437d866b0a4a0cfc0e186c9029208040ca9153043615f4292838102ee0a8c07f8786840327ec0bb41498c7e020428c83650df619ac36481c3067e050c1968201041202840a483811fe61a74151414981023e1c28c83650df61aac17c826f219a08c466e81488403070c19f86c906ca050c19680810086146437d82310925070e0fe81e103c60c6c190825501020cfc29281ff03860804962817684031e1c1c08d8a83ff06dc7c39234838708040f1825501020cfc0e1864d077a169491c81ff06360c84171851903fa020417c8793054e1fb20ffc1fd04aa02040b8838103fe0a9c1f541ff8a323d5424a41c383fe02040e184550925136e2e8883a8927161c03d8244854f229c15381ca88ab3e1c7ec824483870c6c04085190df607f40ff81e104aa1e1c0b7848d0926123c0e142e9914e0faa0e1c8151f0e0be472291ad08aa0ba40e1924e84d706c413591b0884f131c38744258a361bcc24f401f86c2093c19f8f7f1186007c0d8884e8493093c46181b10491056612781df067e056214cc60d0531020627080810a4a14140a3cc9d02ee212c1278383008a14641b081df067e0e4419684250e1e18f47bf832b019e09ac26d93450c8e108c2b481470ba509ae13581b30a81109619f836103be0e44196884b0a32140c21e93450c8e100c21380cf0fe215a42128185028e0cac2e985611125174e7a1932b093d109e1278f7f0c92060421388370321162e0d888c28a0b045404044e18102137612784c7144d1216363848485930b242c5448589f63fd21f5cb27165a27ac8788b10840f4b441034329803a218a10bc43d0c110236835810f0f0e101404642078b96055e2ba9204826340bc7ec826325dd0076273801d14c1021628d8f3c8103021419f8525070a055c103808100a2400484282170652084a040c13102ae02141db923f095a0202098c20702ae02142928131090a1c3c363821780a20de41c18385067e32748008217210a01641f58213016e0c842484485890a1b240288383070a421410b83eb016d081e0ab820700a202141eec0730c62002a10bc05106f20e141db8c9d00b2400484285050936137410b420782ae0de41c28085076e14642188f550c4604c43828709247e196c1ee8081094206b4835849f040e1a8429587cd1dd618120d6d043213e40ba040d2ad10560202098c1310109055e1bc8385010a0edc29281570d2e174c44581ad0cbe47d427083910b0e01660b38058835b0e0c1c283f1213206b234bc157010a174c38486310fd9174e2e9815706f20e1404285250e1e1b1c3188525193a01642c3463182ce161a2e9c379010a1c142568455876e14641fa922d25a23fe20abc085076e04c491f84ad07e904c61db84ad05b1021604285d302ae1c24098838507060de403d851900b6073c1c8833f0a4a327422a805980160cfc3f092e100b20d1c7c68fb32225174e0ab8131010a01ec1c281450e12146419f838302ce174c22ac5d10722493c29787cd1dd618c403681491b26115422d86e51fea1f6c86f8423052918c65828ae508962c2a0abc08500f604c428c83850706055c3f681cf00b7325c83f805b1f95055e1c1851902e2059c0ab85d3839e157e64b92531fc9055e292870f1116)) (q (ReplayFast.packedGroup 6 0x3dbc31186a101ed0b4627381570a1214b43e98731003a0edc395835b085a37647b886a10c4603dc3948a77013a036c05d927881ef142429687cd1dde03dc16980bb09a64c2a167c01d095a0a3a164c4e702ae0d6c6ec8f710d42188c25683b71fa6126c0b38c9e857b250c7bc89788103139c3948080854b12b46e24157803a1cac273815709422714430828f887a3f4c2c384fb06861b1c0a28363021e045c24282e3080a07a41ba832d07460a9415e828f08c9055e00e83b70a321cac273852f02ae26345db8b3d057f17bc04e82c90fed055e39582bf0a5e00741db851909ce02041ac81571b0502063e9872512ba2b3453e80810bde0274164c62300b50afe00e872b02e2067405a84ad1b790ade27385090a5a1f3c39982b7085a29b417f89cc856f29dc7bc89d4855712b476542a7854e026c04e89f0854f25bc49d419d833a252404f897e854b13ec1684297950a3bd45c842919faa2ac2135c4e9188108462548c16841f0d2c1644209849e289a008c4ad0021081e1a482a48407050c9a241d1866616120e7c2970555073638685fa8397051410741c98642080a0d6c35f068d012e0e4804a83070d5c0c141a385aa4c6203ec01d00f901161278044830f0c5c8d5418382120afa0b7c343056d022e04581e882af040c2c3411586ba04520a3cfd30c6a1adc3f09278822b0edc28c8eef1dd605940b180bb020649e47aa86230de2127a070c185032100f60a1803c808f038402340c994aa2dfc2a18c42818f1efc89685f3097a4392053c09d0ded02062f7865480b71f3c8b887d2807b44bc69785030afa0b8c30d4031a576172a015c1a3007a00e4157401f805e00c200ec01d0056149402d8c9d06c20cfc0ef86cb003e093c1c3934b0192033c053808080b70074292824f06c2077c06380d10192033c0bb805b25820e443cc40c78056007479785190a4a3274127833f06c20e1c0ef8f7f1186192402d904d1ed611bc40e8fe480b700ac00e833f049e0d84899404f83be09aa01ac9a1153624fa015c02b003a1c1429292c3028d00ae00e8525022a00ac38181468057007429284dd0e1d007601580c7006a007499689c5009e08249b5404f803a00d492180c7265a00ac4e282a70d3210f412a833f0a561f3477581c712b226241ae9175040e02ec1af83c9030e0e1a015c03504aa031c1b1805b0cc6147401584ad0b0e0edc3f09279039a10bc31a86590b8e10140d6804f07461e1a015c01d006a095419f80c706c60e1c02d9243265a198c0e582ed0a3a05c471f936b0a5e1f3c0ab87e1005605bc0e8821108520ef433986750c0e173a0b7c9c718b225220abd36b0a5e1f4439d816f0206055c342898882af26a49b3896c80b7031c01a851d02e210f4996805b095a161c7e981170fc2125c93c883f0c6a3e6202dc035018e4cb400e851d02e238fc12a833f06c60e1c0a28157022e27149b5898906b61a3c311805a82af00d40638255067e4582063c0c7039e10f401a8255067e1464020807b095a161c1db8fd310b23f2c32d865f0c6a18bc2c48f8d07da009442881830d5e3d0423440e59de2055a063c1cf006a010403d84ad087a01042b380c7076e197c07241cf803a00d492181cf0e0a2714153820905210a9e71f90ab25ad0a4600e803526d61c140e789c505221a6429587cd1dd6071c311895906ba360c8ba810301763bac68086a120460d741c18c970f190a460e780350e0a490c00e89c309d2081c105d36b138a08267ea8958840f10044cf420192ba3bd44d141cf839e045c2c380350a3a05c40e783831996045c00e8705138a38fc9b5855f05ce1a846ec8988839f00d41b181cf03ff12b42c383b70fc248fc0e641cf86c6072c01a825505f2007403d81cf12d1074e350871483a30d5c18a41cba2b2074a0e3c68f22aa0d6c4a641b7937e270c34f899281ef0b4c174835d06b2263202cc1d11c9500d601a81b706be149464e8059067e10f40c383870636071c0c381b70a32325c3d092530d5203dc24f41c7992e32740e9817709fa0b8c0ff8430830f06dc28c8c9720420b3c24f40f78186045c970403580b200d47464051933a3bd44ab40358a320e041bb8525193a016419f82d9063603dc02884a1087a161c7e9818710b240c48179085006a20d40e54187838e081c4534051876e146464e818704020a9c842805100a649e47aa841325d2127a100ce731d4e07240e08ed51ca631d484280510861061e1db8519193a071c453829118ea000410581fd041215ec903832d030e47d42188ae309b220a40ad87ee81ef0b6428c8059067e1b247c386fb0dfa03dc1008cdd06520a9c0e583e9200e161c818846a865307f40ca86c085b301642e8807b038e0c6a103c59f2191039657191ac80b31494072843d193a0de41c282070e1e1b1c27d82e3246a146464b8c9d086201642af4207836e146464b8f3d0b52489c2124157a222160a072c525193a0e0c1c2801d0a32039438786c718d2081c16c8d69016e01ec0ab908485b3327438786c706f20e142e883b70b0e12b402c82d8840f259c4b0896312da139c21640e58a320de41c18385063603946b4807b040e055e256885881cb14642e892d10b96161c25687ff02ae0e842bb80e508d50c6e00e896883a7332c8fc81d2840f42148008207016d0c561ad898085d3105416942e38d9a) (ReplayFast.packedGroup 6 0x741538203065e1f948aa9245036606c431181e503ce0e0c214c341087a13f40c2811102b6008401d8795231a20249328f72884b24fc04e89f4882734642858412828f18dc0a3442189ce104a20ac1b5048d104e296850915a1013e000804e88073de45bc4401959e44b453c43e994ce062c53c43dda25a2dfa1e4cf811ef22d1a1dec46f05a90eae3e68eef1f0a303a1d1cf811ef22d121d0c50b1a310e2e7c08f7916910dd628d8668868f0bdc02243298bde294218dc3f909090c5664c8f7917010b667bc809f26a90afe09f874522dd022e27d848505c6022a070c0e105b10a469828ba2804b00945cf82bf004a0a4418a84e504d6175c621431585d226bc0b88ab1259630f2148c02505224c146214291804a0afc1748171062a08461488210862b00944d78ab122fe439a174c4eb14750afe01282bf135e05c43948ab085a3163c02642bf857e146400e802505a2310c4d78b6305d203e462042e9987a0b4e84b8a3a85a310b461e42bfa60a009462182bf004a0b4401282bf05a6260c16742d3804a26ba168c2111faa0b3e0b88ab0857f009400e9305135e310c1ad8b63147614248c1916f094208443e0873c854b0e046dd420b9faa084201ecb831f022822012c03d004a0a94105809d1772031e27380c684170a94012801d007a082c4c542a5804a007459d402589ce00f401282a50e520afc8ae82cf02e22b3a167c03d004a0a9415f915d18c62b6452942bf854a007415f8b7c859305c453c42bf857e05c4273872914f10afe4ff90f116f10a9600e81d31386082e3df850b12b205c414741d3803a25ea012c02503a607fe9828bba83a7009400e803d09ce142429687cf1de2071e5dc912d1675029e29787cf0e66029a0ccc9730f8a2682012c01d007a139c982802503320d8c0e381d30416274c2c38171022e02d40ce81ff1b85082e273850906b61acc3e687cf1dd61ccc3a88171057e12a45ad41d38a324dac4e283b7087a0d6c0e98494838f0664982803d038d0666012930509ce0a941058729087a06645688fd306b6074a152c025260a007401e84e70a5e1f343e787d31dd63bc439882c90e520a94284835b0ea229e48ae809d0dee2a9a164c52f0f9e3bc43e6801d007a1a64101897b0f8a12644ad4025a60a00f42508025038f05c429787cf0e66007427381c705920f7c8b7915d14ad0b2629787cf0e66139c15582bfa2de0af68ae8a52856f1ccc77689fe855727fc3b08b7c838f007414740a79ef21f144a340258942139c00e852f004a1ca43e98731095a2a940538a78804b4154250852f0f9e3bc43e68eeb260a007401e84e70406071c20082a70c460092153c9c3225a25ca101c9c7225a25fa012c35f0682050c250852f0f9a007421e84fd095a0b8c1c88203080a07a4365832d12b209a416a83bf077a00840c280250756056c341846d070635ba152cad3225a29f2147c97b1386150c4a24231959644b453b420189522aa20ccc4a91549055e8968b2881ef1a7407f8198810317ac2f78a7a80eb17ac2f78b52807b00f404080eb0e56274c1ad850900ea1c241a184fb1e4e17dc31686e10d22178c92193570d8e139c292852d0e2a1f3c35087ad02ae03da087c0e105a9020603a87090e561b1c273852f0f9e1eb4040810f02e2144c8978d2f0bc617dc31682310406055c1fc86b7081e0804394809d14f908c603a8709021e44bc27380811a5e178c29787cf0f5a376435081578d8e080c07083f92006103c22d850e821f01d4384872b003a02d4087819d1b85043e29280750e120d0c27d86e10d223c9c30185f7004a4d5c040801d0d8e139c6ec86a101ef14641de8fe502ee05141b1810f022e3fd41378405217d020629787cf0f5a1f3403a87090e561b1c27380810286140c289912f0bc603dc4c68b3d1fea027497f40f780ea1c2489785e30a2605c4273850302861b1c7fa80e107f20b54207894d013a29b2040c52f0f9e1eb403a87090686139c00e82a7016a324427d848510863c9a03ac03d0e561b1c2738081094213ec21e80eb13a60d6c38a851901ee1a8424a814502e200749b580750fe202d41228385102d03de4e984a10a1214b43e6849901d610b42548aa2810303dc297801d0e562eec040819d016a08c40ab40818a3200740b880e1010227120abc0f7003a1cac0ce80b51b6103de01e852f0fa61cc43e787330f9a007439580f7051e02d415e815713fa08c2147c01d09ce05c407082d515460b4c0538a7682af14bc3e78733003a02d415e89fd1b6103de00e872b09ce10b407b80b5054e055c118c3851b8503de273842d003a05c407082bf01ed03863638203080a13ec0a182e3077a0efc0c080e082af02d41538db0828f171433a403d807a1c246948157094213ec21e858705c6051c3164157807a1c24155403d82ae142400e83b709ce14b43e682d504620a3c01e82b6851f0074147801d02e202d411882c9054e0a92118c3b702ae139c284852d0f9a0b5400e83430d8e0b3c15b81430a060b44250843d0b0e1e9424282e31fa610140f482310dd10b4627383b702ae142429687cd05aa1cac169801d05a20afc542428f89420a3a16aceeb1dde14646c8930b05aa340215fc4e70a1214b428c82d9057e29b216cc5090a5a1f3477785191b223dbc98582d589b2211a07bc5090a5a1f3477582d3038e))) (q (q (ReplayFast.packedGroup 6 0xa2c13f822503a90ca628484a509ce149c1948a11085a318c4058a4e86531f3c39987cd1dd614243d4876105f61bbc631862517710b9628484a509ce149c3e7833f0652093c1a382e51286251c34f893c8653142425284e70a4e1f3c19789c3076a0ca2197c943085a24ea14ed24305fe0a7428484a509ce149c3e68eeb065e1f347758cf114520e863e68eeb19e21d84609432f99e2267a039c4a509ce1d8403942e5912a2a6c4ca429d85fe139c12a905506c60a7474682550a12129429387cf065e0d8c1c18509094a149c3e8873b13d601ac15680bb20d6040c09d82f5143e402c020429d84aa142425284e70a4e1f3c3e68eeb065e1ccc19f87a906a21d8417d80ed0dda01cc35082f704c6198c02082e521420a72197c33f06520bdc4e180e512890ca625285090637251444a899285ff00944da807d0a1229148c08b6a85c7372c3e6428f9c720e0c71342458d36447a108c35d1001082e6788a9e822b0454568416189ce058432087cf0e663de41d1853f16f9058636c8c52822b2eec62a811386b22002087c4eb1de901d603582f3027500960128075021e044c0b0410f851e01d2063c9ad22de2d8203ac0751562043c00e80c700ea142c82a8c3d16c6310c80e87bd1881043e03a8ab100ea031c82a82110416031c28486e7003a149429787cd1dd6045408791550e1e152476986510ba23b3a105c01d00ea2d844848509004a087c29785950f9a043c61f41d394e20cdc0a880ed0541067e4e88f811515031e0128375018e058603a8c4281eb067c29740c78a12031c0b88244818f00941ba80751886031c0129055068241f403a81d304d603d43d282f881eb031c82a802500ea00740e9826b1a5e1a241a0907d04a6198c0b08a71151603d45304161804a050c063912f0c060d0483e836104a61b1c037832100ea05843e6820b0a5d05862fb850902c200920e9c509018e009482a834120fa094c03a852d0f9a3bbc77581d3225e17dc2178ab083a7142429687cd1dde415400e80c70c9e01d4012821f03a61f3400e802500ea18f45588eeb1dde094c1b092450fca07940f383dc82c33bbc0b042d594763e045e740c7804a0dd403a8c43018e0a3e0b88509048b007403a89af16c6460451d40c7804a0dd403a8c4300ea1c2428480c70f9a3bbc00e864f004a087c12281d395623e140e942458f9a01d40128ab104a60cba0e9cbfd11c216545a540c784d614b203ac075004a031c089c51d19ca131c4078f2f01a212342478113070a092a070c8571dda25e2063c28f01c2074c063824514aa0a9e04e84e723023de425e87430f5e103c2f78c64848b027427385090d6646043e787d30f5a1cc43928245149d031e0e980c7003a2dfc00e80b5004a01d427386b30f9e1ccc3d689ff01361ea416a840f05f60fe47b88623054d0b562f186b30fa61cc43e7873309ce026c3d4835105f63dc431180db01be02ec09790050996456c155c3852145074e0e984e7138a142429687cf0e663de44a242a781a240120d8c09d06521e22063c07502e200740d88509018d0386070828f82e201d2070c0e100ea0094292825306861c249378253028a13ec17182a723e5038603a80e1004906ee49c8f8112e1038600e84e7036214240ce903910be1f3c3998ef101c20c548968a568363139c29687cf0e6603843df8f7914a5038607083df13890386155828e81933bb45be40c78192319a03ac1b101c201d429281bb05aa02740638ace85ab00740708a7883632564070c50b09ce038429687d30e4a1cc43e787ad00ea00940d882d5004a007403a850b09ce14b43e68eef1f0a131c5a841bb8f7a05da0d8c51b0cd2139c285852d098e0eaa070c0750a16139c29687cd1dde3e140e982ff0f7e270c3de8735127d01d603a83a1084101d607087d30e4a1cc43e787ad09ce06c416a801d00ea29e20d8c1bb00ea2b22070c95900eb03840dd9055003a01d43e787d30e4a1cc43d684e703622dfc16ac09d048b17bc20780db047719541fc80bb0c4640120d8c7d30e622dec7f08b2a80eb1f3408785250f9a3bbc2858f85003a1c3c2a481b11da601d41d541b18f9a3bac68086a122aa188c77791cf01764c2c08180250ebe06c416a9005076e10148bb807b1d1a09140c283810d0503860dd90550476139c07089c484770074292870f0a92018c76941bb89ce104c27390550f9e06ec778823b0e12140c8ad89590bc61eb40a1831b003a29e211dc01d0801080e2848a790f8a2b3a0ddd0550f9a3bbc2858f850f9e1eb40a1801d09ce009410181bb0a061c248ad85e304760ef45aa831b813a0c6c20743bd8e12140c8ad85f70c060d0483e86c704a60d8428587cd1dde050c037832102c31c2412983610c5a0a9c31b86b705d6091c081816084771c24281915b0bee11520ddc2030fa61cc43e78ef120aa00740dd83bf003a00943e6825306c249140f381e51dd63bbc3f2823b077a0f760d981b1085106ee1019055003a06ec3e78ef10fa61cc41dfc3dd17023f8459841bb804a06ec3e6432f87060cba0ddc25306c249140f283410a160e0c27e835d1dd6126416a81bb077e0614341815a840741543e68eef0a163e1410189c50e12140c8ad85f7004a11561a0907d04a61f347778eeb085f1f94153c70926ae18b40d982f88407009412983610f9e3bc43e68eeb1dde) (ReplayFast.packedGroup 6 0x3bbc8a6880105f62ee48348bb480e7098c07e8207008500c60398031006a05b46bd8171006a033c2528507260a139c29587cf1de21ccc053893901c225f20b6c03500e600c40678d7b09ce1294283852b0f9e3bc44a58035260a139c25285070a561f3c778880105f6018c36b89c280e7080c01a8025136a1e8c2839305036d01461e48f81072642b2018c07300620142032c35302d900c601a8025006205c427389b5094a141c29587cd1dde019410483f280cb044c4ac4031806a415490580351af6009401a930520aa139c4da84a50a0e14ac3e8873b0f9e3bc43e6877d050204240188cab054e1a841798261058100c61c289b5050204240df852306ca0a9c1798139027603b403283831ad24b4401842a792d6259c42b8936850324fc4d08857133909860d38988844b4c1401a405180e600d411280cf04c20a9c0b884a509ce15cc1408050854f093c17c84188503139c28384a50a561f3c7788281129e47a44ad4281894a141c27388011dea0bec83489a084c300d49059054848b148c07c40e58a3e03e2039c073068e03920cacef10e6638020c9c6c9068a1bac0f0836b04c6051493481950326155408691a107a21042072c073068a00d417b80cf0f7203940fe868902e21e8c27384a50a0e14ac3e78ef1048a255c881895a83fb0dac364834504c6050c19681e124d20bdc977839b0fae08fc02f8f6281cb00d403980cf01ca1c0c930856c81cb00d41a282f70f72139c25285070a561f3c77882630d92091413086eb01ca07f414f8689138633f42b786d081cb0bdc4a284e7094a141c29587cf068a03944e14261a6b624d2122c50709ce200408982fb131641a44c34073806a139c012822504061b2412489b50176141c252852b0f9a3bbc7c58072844b009410189b509ce05c41124203819e00d41019054844b2564105c1131311080e29180f909ce141c252852b0f9e3bc43998203127a265442b93051321080e6cd89448377098436e40cf804a26d2050c30b050100d601a80a1004a003c06789c5094a139c28385290fa61cc45978fe116fd05b6179816c819f028427380cf0376080c012800f094a05c41124203804a082c00741bb819e02844e284e7004a003c28384a50a561f4c39892ab230d033e01280a1001e27140dd84e70a0e12946328bed0d3e319c36380ce8377139c0dd8203041605c425284e7044b29ac77a8b0084170d1c0b88aed022629aa101c1bb0a0e129429587d10e7601d41018c1480eb042403a4203868e05c443041bb84aa144c28384a50a561f3c7788c6717da0cd436b85e3062e033e0678c151dea04560b88ad0819f141c252852b0f9a3bbc0b88ad1022a3e2c05d8248814300944e280a1019e29541538b7e819f06740dd80cf148e12943cb89ee819f033c9ab831483772954273838b019f1ccc3e7864118a9028627389c500fa129428385290fa61cc4597806b14aa026c06f4035806a05c40dd80a1004a003c27382110d661f4c39882028143089401281bb0142003c35987cd1dd61f4c39884e70422082c363800f0422033c12480bb0976299a067c211019e2a1a112c025001e06ec35987d30e62028427382110a2605c4101ca791fc2299a0f7c6a708fd02860b880a0826329b43df8a888143139c012800f0422129410181710376009400780a109ce0844292870f019e2a1c1278361068207bc9648a66819f10b456440a18376009400784e70a12129429587cd1dd633c41088131153e0d1c0ef836104aa1f3c77883410286139c5678a91066a1b5c2f185b315420284124832d019e0c42098c4e7001e129410885090a561f34775820b04aa2a1c6ec86a1044a0bdc3318041026208fa112c4a504222a1c284852b0f9a3bac1ad86ef159e1f3c7788a91066a1b5411287ec8377009400784e7042201ca0b0c347129d01ce0b88958806b01cc17f803520aa05840dd816109ce1424252852b0fa61cc44ff8fe113d506ee2738509094a14ac3e68eeb19e246045a884a509ce142429591810f9e1ccc1a880ed0eea0d0c5a282f7048905862738509094a14ac3e68eeb19e21f3c4a2873306861b1c2528509112a3de44b8897305ee098c37593570d364c1c14f85db1e9901ce17f84e70a12129429587cd1dd633c401a802500e605840dd42a1836228020ddc03514a614243df89fe83330af44ff416189ce1424252852b0f9a3bac6788761230205845a9407389ce14ac3e787330332029c0dd89390a7e25f201ac03520aa0d8c0a2802500e6077c08d829d81a20c64672427f9efe0cac0ac81b30bfd01ce17f829d0a12129427385270f9a3bac6788073181e10b45c94073a0aa0bfc14e803500e6139c13f8a4f085a284213fc509094a139c29387cf0e660d443ba80ed05422f942168b8880e7139c03981df049e48dc28484a5068e0c6a039c9bf085a262201ac2ff0a12129427385270f9a3bac67887cf053a0cfc82a807304fe093c01a82e5074228aa172c24f0a12139c29387cd1dd633c43e78c0f0bd60b9213fc4e704fe0ca43b08c11085a2e52194cc0f085a281213fc99d085a2602039c2ff053a41541b1807304fd0b96778850909ce1b5c17d86ef0c460e3a039c347049e0b9419f85250e1e01cc0f78329259227b2194c509143e1a7c527427f85fe0a7419482e4844b149c3e8873b0fa61d8c035882705ea)) (q (ReplayFast.packedGroup 6 0x180c158834f00a1001e00381570059001e02a8171006201cc01e802d0a4a009403c8007094a4bc401987d10e7626bc03a8b10800f4bc401987cf1de21ccc252850704e22ff44708a2513321b0c09f91831932356c856873f1696023c048809501de178c2b585b317162bdc035828b017a001c38e930510062fe434685e508720fec83b40558a4a009407c8078805b043c01280cf001e129401e807300621494281800f00aa1c0c2a7811f01a644bc71a84b308b6115c1e282af1bfe38b4181802d0732384c3cd871f05f238a413c818f05e62ef2087c0cf02e20094067800f01f300f401884a515622fec1358ef4819f033c03980f9007a00940188c2f0a0e1294558810f03260acc5fd410f977a043c50c419381e228ea069c109020e2a5a01ec0d302e200f20a7c547029d034e069803d0f4601ca069c03d00e600c40128131063e09ac01987cf1de21f3477786c91562044c7c580bb188230f45cf804d04922d8a01ec0d300e600f407cc52301f201ca01ec0d3007a055e6bd8072807b034c0398031004a00f451a89d102ae13941ed41578e06044c7978a08829f18cc239403d89d6034c0398031004a1c0c61780330f9e1ccc0cf81131e5e00f2098d30500e5034e978807306d61b240188025063e00cc3e78ef120aa0514067833d04c61bac0698131147a01344fc804b010249a40f080ff0d3a04342aa823e8263193c19e826305ee1ccc67e8157067a098c0a2836b0326012c040926901da053c047869d0d0e15541c28caa81a7098c17b92f101a64c1451c40d3867a1ccc67e8c3f014e055a067d2f1004a00c4069831e80e701cc0d840c7894a14241ab86a7037e12dc657407380e605c40128031018e30bc2528509019e12dc27581bf1449033e01880330f9a3bac6788bfa818f033c03980c7026205c401882e900620d8c0a283430d8e034c17b82630dd64c1c34d85db053e08147a640c989f61a6c3374073806200940398c2f0062129428480c9096e07a40df8a968193084401982e3152d01ce06380c9033212940188073038e00c45584199836e032606381310062033c0cc82e90192084401987cd0f9e3bac399844b033e29fc1a381d283332abc51c84eb0421031e063819925e1031e063819982e20662063c025006204c418f80330f9a3bac67887cf1de21ccc0638a2517fa2fe464c878f215a112c0478b4b0bc616cc5c540c7806204c4012831f00661f3c39987cd1dd6031c51e8c3f1f02055c2258bd1068e2e82063c03100661f3c77887cd1dd6031c225804d00661f3c069833d05ee098c5b1804519fa2822063c7331472031c7c0833f076a2f320ccc031004a066427491e10a7230c20ccc031026206640dd8211155e084401880330f9a3bac2258a7f15661f3c778804d14e233c454b87d30e6214241a3895315160cd424e85e31542092405d84bb14c106ee012800f03334bc401881bb019d04c60188c43026205c40988199004a00c400784a526ae078c0f48a8b10462a5a0f4c10b17f5078e0398ab1038f041c0fd874d179e2c444d7873b0c2106fe678810903dd066614981988377084455841b7804a003a0ccc199036300c46214199826200c4012800f04220b3a098c03105d204c20b6c6c506b637643c586a30d4a06ea0abcb6522de26c2098c031019e034c9ab80d3147600cc3e787cd1dd6310c678833d18820ed45fd40d380661f3c39982d4819f00940188c2e819328fc10889d0814f0cfc3dc406584b60192028c4730c66199201ac63d0efd00ce283885c806300cc0b880350066148c07c84e7006a00c40198523014e033c25285070a521f3c982802500a20cf406480d11e5e33944078383070a1a4c12583210eb20b7a064c031006a4c140198523014e033c28384e7094a14a43e780b50a9203248c081b081933bc439981c701920662043c6b1010e07a4681841080a3152405a8ef10e66139c02882a10f7e0ada067c02501f20c7a053c035006609140198171006a00c401980a7019e034c273807d094a141c29480e18fa21cec514807513d5034e19f86c90dd6012c0f1869d0d2a190a067d30509ce01f425285070a521f3c7788a4f14a647a450f40a7806a4c14018807d094a026c13d806b07d5020619f819300b70bdc83a404b867e064c17b9016806700c401a8525009608942738025063e129428385290f9e3bc43d687cd0f6e00cc01a851f014e08c404080cf0262192c40786a100b6141c3df8a78819f020428f84e7094a141c29487d30e4a1f3c3d687cd0f6e0d9432a86230dfe1a84067805b94f60274207805b09860ebc23d40cfa2ba29e2053c4e7094a141c29487cf0ece200418282fb014e20c48348b7c814f1f4c39887cf1de22de47f08156806700d4019852500971e8c0bb4033806a029c0198f23008900ce053803520aa4c140678acf006a41540129305014e033c273807d094a141c29487d30e4a1f3c7788ac90bd61b4434481fd023e1a240fe851f06ca1fdc32b862322861bfc1c183850ab2477c30b915f00663874730804b1cfd033e273807d094a141c29487cf1de21f34777914d10020bec5dc84e720d21b5414b868903f9029e82a8143067e00d41b286c9004a029c0ef824f01a6192c16b880e814f4c140538acf09ce01f425285070a521f3c7788ac923d20b6a053c4e700fa129428385290f9a) (q (ReplayFast.packedGroup 6 0x1ccc070ca11230a2cea03cc0070a461494356844500f205c407084e900661f3c3998ef1047e2842070c5230d5a2ee2020c6a7178500be070802f008205c4003842b17d601f4003842b01c61f3c7788733047e287a093c3fd2379038e019864109d22882070c0410a4600bc0a2852502e203844b88e3f000e1ab44ca93051322013440c87b10d76078a070c171000e00bc0208523028a149435680e30d7601e428384a501c2049a071d305008101d603a8a2081c3141c27480330f9e1ccc77880e10d1201d46ad8c99215a03b4047820680eb27cc80e8a1c808300bc020899302e204a40b8807d003a149403980e31446386c3208bef00ea1f3a071c64f00e6129470d8beb01c6287a020c02f008205c4094cbed17ca10b42758a1e808300bc0b880411c3601ca020c1450a4a01cc020899712e224f44ca816d048901060398bed008212842548beb179208f450f40418a12049c274852b0f9e1ccc02041279442460c5a340e199ee1cfc4f940b7825a04bc0958dfe810f02dc8498d68810335746c281271aa501d627c87331de2356c64c873f215a03b404786890bc6106c025c4d903ad00be043802f02e2012c29180070d5a01f471f80330f9e3bc439985230d92051440281cb128a02e44e1404b810e00bc29186c9028a001c040804b01c2001c03e85230d5a129432087d10e76304c03a8b2c81c305c400385230d5a294a040c4e9005e021c003807d094a141c29587cf0e663bc411f8087005e001c29186c9028a0384025c0810096114440240e180fa141c27484a50a5605c40704087805e021c09481710e06001c4e18e3f0e221494104807900661f3c3998ef103fa08fe64c8d5b0e7e42b404780ed0d12081e2f1820683fb24e402689428253021c01781710e0614940948079094a07f42528171000e1c4429186c9028a13a401987cf0e663bc440281cb047e02e664c90ad011e1322043c02f067a1b240a280b9195618fc13082f7010d09860178711067a0dc415a4087810e31a401241fd8b7607f211fc9ff05a2293a0ebc4f90d7211b2043c5a506e2051404341298d92075a071c35b09d632bc34786a30d4a189c071402f805e04a411f8171000e386c98385e309aa293a124c5e309a908fe094823f02e20924003831f04c2001c3068255028a0542130c4a506b6031c4ff8a531452077427480330d1e37643e686230d421db499c928308ed092e353899e84931114003423f825205140b880070a4a08fc122c6bb00f108fe2528e05045108c64a18947009a24e2114c44b149d0546290823e825305c452a402f805e01ca071c50909d614ac3e7873323063bb428484eb0a561f3c778868f0d8a04fc19d84c10daa14d4094402f805e11140718445045213ac118869b260e1f0c2f18037199e1f3c3998767048a0cdc0ee815101da07d40c483830545091634d87db16fd08c6275844504520c7c66787cf0e663bc427c8c6706761312114c2290f86129401b40e381c60d6c27582310d361f0c3ed8037094a1a3c3128b7884630d6c28486c509d604fc18f82290d1e376429586270c52189435187cf1de2318c19d84c10daa14d43a340e386b6142427580e304621a3c8c18625137d08c629081450d8e201422084a10749038e1ad850909d60c7c114868f01c6460c31289c08453129418f40118022161a017c14b005e13ac2228231063e08a4122833b094a333c3e787331de2326456086d6848b14840a28b810c1a095411fc3fd043646f479f845f0e9219c2017c521028a0e34017422986b61b14327840709d604fc18f823f06761294667868f1bb213043e786270c521a8c114423f8a42051410d8f3f16fa183420f823e846314840a5814503d600bc18f8231048a0cdc27584f9094a333c3e787331de2105c64942458a0e271c252918282db1294071c35b0d8a077419b84eb027e333c3478dd909821f343e787d90c4e1a9c2f887830e6614d40b680e302a108c61ad86c5028a052c29081eb005e0c7c28381dd066e0ff4275813f0436117c1188679199e460c6ec84c10f9a1a8435385e30f06267c8de825906c60bdc136900e847f0e441f14231863e12942839183138508a677885350daa15ac2fa422580f63662018c03117a1086e31a83fd0e32164c0f883a723ed08260a2832483c30784787420783964bf2101d0ab000d01065a28beb2136287a017c4ff06923ddc78987d5008216d40178fc283fb2df48c28a5283df3bc42f441e9818e304a0f1c03300f1075e98d800683a712a429741c784b60d4c37c40cf866213bc067830b25cd06ae0d582290b1a075a0dfcd9303770f4c04841b79b2a415c1e68d8e80c3018408e415794ea055c547417d82fa311a0d8c8850c39025627d8094833f0cdc16c402d8e0200b20ccc4811025064e1d4810c831f0e0c701417f820e1d5a0bec4a7183d055e0c58a62823744f47e3402b869e140c89a802a821f0c84133829a81f305f40bf878281df0cec41e40db83be0d8412a833f0e121c5c30586df099e086c37a40d3a1ce4a843a940cf813e4c8c7bc40bd992e02ec98e401790ca1cf2006c0031a7215f4385834309ee1b1c1b0824f03be21c4674811b002e05d414485c104fe09bc0069255104102561a686e5260e1bd2048ceb71d920f546ca4055817e188c3c240518136036c76e8878807b0bf406d402da25e) (ReplayFast.packedGroup 6 0x10e021807901622fac27489930e522a42021c043003a0c7c28380070d92013419a81670286316c0568501093a178c0e7408d89d2082a026c01d063e12944e1852f0f9a3bbc567844d1771010e00393050d92010c0a1804d011a035408d82d103c3129405140d589d2001c0a1898912b2044c051408d89d2050c00389bf176a2b244c18c6920c901360588007260a270c5678b7d1772142c419875d011e01b482480d480870234021804d0236425c44e89d6823729e42058b3a809b25ec4a284370099010e4e18acf00861ca45dc408da60a318c0b3831f137e046c3118237010a1a84564808d181d046e5bc8bb502362b220b3c4e90fea059a0e7c51f089d072636290ea83773f4486c815a8237113405f8359023506d676f881a823b077415f405380a604720d7c2511e2d065650a8823140905a601282111521059e4eb8113142102f67778eeb112e473c05e915481170c9c04540fd8a4203f2098c3530261053e25081ba80bf0d0c02f41398aa2053a090c14504c9043e03c8b86816309c4058410d814a0782037c36700dd03fe28c882881fb05141f140f7929a46044e640e995a214244ac918113ad03565528bc91846309c19882348193265480e89908183109451240b98662062c05c40a1814207ca05cc2ef050502de7af8530815f06744d940818aba056a03fc4470585017e384907c80b3115c057404389d213ac5294025808609c40588007004a1494022824f010205da021c0070172010c252804b9142003a021c0b9044e017c274807f0a1614ac3e78ef10f9a3bbc05c85010286016413880b104a60094292804301fa1aec007811f10023e2c9b482fb0176157436b86d50bc61a2402591bd096611a4235843f074e11d405b407f8172089c02c827101620d84012807f25ee2b4203fc0b90286009437382090d762aea02fc05900fe02e4113850104e202c412980250a4a0304382866906ea1344007811f094a041c71a84b3073e017c07e8de68183050c70d81e901471aec00740898952309a03fc0591c3600945674059800e149401281770086028c25f80fd067a09c405880c900b20e0486287bb04c6022464e86bb023e15a4060807b00fd030627c839f07763d54060843080b3149401280c902ee03f406a8059094a003a02cc4a109f210f495c92a300f6174402c924e81ab032429280250cc609c405881770086028c25f80fd193a1aec08f9369004215a406a84b300f61e7a06ac4f9073e0eec8a88f550183030423640c98a4a00940bb827101620d8419e8c9d01920e0c1c280d50e1e010c25f851f0c96201422081c90b79035625f80fd0d3617242fc40b9804a415205bd0ef048e06d42d540af9a7642a2040c1df041d016674980591af901fe05b808080bf051c0f885d91099012631b8414804b001c012827124da02c2012c27101620344003807f04e202c4797817104e202c4672804904c601fc05c802504e202c41b6814502d20cf41278381094a017c8628e51039e06b414f845b1a69017e0a2836d04c63f9c3e1823d021a03fc1d480f720ea18640009271100901260128471043a340c44286bd00fe02e40ae82710162087c292833d049e0e0405780890242017c2528049209212ca024cdf701aa012205cc1710171030634e86950b8102e613880b101a2001c13880b106da01fc19e8387028a02e40ef81870c26413414d40b981d201fc19e827101620db41c38663004a3394283847104e202c4081821d1a06221406080af1bf241bc71f852b0f9e1f44778873b04620bb409c80ed1386065469d84f91de21ccc05c8fab032903a63e1807f800e09c40588ce502ce01fa064c6c90d8e1c3a03fc383067a09c4058836d0a4a011403f84110e1e0e1406493070b92043a03fc2710162011419e81450a4a01fc13180c90e1e359443b83852622468203fc02508e209c40588045067a0224090805f070a01141b6852504860c84064807e81830c840744025835e009406041af888a030618f80370f8501fe7a2870e809337dc6e28ed71ce61f9c03f80490b3203040d7423d83ca3c3a096c009229d02c60588079005e04b2103c6c90a3e10d20ffca9d009a29ba096c1ff025907a60f48c6683ff12941ac917f197504b6003852503fe08f417b8263000e081c70d833d044e04b40198acf0f9e33f44eb423d840e4c141044207800e14940ff82070a4a05dc113c2f72435081e1038209953e031c5684207840e082400390d320a9082627480330f9e3bc4564804d14f1081e6bd8ace83ff434c0bb41fd9e960e041c28e2883af0ecc11340b1805e075c05841ef8ede00920ebc02f03ae41520f1c6bb0049075e450802482db39e41c28ea48263077489d412d89d213ac4ec40eb9c3604c203ccb89005e001c292817700f2386c543833d177213a40758b3b04aa01f4306919d264e08445dd40eb9c362ee4274833901d62e4c13182f7025a20441cb412d86be435c0ff40eb89d21fa477a874b094207bc0754079800e415403c8a87176a2ee4285901d21a62cea03cc52500f205da094c4910b7d01e618384bf067a1a6c3e185c901fa2b82017c02f00f22e22071ca15141e27c444f8a1280f300bc03c807300f2111409480e302e201f4094833d0a5e1f3c5dd8a11018e2e4c13182f719fa22b45dc40e381c62622094c4a5174d038e0b8852f0f9e))))) (q (q (q (ReplayFast.packedGroup 6 0x20446180bb09762782044c0d1028a0a74461812101022f12008c08d015a128400884eb014a142400384a5063e13e421e808901de0c22052c0110066274c2528007063e0e7463340118086129418f800709520044517408d868602b4052808d01521294284807d03de03a2054c02f0066274c252800700fa02aa046c043094a01f40038a4513fe0cc42548a2f1452096c17880b10eee0232052c3430d8e02b425080a50a1202a403e80e3000e13fc07485c901c103a64da91811a3d038e05483430d8e02b4250804309f6001c2e48a4501c310f403c8145022e14742718fdf07fe1adc35a40a9894a02b2052c343015a00bc01980a513a602a425280070157038428580ab15a103860088033136a46045b740d5805e01f4127833f0712333a040c1df067e070c0d983c115420202058c03300e63bbc3f489ff148a111407440ad815a142444a80b100f2010c017852f0fa21cec67281030c2227aa058c043128902b62f380a48157034421940a98fea01f2052c03300862952051c6c70c2a02060bb8021828a0d9c0ef833f0b660cb405580a504d2155c2c5802080f34154021c17100f200cc0398143014600940218539152101e60218025009700cc5f64043808600bc0408253006601cc0b58501004a0b240b883410376299c1f480a8808701e402184e9006601cc108804a8153418c7da4081810212940b34081806601cc0a180a3010200bc019807300f20cd402184c10bc60c0428484e90a561f3c77887cd1dde208c0fd817103fd020603c8335008600bc01980730982178c180850909d214ac3e68341006601cc01780a90422020400740a9859240740b88ac880f300cc039814303c200cc03981430d7601e2040ceeb1dde14048e7930b22aa340405d81030c461a8491e867d030a0444040407982e201e4021800f0a722b3c0218171001e14e4533852f0fa21cec3cb87a7104d01e60b88078811b4ae4142921c80f300cc03981430d76003c4ac85390087010c0b38033022a129429787d10e7600cc0838611165d013e1a58143009d01360ef83670d9611d4026404f909618f4026c25103be0d9c36581af0366013c29b8214805f02340a28033015201cc01780eb009900be054803300e602c4046852101ea00bc0a287f5094a01e40758a1309f2086c19a84c11e7e178c06a40a9811a03d40a280330152142403980b1015a1aec070807d1416460459b40e1811a14840548509006601cc05880ad06c603d401781450fea12940ca852f0fa61cc407080e314260cd424e85e3024e0e4450388050dee1fac04780bb24e241ac086819281c3129405680f50162023401787f50a5e1f3c3998033032a01cc31c80e081eb02b401980730152023401781450a4205c407a80eb0e3213e435d821b063e3cfc22f87f5094a02ec06a85e303e20ee407b8335098103de518806d055903d60198073015202340a284f90d7603d42528037063e456c124906481eb14bc0468171015200bc3e687cf1dd61ccc6cd822881ab41641d480f4815b00cc039808d028a035404680ad005d03d61c880fc816305c404640a9811a05c40198073005e051435d8c5500661fd452a408da0aa050c00380a3022602a404680f501ee02c410180070a0213a40038509094a29e4548852b06621f4c26087310bc64094093808f0dee2a92089c0a9011a001c70d8ace81ef02340e740f5811a256203cc07900661fd450a408da0aa03d40a1808d01ee046c10884e9177102360a180f702fe009407a808d0342044c5f584e902d1044e22681a102163bbc3e684a30e9a1c8c39d874f0ee202fc1ac850b094a044c08384b709d211f430881cb16f9068601981a10225072e0ee81d6811b03d404689c282ff080c05440f783c6003a07ac0071c3602a607a80a9159103d607a8509039601f4054817f03a603dc53641d3806610b427580e9139505fe0e5816681eb072c03e800702fe02a40198abf14fa228401989db09d603d40088200839702a40e981cb150d074e05481cf80662b420e5c44b104a1ec465a417f92b202a629281770152059e0258006815314e4054811b80662eea054c0070152113408d92cb1dde1f34297876f20c9046e054844d1dde1f34003872909d632d40258033148e074c0088a328153262400385250152327406ac6bb136902a602189bf0c4a05fa021c9c5006700cc021920b00860354019c0a900864c3c01280330236059c5a2889d1521059e0199305004a2f9208dc02517d500ce01980a980863d14003403380864c3c01980d5008500ce019831f000e0a1c82a4033806602a428384a50a5e1f4439d811b203a29e4083861115bd046e05484a50a5e1f4439d8acf094a041c3088b2c815300cc4ac850b138640744bd4033a0aa010c98289bf00660c7c564850b101e131c350845d181d00ce00385010286010c982811b0066074c2748c252092192c10380a90875046e9828ac9020e12943e8873b0c222c9a06ac1df049e0cfc3648867101e192c195883919d208e2021c04307c2001a021c007008605140268043005e035408d833509d2001c0b887f500661f3c3e98ef10e621b5c2f184f907fa072c093841d108228ba08dc0070086051408d804c81130044044411b808605c401787f514a5035602186c9005e051400380ad18d20c7a056c7f502e22512026c6bb063d) (ReplayFast.packedGroup 6 0xd5c00b41b781d20654277809b199602ec0da4199a48608d20cac22924861c241a1840701d203e40ae89ff016a027406a935305ea062c82f859a83031e0c0b7c33f04aa49420b1c6c50d8602aa09cc0f5013603ba00bc13f05e2096c00b8f8080530cec09c85110d8a00a20aac1b720ae0f641e78ec08273144460340c38186450208ac0c90e16318a014c13f0bd600a2087c51106ba374c0b140eb82ce062c0df40d581ea05c408d40d183c202f60b8804a814302841c282530491028e19b815503f1028605e823f0142028c9828256817b0e1412a8114814302f41c0838506fa090c002810f029e062c0f585e3014244bc11c82f50be6038428081bb1c9d02860a7824302ee00140878331031605c406a809901e20bd40a687430e821da43bd80a0817b053c09c80d104aa090c11f8005021e062c19880bd02e2035404c80f126a207da05ec23d0272034412a823f029e090c002810f03160e041c2837d01d608e470d935301c2153404e820f03ee02f43b240eb847e053c002810f0316451407580e10a0206ec94a4139870a193c08ac027048503fe0788ee504c103ae63f80d481cf05d49a140cb82ea2822045c4f510923cc2043c9f70b2e3bca031c19d013228fa024c0631a7208440ca85ef046d00ae67483851a51007e0ba83410a061c2479385f7003e0abc833802a803f0d0428187091e4e0e0407686e10d12178c70d82ed02e20be4016801f023603ac0ab80f7029e03bc09090e7013a216a015c2f9005a0e041b983410a061c2479385e31c361b1c0b88143065a096400f811b01d6055c07b814f01de04840a0835d0d8a0274198914a803f0d042818f270bee386c2f186e100561b1c0b881430cca0be409c835f02ea012400f800b24621f2c8d982af059a05bc0cb846308b6114416393031cba03fc00340498d8e050c0eb81cb032a090c052814106ba062c19881dd0d8a07d48a3876504b23bbc1968cbb0116003a00fc175005605c4035801f009208fc2ee810e809335846a380bf0081007e0ba8e1b02e201ec133801f0b8a071405f81e0803f007c002812300560d0428184b90f9609940438383004e3c9c37085f7030201240a7823f021e039c0704087803e0014015902f04ce0d0428184b90f9609940b88419019609ac1bc8709252e091c1908fbf0332021c08d815701720452065c027005e032c02f826b829e08fc7da810e84cb140c1a08385004e00bc3708e1b09ae048c25c807b055e015c231845b07d902c6002850302e202c40d082f504ca007c3e5826704d600ac048818b04de02fc051827900be3ed413dc385004d09e61c18381219e009a137cdd707023752135c02f11860e141c185910145099603581a105ea140c132802f070a0e0c6b94267803e40aa132c1a1005602440c5871a817302e40c8c511015102e6074825b020a0d541788f850e9a1e0415d81a50e961de422e801d00660be403581a7257e03b4018819106c2017c344802701720e140b380a901921ff4965803084c3096c078921882cb06fc07cc00501d1011e2bc857f0ced00a619d885708f2320c40880291dde03e40b1804702c905f605f835922de48947e34007800e05f2128c007099906f600381bc8497001c5ff4249800e0b12013c007004d09160038f2a8487001c4c2423f800e2ce211ec007150508e60038bb0846f001c4db4235800e3172118c007187108a60038a4c844f001c61b421d800e240a108c0071355083e0038b8e8417001c5e04209800e2fda103c00717e5080e0038c088403001c60541ff800e30320f9c00716d107c60038c4683df001c62441e9800e2ab20f1c007151d07860038ac283af001c4aa41d3800e2d020e7c0071795072e003898e837f001c5ef41af800e2f820d0c00717c5065600389768327001c5a7417f800e2dd20b5c00714e905a60038b5e82cf001c5b94157800e2bba0a7c00715cd04860038adc8237001c5314115800e2bea089c007164504460038a36821b001c50d40fd800e250207bc007164903d600389e681df001c58640eb800e2592074c0071371038e00389ba81c3001c5ce40d5800e2832068c007175903260038c56818f001c56240b1800e2b1a056c007187502ae0038c608153001c62f40a5800e26f2051c007176502460038b76811b001c6104089800e307a040c007172d01f60038b5880f30cdc369404d8c0e33a4026407589de026c41740738aea40d2025c0071495010e0df814f26c60242020c00702ad00ce0038b208063001c5d7402f800e1c4c0134025800e1f1a002c0070009008612589c4803b1a2c003c025005e00cc003807324da01e2008caa10041001e00880310a120104021801d000e46045a14007803a010400380430022425c5a2401d808200740034043808200c428480070d9e004400e80c912e101060188509000e13a43678011008600bc0198525127a01d403e8073196614b406389cf0fa6285c0a28731010100c60038011008600cc4cb8a2317d2425c5a4801d80fa129406a40078022010c0178525011a13ac0258509000e26540189181168e01f400e8cb3018e02245494007809614240468011014a001c8c08b44800f0d0c0258509011a13ac0088043005e149403e824f000e028c30a84a500823c2c2958caf011e0f1a052c0111325012e008804a811b00440218a1e8103)) (q (ReplayFast.packedGroup 6 0xfa08ac3d7007d04361e7803e81ff0f2c01f40f387b200fa031c19d00c5033617b80cc8093178c02440738cb201ca06dc03722b60c7a062cd491a8607046a2406d80da00fa031c06316cd029e2d785a3019d010e02183f7007d013638482a48023052c026801102ed01360a581770c1a09540a2801702a100460088039009a0d7c032833301e2089c277809b10f21d0439d8137020641ac05d882e809b095419f8065066603c40a5813f05da029c93780a9044e00c438486c506b6026c43c82350e7a005c9238eeb006e09cc28687830dde088c984403980d600ca008c14504aa0cfc1af806501e200140a581df01b6070c03e8011009a2a8410a8039065a0624035825925ce13c4089404d83be181c02680c5053500e60ef833f0b662a8410a81592552495401c80f30202353a008c60d0021001e01f806d000a052c07880790e8205dc39d807d027a005c0034021804226d2075c0eb006503f610182f1037d01c6038803e81c70fd40aa803e819f0fc414a803e8113061485e4087a4aa4a12041c08b204a021c7ad403f8112038c0418c2701fe308c4d3803f1852022407e8b5b02e62a940e68b9921ce1ed43a580cf182d03f64d380990106309c19d84f101fe308c01f8c290112145407e8c1702e62a940a9873d1dde473c87380bb23b62e6207ec089022a101c07f8c23011207ac0418c2709e21c344d3803f185245bc3da873d17323bbc1b082530c7a473c33a8673017615d40bd861e8107020c517803f185202244d38173154a13dc07f8c230e2e2d6c70d8c170e1a3de439e8eef239e439c95980bb17322fd4129863d01f903fe4d3808901fe309c3858175145e045c6398b5b066e0264086873d1dde04a2086c14d01e20432094c08901fe309c385811702e62a9401f8c2919860ff427b86c7239e07ec05d8c19090633245834117811205d4517803f1852269c07f8c2702e62a942888c170cfe2e640068b5b066e121c0358b0681ff022407f811582e62a9207fc03f1852269c04492cb173203fc11780e281ff02244d38b5b212e038a01fc08902e6020c51780890e0e00fa041c175011100fe01f8c17154a02244d3809b0106309c77687430e62103407f410d8f862f2201fc08909ea2a941fe88451efa1c1c1b2808302ea0c3c35086230b4a269c6138a2f173213c41ac80bf02fa04345ad8bc9067e04543a5874f0e661dc464c822d011e076c1bd841b0d62178c01f8b06822b02fc1ac914d02be0c7c0828f8717e90436671873d1dde1df43908bf51f0e30648a680ff9e5e2e6207ec2470cea06cc44385ce81c705d451740d9836641ec0cb40cf8e66183431d8c98819b098c1af8128817b0e0c0b6405b867a016a055c17f045208c4089818b019d01a6084820280cb00140df405f80ce01a40b4402580be032403287050e12031c0558201004a06bc41180fc80cb017c06480650402031c65480e3019200940d7825b02e208a419980f1027e02ac0b18357017a08e4066830d1dc605341a8808f013208c4371817e819b032401281af01c602f411c80a103d902f6055835702c60bc412d817104520ccc07880c9017a05fc12a833f019a076c06c814d0e7a1df40c180fd802e07ba06cc17f011e026c10c824504610336199825b02c602ac1ab80bd02fe04fc18681c71dc606240a68351011e4a4c11840bd827e02640ee8dee80cb03249ab80c92486019205cc16b02e227fa057c1e302e20432052c069013a05c40f4406580ca017c0684065829605dc10180c901d2386c03281d302d221e439e877d260a005c048818303e501960b283370192386c0a580690686096c6f0405f819202bc11a935700be029470d80e9248613ec8ad85e300ca0824107820b0326439c0ee809d066221b2032c511020a3e143a68781006200cc03281be80bf4d5c17c805e814b05740bb930503fe029400280b9034102be0648709046902361aa81410f06076c3f140278706009a040cc651a022b2203ec1bf05ea00ca03ac1e305ea046a034c0690422027c07e4069813a0264088406383d6018c057405196c60b4c620401782e203a407c801700a2332c08b80bb017a161c222833b00d206f40e7806d00e901a667187430e620224036822701360362028c0bd088a089c074801706c6059410182f100a203c423c90f10a86178c0648165002e11141018ce304b60bc419a8db301e24a040c4873d027e1b0c9828069207200c40b3816f21d501a6046807d06ae0602028c09b19c61d0c398806d01b2472c0bc4017802e1114113401781d2005c013805100ce02f403481151ef21d0c39287af09de17bc3fd823b081d01a6028816680cf026c7ae405182ca019c05d80e902ba0144068406781d2005c0138165010207ac05e887901361d0439d877b06c60e141c1906b0206080c078833308e20bc407f81d1026e15c4036806b00ce01a40c687550f3a0ec404483b71ced02060b2801701d2332c05d808100a208a2040c0e9004e332c0668383070a0dfc08b934b06d2020435786b70bfe065483982e0832b0c841348215043200e42ad4081822e4d2c28e82e7192e3f9200bc165032a06640db8235080e03a405a83330f521d0c398873d09de026c09f8efb0dee06d405d80170e12020442892791b6219748ad40818102023403e820703ba072200bc33304a640e4645808d040e) (q (ReplayFast.packedGroup 6 0x94c4b081dd0bc6067a005c01b01d21454386825504a60164336807b00ce46e48d781730702018c64b805b0f56453c2c0800b0b59019e02c801b01d21c34336807b0a2a0954129834302e6018c1c08c970f561f0c9a940639f96033c0048f6080b7325c1e1812d0f55016600d80e90cba34e44e1801b135e016412a801b12f5016632e8255003603a40ba80b50be602dc6e0404182e603a200dc06700b6006c05d80630082001c27a870d04aa094c28a900d0c420e041f2805880cf016c033801b017e02ec02080070e1a386c129930500ea01dc576405b80ce006c05f80630082386c12a82530122016c0aa93050e7a118457640918a2a001a03bc163063d016e1c0807b003602ec0318041000e0954129805987fa016479f805d13ee1984048401b800e21ac00d40599e7e1974798401b8082386c18f8067000e05cc0838f8b0e9e1cc402d811f0702006c04780e701ae373409a806d0962374200dc041000e1c340b980671c360c7c083805b023e0e047c5874b0e66330c6e7806300360104003817309ea1c3470d825504a6002c04591591e72199c8a7831300b21eac04c405b8082386c18f80671f161d3c398874b0e66041c031801b04aa094c1af805b0702025c03b8dcf064608cc1704097811e27dc06b80cd00d6026203bc05b0082386c18f80671f161d2c399810700c6006c003817309ea1c3412a8381198614cc6e7807701163ce466c865d0cce0c4c02c85b1048201b404c8c810a960e5202dc0411c360c7c0338f8b0e961ccc031801b000e05cc386825504a6006404b837d07021f7c8178c8d013a016c661409d89be47bc0d680c3186a026403580c480b70104003838100c6006c27a8e1b04aa017420d8f290cce11642ef805b0133278456b909b15e5025e00c89f70c8902467808d5e80cf024405d8066812719748e6821a8123001c0ba801b0082001c0b984f50e1a386c12a8253260a40341fe838100ba0244073808b1e721974333831300b2090452e8c970f5502461fe805d0a2a3cfc048865d0cc229647988ded0bbd02461fe805d0a2a3cfc311865d0cc23cc46f685df14b629a44e48a6b06b644e202ecd3b20960f9c794401b870209c4020800702e613d4386825300ce039c005801b02ea14548068f311e72040432e824100ba468c22b827d0b61019e0338041000e13d4386825502ea0562033c86b000d018e0ba800784aa001c1a0806504e2010428081bb009b03ac722400780ca019c03180f504aa048404c8065009a001c27880a103ba028c2f181270081019e033806504aa062c0b3406780ca09c40208255186a3912031c0f101e9013612a80411c3605fc08980a100d601340b885010682031c05f80f9037606bc17a818b0662018c047815b070209bc07d87cb1ac5018e06b9257249901361148099014d010612a8063008202d4033809101420e141c080f9012e024c07c807d0099025e032806709da025c07a812101e207742f980a2812f019417a8dba8127044c0d782f501550246386825500c601040338079816a370a03bc253262501d625783b720a501060ba80f900fa05d407c825502e201d4020825300c602841c2838100f202449189313260a34fc035812102ae03dc0ee833121ce034c03b874b022609dc13a850322b6178c3ee4091817e0d640a080f91b4632543fc81231b923524092806b02be04840ab82b90e9501e60508255013a024203ac255029605c40ba80a1070203e403a8079012304840359305012214443ae407982ea028412a814b02e203e41c08075017e018c129809d00f23f440cd909321b2002c69e8da1025e368a03cc063013a05d40508255029605c407c838100ea02fc129807d1bae48c46d440758172029406a807500d64cbc6d481231ac5018e03c806300f209540b480ef043a07740359305015a1b141ad80c102e207a40a080bf21ce03e43a5874f039e1d9c99f87310ec61dc417a818b066207d412e825f01ae06ac0ec81d51f8e159404b809303520542060c16900be0444053c3370ed6019203cc2530142032c129829104a60284386817314fe01e439e8eef03f60dec5cd407984aa094c59a8099014201e464c8ba080c705d4386930504aa05cc1be838100c6029c51f406382e605d498282550182018c58a8b67156a01ac19b80bf01ae20bc39684b50eb503061c0837d02e605d43868255014f030427b8d39201a17dc333800309ee1b1c05a85150f860c4c3168457226e01ec03680a71336033c6af84490846277453080bf1a7903060ba825502e60df41c08377023a27444ff89e5147a02fc873833900d61d3c398877101ae04c418e80c0823b04745b28ab31626026405f933121cd04760a9811d01322d8a08ec4f106b61b1464c873d0e863bbc3b490e714c229c408e924d04b206240c58a8b26760a7a0b2c70d062501e670d82530e1a05947bc80790f8646ea0b2ce1b04aa094c59a887926ae2cca0b1c1fb0e961ccc0ba825504a61c340aa806b02c6094c0ba8a1082c707ec59d874f0e621d2c3998099213645bc7bc80d709ca2e8405d815986263d6c32e808282ab2bac4ef909b15a9039e12a825301cd054e19d833913fd05463138544822f313408b8b18828b04f44df413f987a2ed46328ac9149e1ed463141298252299a09ec11712d104a608b8ac8807f0f5401f41178b6e) (ReplayFast.packedGroup 6 0xe041bb800b00b2018408f826904d9002e00c8021006a01ec023838100ea002c0088023025601a46ca40599ab238c408a8e2a808f00d403d80671ae9008601a80090022005400c807b005e00842ba80590ba2002c03d8749103e41640098817135e018c4b44021806a01ec8578019002a016200dc9450042270a00cc015006a006403682248033008c00d801108ae000c18f803500f6019403780470ba23fac005859d0ce633a46ae801900e24112023c4570022000c18f802300ca01bc01a807b1ab2006463c8065003600d403d8047028a367a023c00b0cee011c038cc7100fd01be083895880cb00d40324069822e041c094406780da0196038896880bf3b2c6cc810d1d89011e02383ac800b170c002400d801a001202ec30f0009016e120800480a73bcc002404f90ea0012025c37b0009012618980048083211400240038006001201dccc3000900e669c8004806f3f8c002403589620012019c4af000900c628a8004805f13cc002402d8a2e0012015c70d000900963838004804705cc002401f8a7a001200ec4f50009006e2998004802f0edc1f640158a760012008c4ab0009003e1f78004801305d4002c00501d1001e40f8009208900160028007002a05740088171001e012c27881bf02ce00cc3c88202802b05dc002800701d60014003801a801f008c327802505520044015801502ed001e0119305006602a40118007002205dc027803103c21444099400780464c140028017037e00b40f080230c9e00940028017037e05dc855820304b61a8400e800f066a007c07e8105000e1cdc09b813b01da128427e8647087a11a42338fd32239001e08286c30046001c110803106c20232016c20303c2064422e401d800a03f4238824b023e007435e828e802f008c327802502e201940258ce30152080c39e877d0306005c0f8402b8056031a011c0050046019c124802d006e016c1c18177002203f470181b100d23862015c0110401008e011802a805b01740ae8177004700b41018105000a03f412483830046007c0b891ea805b00b400a82490e1e0e0c00f80850c4600bc01880bf006a12240d2822b0ee61c9c06e403586b202fc0818442805f00542138248805b005418f8107000a05c403e802d19ba014c0fe402d800a01f412483830046007c6b9402382ea016a00fc1750071006e1a08e4509fa06ea00ac143009244bc017817500b60d0428186e10afa1b1c367805f06be0e1c1248005003e01bc19085f7002a006c08c91490291006e00a801b005e05d4002804904920d04367805f225e016c1af8387003e050c28186e10afa1b1c03781e5064201f470d85f70bc605c40a58185011218b404780b3028e036435b803b00da0bac10b8103094204ec0878739015e05ac08d87670045006e024817504921b3c02f802d008100560178175000a012412483410d9e017c02d835f070e007c00a8143068244bc28186e10afa1b1c367805f06be0e1c124806f03ca0c842fb8e1b02e21a44044862d08ea02cc06c86750032006c1754015802a002401a405f8492193c012402f8092140c0ba802e809b1c2c07c807d0179012638580f900fa0e0c73c870b00b5010605880f68057052c068402981e635d2010c041005226fc074870d00920dec074802b136a1b9c35e802101d21c340848f3b1c710126074870d01d2267c085804c808300a44df804112b20d74074870d0016198c4d784ef13263a840264029935e13bc19d85eb0052114c074817312b100ae0b98950805326bc19d90b910223bac32786e70c461894014805f005626d401086bd19e201244c092cf12a100ae0148625135e0cec85c88191dc617ac277814b01d205cc23c8c8326822534076808f067e16cc0ef824f06c23e040158213129e3af4146820480bf00a431289af067642e440c8ee30bd603a40b9894d029611e49a080f102c100a64d7835d005101361bd89b4804f0d54642401180224c14074805b02e209241c180e901f201f403380390115004607c80e9002209441a184fb004e44dc026402781d2004412884fb010e005c06d817100960324032833300ce009c10f86390126053439e8eeb01064b1c243806b01ed009e07c80e900220944032808702e2028404a81df004e0242008c171009603a400880f9009a002c0b880e91fa2436461a805f00ce3692043c0f9010e44fc026408781f205c402580e900fa019c00882490532024c04b82ab010e063a04bc20d0555024e0b880e900ce03e403e813900d6009c02d808a812303a4033814f00d60bd4045cdf31ae5020e07092c70159012602485491da1019e033804a80b3016475d40779f0e303a03ace991afe0454751403f9d963aec01f8d9880cf03c4032405d802e078202dc00b04f501666cc80ff1d89015e02b90008037167c33d8f4914921afa005c01b01d2059400d80e90a2a05d412a8253001601ec1c08059012603a41fe805d0482325c6af896880b313d4333866101164244041400b803603a40ba870d04aa02d4005866700b2016c4d7806380e201ec0318d890812365a031c07100f6350202dc00b0cc2006c074851504a615e41d6800902e63fbc7e5405981d234e405a895f126e258c4b5809f21a9002e12a801b01d205d405a870d0016257c49b8963013e016469c90d512d5016600d896301d205d449b825512be)))) (q (q (ReplayFast.packedGroup 4 0x15243c44021809a003c05b8078802f003c5584011800e28ec6208051188608bc5584007801e002400b86e70022001c0268048800f0134003401d8d42013c0034017938a00c4005800f135e03944e184ed137e17ac0048945004a3dec3118017132601247c087430e4a002c4df813d0ca5005e0058009128a01744c4800f135e26fc56c897b067e00941b780310016267c02e8989001e26bc4df80e5138617ac0128f7b008216944b481b9034e0bcc00b801d004201cc1c08e6a80430e04734401d801600944df80490279005e018800b00ba26244cf8969034e26fc0128f7b008216940dc800f135e03944e185eb1cc2436c81a8073006e15fc72f813d0066005a006c0050019006e035801a802b01343e1400b80560124003c07b0016017c01f80071d963b3c0798d98800f012c01d8006801f003c00a8fef073e00a41c2800b001e005416580211d0d0056007801d1e72015c0168029002a010a016d05b001e00a42d082dc801f016c007905b20c200b2007c029002a014c845805b0052038c32f85790b3a003c2e6402d80a6007479c9087019d00a6005803a803f00bc012802d0016007a010c0291d09006e04d92b706a100662018c3c8023006c4e24001867e093c0ef821300020d847838044801700d4008807b0032008c01080cf008e) (ReplayFast.packedGroup 3 0x1c01c85e3001a005c00f801b15d1007e07880151711005e3e480068023001c4eb8ad1156244045434001800e00044eb8acf21e2005a000c007004200a4007800121e2007c621801100274b2c5cf40018062001c51d800114aa01740128f7b00aa2842000c007001628ec9658a1106c2077c12787fd248a33a440891e9143e01141a38001030e004c3f98e5923e100a6529800f1882001c04d802918ce01740128365177202fc01e4029800e026c965862b177202ec1b081df049e3dfc92286230e5a1cf43ab80df024a0d42010c007004200ac007805121e22df42f780288057294c4ff85ed001e00a600580b7016a)) (q (ReplayFast.packedGroup 2 0x1cf464881e71fce3bbc775824d03f602040d1801d18990046003800b0002319461e8ac90012293c631813f0a8608bc5bc4005800e002c072802500ba318c5da8eed017e0d6439e8eef1976009c03b831e8003002400380210002039401c8005001a178c0088013002e29549658a108027001c0098c42802f) (q (ReplayFast.packedGroup 1 0x31940088003176a439c3a5873310f200545f24003800e002c0008009149e2b2461e80050022000c01c857d06860134632809b06c2003400c80b50c36) (ReplayFast.packedGroup 0 0x23001e001c0058001187a2b240048a4f000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31723 : (runProg 6 (evenMask 217) (s31723,get4 s31723 0) p31723).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 27] [60] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h40 h60 h64 h72 h76 h80 h84 h96 h103 h104 h106 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s31723 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3843,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1125,Z5100,Z1125,Z1125⟩,⟨(R u109 Z1906 109),Z5694,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2770,(R Z7215 u24 24),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z221 65),Z4220,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1328,Z5229,Z1328,Z1328⟩,⟨Z2215,Z6008,Z2215,Z2215⟩,⟨(R u113 Z2933 113),(R Z7641 u24 24),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z506 u76 76),Z4599,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1472 29),(R Z5362 u84 84),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2364 109),Z6510,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3292⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4814 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u96 (R u80 Z1649 80) 96),Z5508,(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,⟨(R u113 Z2555 113),Z6832,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3882,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1160,Z5125,Z1160,Z1160⟩,⟨(R u103 Z2015 103),Z5782,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2786,(R (R Z7342 u24 24) u64 64),Z2786,Z2786⟩⟩,⟨⟨Z281,(R Z4274 u84 84),Z281,Z281⟩,⟨Z1356,Z5271,Z1356,Z1356⟩,⟨Z2242,Z6192,Z2242,Z2242⟩,⟨Z2999,(R (R Z7705 u40 40) u104 104),Z2999,Z2999⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4700 u60 60) u124 124),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1493 93),(R (R (R Z5409 u60 60) u84 84) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6612 u40 40) u104 104),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3331⟩,⟨⟨(R Z933 u84 84),(R Z4847 u72 72),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u106 Z1752 106),Z5557,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2604 113),Z6884,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4035 u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1194,Z5178,Z1194,Z1194⟩,⟨(R u109 (R u106 Z2116 106) 109),(R (R Z5814 u60 60) u124 124),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2828,(R Z7500 u64 64),Z2828,Z2828⟩⟩,⟨⟨Z321,(R (R Z4360 u60 60) u124 124),Z321,Z321⟩,⟨Z1384,Z5303,Z1384,Z1384⟩,⟨(R u45 Z2305 45),Z6378,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z3050 u124 124),(R (R Z7770 u40 40) u104 104),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4763 u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u96 (R u93 Z1529 93) 96),Z5438,(R u96 (R u93 Z1529 93) 96),(R u96 (R u93 Z1529 93) 96)⟩,⟨(R u49 Z2492 49),(R (R Z6723 u40 40) u104 104),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3454⟩,⟨⟨Z991,(R Z4899 u72 72),Z991,Z991⟩,⟨(R u103 Z1810 103),Z5593,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R Z2653 u60 60),(R (R Z7011 u40 40) u104 104),(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4167,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1278,(R Z5199 u84 84),Z1278,Z1278⟩,⟨(R u106 Z2181 106),Z5868,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z2873,(R Z7573 u24 24),Z2873,Z2873⟩⟩,⟨⟨(R u1 Z408 1),Z4477,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1407,(R Z5325 u84 84),Z1407,Z1407⟩,⟨(R u109 Z2326 109),(R Z6451 u24 24),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3207⟩,⟨⟨(R Z746 u16 16),(R (R Z4785 u72 72) u84 84),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u96 (R u93 Z1581 93) 96),Z5477,(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R u113 Z2521 113),(R Z6794 u24 24),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3506⟩,⟨⟨(R u93 Z1076 93),(R Z5075 u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1848,Z5645,Z1848,Z1848⟩,⟨Z2731,(R (R (R Z7110 u24 24) u40 40) u104 104),Z2731,Z2731⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1133,Z5106,Z1133,Z1133⟩,⟨Z1943,(R (R Z5699 u60 60) u124 124),Z1943,Z1943⟩,⟨Z2774,(R (R Z7240 u40 40) u104 104),Z2774,Z2774⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4243 u60 60) u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1337,Z5233,Z1337,Z1337⟩,⟨Z2223,(R Z6028 u64 64),Z2223,Z2223⟩,⟨Z2946,(R (R (R Z7662 u24 24) u40 40) u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u12 Z522 12),Z4605,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1476 29),(R Z5380 u84 84),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2385 45),(R Z6532 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R u96 Z3305 96)⟩,⟨⟨Z883,(R (R (R Z4823 u60 60) u72 72) u124 124),Z883,Z883⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5518 u60 60) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2574,(R (R Z6840 u40 40) u104 104),Z2574,Z2574⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3979 u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1170 u24 24),(R (R Z5135 u60 60) u124 124),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u103 Z2022 103),(R (R Z5787 u60 60) u124 124),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2805,(R Z7352 u64 64),Z2805,Z2805⟩⟩,⟨⟨Z291,(R Z4280 u84 84),Z291,Z291⟩,⟨Z1360,Z5276,Z1360,Z1360⟩,⟨(R u12 Z2260 12),Z6238,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R Z3023 u60 60),(R Z7722 u64 64),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u12 Z569 12),Z4720,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1497 93),(R Z5413 u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2457 u16 16) u40 40),(R (R (R Z6626 u40 40) u64 64) u104 104),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z3341⟩,⟨⟨Z942,(R Z4867 u72 72),Z942,Z942⟩,⟨(R u106 Z1756 106),Z5575,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2614 113),Z6948,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4043 u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1198,Z5183,Z1198,Z1198⟩,⟨(R u106 Z2165 106),Z5855,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u103 Z2832 103),(R Z7506 u24 24),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u103 Z342 103),Z4399,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1390,(R (R Z5307 u60 60) u124 124),Z1390,Z1390⟩,⟨(R u109 Z2314 109),(R Z6401 u24 24),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7797 u40 40) u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4767 u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1533 93),Z5442,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2507 113),Z6737,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3460⟩,⟨⟨Z998,(R Z5057 u84 84),Z998,Z998⟩,⟨Z1821,(R (R Z5614 u60 60) u124 124),Z1821,Z1821⟩,⟨(R Z2675 u124 124),Z7042,(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3741⟩⟩,⟨⟨⟨(R u12 Z152 12),(R (R Z4179 u60 60) u124 124),(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R u93 Z1292 93),(R Z5206 u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u106 Z2185 106),Z5962,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z2881,Z7582,Z2881,Z2881⟩⟩,⟨⟨(R u65 Z446 65),Z4511,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1411,(R (R (R Z5337 u60 60) u84 84) u124 124),Z1411,Z1411⟩,⟨(R u45 Z2332 45),(R (R (R Z6462 u24 24) u40 40) u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u80 Z757 80),(R (R (R (R Z4796 u60 60) u72 72) u84 84) u124 124),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1591 93),Z5494,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2525 49),(R Z6806 u24 24),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3531⟩,⟨⟨Z1091,(R Z5084 u84 84),Z1091,Z1091⟩,⟨Z1860,Z5649,Z1860,Z1860⟩,⟨Z2743,(R (R Z7117 u24 24) u64 64),Z2743,Z2743⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3873,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1140,(R (R Z5112 u60 60) u124 124),Z1140,Z1140⟩,⟨Z1956,Z5703,Z1956,Z1956⟩,⟨Z2778,(R Z7289 u64 64),Z2778,Z2778⟩⟩,⟨⟨Z249,Z4251,Z249,Z249⟩,⟨Z1347,(R (R Z5244 u60 60) u124 124),Z1347,Z1347⟩,⟨Z2234,(R Z6098 u64 64),Z2234,Z2234⟩,⟨(R u106 Z2978 106),(R (R Z7672 u24 24) u64 64),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z554,Z4616,Z554,Z554⟩,⟨(R u93 Z1485 93),(R (R (R Z5387 u60 60) u84 84) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2398 45),Z6554,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3317⟩,⟨⟨Z908,(R Z4834 u72 72),Z908,Z908⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5528,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2578 49),Z6849,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3996 u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1178,Z5155,Z1178,Z1178⟩,⟨(R (R u103 Z2026 103) u104 104),Z5805,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2817,(R (R Z7371 u40 40) u104 104),Z2817,Z2817⟩⟩,⟨⟨(R Z295 u72 72),(R Z4306 u84 84),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1370,(R (R Z5282 u60 60) u124 124),Z1370,Z1370⟩,⟨(R u106 Z2279 106),(R (R Z6264 u40 40) u104 104),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3042,Z7734,Z3042,Z3042⟩⟩,⟨⟨(R u12 Z580 12),(R (R Z4728 u60 60) u124 124),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1505 29),(R Z5417 u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),Z6648,(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,Z3395⟩,⟨⟨Z979,(R Z4874 u72 72),Z979,Z979⟩,⟨(R Z1787 u39 39),Z5579,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2626,(R (R (R Z6974 u24 24) u40 40) u104 104),Z2626,Z2626⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4123,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1231,Z5188,Z1231,Z1231⟩,⟨(R u106 Z2172 106),Z5859,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z2841,(R (R (R Z7545 u40 40) u64 64) u104 104),Z2841,Z2841⟩⟩,⟨⟨(R u103 Z346 103),Z4415,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1395,(R (R Z5311 u60 60) u124 124),Z1395,Z1395⟩,⟨(R u109 Z2318 109),Z6408,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3179 u64 64),(R (R Z7810 u40 40) u104 104),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4772 u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1553,(R (R Z5451 u60 60) u124 124),Z1553,Z1553⟩,⟨(R u113 Z2511 113),(R (R Z6756 u40 40) u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3465⟩,⟨⟨Z1005,Z5064,Z1005,Z1005⟩,⟨Z1828,Z5623,Z1828,Z1828⟩,⟨(R (R Z2679 u84 84) u124 124),Z7061,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩,Z3760⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4190 u84 84),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1307,Z5213,Z1307,Z1307⟩,⟨Z2189,(R Z5984 u24 24),Z2189,Z2189⟩,⟨(R Z2889 u104 104),(R (R (R Z7611 u40 40) u64 64) u104 104),(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨(R u12 Z471 12),Z4568,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u12 Z1416 12),(R (R (R Z5349 u60 60) u84 84) u124 124),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2339 45),(R Z6470 u24 24),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3237⟩,⟨⟨(R u96 (R u80 Z806 80) 96),(R Z4800 u72 72),(R u96 (R u80 Z806 80) 96),(R u96 (R u80 Z806 80) 96)⟩,⟨(R u93 Z1595 93),Z5499,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2531 49),(R Z6817 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3540⟩,⟨⟨Z1114,Z5088,Z1114,Z1114⟩,⟨(R Z1867 u104 104),Z5666,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2752,(R Z7127 u64 64),Z2752,Z2752⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3878,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1145,Z5118,Z1145,Z1145⟩,⟨(R Z1972 u104 104),(R (R Z5776 u60 60) u124 124),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2782,(R Z7332 u24 24),Z2782,Z2782⟩⟩,⟨⟨Z261,(R Z4256 u84 84),Z261,Z261⟩,⟨Z1352,Z5252,Z1352,Z1352⟩,⟨Z2238,Z6178,Z2238,Z2238⟩,⟨Z2990,(R (R Z7689 u40 40) u104 104),Z2990,Z2990⟩⟩,⟨⟨Z558,Z4688,Z558,Z558⟩,⟨(R u93 Z1489 93),(R (R (R Z5405 u60 60) u84 84) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6602 u40 40) u104 104),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3325⟩,⟨⟨Z929,(R Z4840 u72 72),Z929,Z929⟩,⟨(R Z1734 u42 42),(R (R Z5548 u60 60) u124 124),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2590 49),(R (R (R Z6862 u40 40) u64 64) u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4016 u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1186,Z5161,Z1186,Z1186⟩,⟨(R u45 Z2095 45),Z5809,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u103 Z2821 103),(R Z7397 u64 64),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R Z299 u72 72),Z4336,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1380,Z5299,Z1380,Z1380⟩,⟨(R u45 Z2300 45),(R Z6356 u24 24),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3046 u124 124),(R (R Z7743 u40 40) u104 104),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4753 u72 72),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u29 Z1509 29),Z5426,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u80 Z2477 80),Z6690,(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3433⟩,⟨⟨(R Z984 u84 84),(R (R (R Z4895 u60 60) u72 72) u124 124),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u103 Z1797 103),(R (R Z5584 u60 60) u124 124),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R Z2649 u60 60),(R (R Z6981 u24 24) u64 64),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4135,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1254,(R Z5193 u84 84),Z1254,Z1254⟩,⟨(R u106 Z2177 106),Z5864,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2867,(R Z7568 u24 24),Z2867,Z2867⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z4452,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1402,(R Z5317 u84 84),Z1402,Z1402⟩,⟨(R u109 Z2322 109),Z6434,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3183,(R Z7851 u64 64),Z3183,Z3183⟩⟩,⟨⟨(R u80 Z710 80),(R (R (R Z4781 u60 60) u72 72) u124 124),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u29 Z1567 29),Z5468,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2515 113),(R (R Z6771 u40 40) u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3496⟩,⟨⟨(R Z1015 u24 24),Z5071,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1838,Z5641,Z1838,Z1838⟩,⟨(R u113 Z2713 113),Z7089,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3764⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4200,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1321,(R (R Z5219 u60 60) u124 124),Z1321,Z1321⟩,⟨Z2209,(R (R Z5998 u40 40) u104 104),Z2209,Z2209⟩,⟨(R u49 Z2895 49),(R (R (R Z7635 u24 24) u40 40) u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z502,Z4583,Z502,Z502⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R Z5357 u84 84),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R (R Z6492 u24 24) u64 64),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,Z3259⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4809 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 (R u80 Z1642 80) 96),(R (R Z5503 u60 60) u124 124),(R u96 (R u80 Z1642 80) 96),(R u96 (R u80 Z1642 80) 96)⟩,⟨(R u113 Z2551 113),(R Z6823 u24 24),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3564⟩,⟨⟨(R Z1119 u24 24),Z5093,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1871,Z5676,Z1871,Z1871⟩,⟨Z2763,(R Z7162 u64 64),Z2763,Z2763⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3847,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1127,Z5101,Z1127,Z1127⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5695 u60 60) u124 124),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2771,(R Z7227 u24 24),Z2771,Z2771⟩⟩,⟨⟨(R u65 Z226 65),Z4231,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1329,Z5230,Z1329,Z1329⟩,⟨Z2217,Z6018,Z2217,Z2217⟩,⟨(R u113 Z2934 113),(R (R Z7642 u24 24) u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z512,Z4601,Z512,Z512⟩,⟨(R u29 Z1473 29),(R Z5373 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2365 109),Z6518,(R u109 Z2365 109),(R u109 Z2365 109)⟩,(R u96 Z3294 96)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4820 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u96 (R u80 Z1651 80) 96),Z5512,(R u96 (R u80 Z1651 80) 96),(R u96 (R u80 Z1651 80) 96)⟩,⟨(R u113 Z2556 113),Z6833,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3883,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1164,Z5126,Z1164,Z1164⟩,⟨(R u103 Z2016 103),(R (R Z5783 u60 60) u124 124),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2787,Z7343,Z2787,Z2787⟩⟩,⟨⟨Z282,(R Z4276 u84 84),Z282,Z282⟩,⟨Z1357,Z5273,Z1357,Z1357⟩,⟨Z2247,(R (R Z6204 u40 40) u104 104),Z2247,Z2247⟩,⟨Z3011,(R (R Z7706 u40 40) u104 104),Z3011,Z3011⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4711 u60 60) u124 124),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1494 93),(R Z5410 u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2424 109),(R (R Z6616 u40 40) u104 104),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3333⟩,⟨⟨Z934,(R Z4848 u72 72),Z934,Z934⟩,⟨(R u106 Z1753 106),Z5558,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2605 113),Z6890,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3653⟩⟩,⟨⟨⟨Z87,(R Z4036 u72 72),Z87,Z87⟩,⟨Z1195,Z5179,Z1195,Z1195⟩,⟨(R u109 Z2121 109),(R (R Z5815 u60 60) u124 124),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u103 Z2829 103),(R Z7501 u24 24),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z323 u39 39),Z4364,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1385,(R (R Z5304 u60 60) u124 124),Z1385,Z1385⟩,⟨(R u45 Z2306 45),Z6386,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7771 u40 40) u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4764 u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u96 (R u93 Z1530 93) 96),Z5439,(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨(R u49 Z2496 49),Z6734,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3455⟩,⟨⟨Z992,(R (R (R Z4901 u60 60) u72 72) u124 124),Z992,Z992⟩,⟨Z1815,(R (R Z5595 u60 60) u124 124),Z1815,Z1815⟩,⟨(R Z2654 u60 60),(R (R (R Z7015 u40 40) u64 64) u104 104),(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4170,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1281 93),(R Z5203 u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u106 Z2182 106),(R (R Z5869 u60 60) u124 124),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2875,(R Z7576 u24 24),Z2875,Z2875⟩⟩,⟨⟨(R u1 Z414 1),Z4491,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1408,(R Z5326 u84 84),Z1408,Z1408⟩,⟨(R u109 Z2328 109),(R Z6452 u24 24),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3208⟩,⟨⟨(R Z747 u16 16),(R (R Z4790 u72 72) u84 84),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u96 (R u93 Z1582 93) 96),(R (R Z5478 u60 60) u124 124),(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨Z2522,Z6795,Z2522,Z2522⟩,Z3512⟩,⟨⟨(R u93 Z1077 93),(R Z5078 u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1852,Z5646,Z1852,Z1852⟩,⟨Z2734,(R Z7111 u24 24),Z2734,Z2734⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3861,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1134,Z5109,Z1134,Z1134⟩,⟨(R Z1945 u40 40),Z5700,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2775,(R Z7247 u64 64),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4244 u60 60) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1341,Z5238,Z1341,Z1341⟩,⟨Z2224,(R Z6055 u24 24),Z2224,Z2224⟩,⟨(R (R Z2969 u42 42) u60 60),(R (R (R Z7663 u24 24) u40 40) u104 104),(R (R Z2969 u42 42) u60 60),(R (R Z2969 u42 42) u60 60)⟩⟩,⟨⟨Z531,(R (R Z4611 u60 60) u124 124),Z531,Z531⟩,⟨(R u29 Z1477 29),(R Z5381 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2386 45),(R (R Z6538 u40 40) u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R u96 Z3306 96)⟩,⟨⟨Z894,(R Z4824 u72 72),Z894,Z894⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5523,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2575,Z6841,Z2575,Z2575⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3980 u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1171 u24 24),Z5136,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u103 Z2023 103),Z5802,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R Z2810 u39 39),(R (R Z7354 u40 40) u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z292,(R Z4294 u84 84),Z292,Z292⟩,⟨Z1362,Z5279,Z1362,Z1362⟩,⟨(R u106 Z2269 106),Z6242,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3037,(R Z7726 u64 64),Z3037,Z3037⟩⟩,⟨⟨(R u12 Z573 12),(R (R Z4723 u60 60) u124 124),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1498 93),(R Z5414 u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z6628 u40 40) u64 64) u104 104),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3385⟩,⟨⟨Z943,(R Z4871 u72 72),Z943,Z943⟩,⟨(R u106 Z1758 106),Z5576,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2615 113),(R Z6959 u24 24),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4044 u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1199,(R (R Z5184 u60 60) u124 124),Z1199,Z1199⟩,⟨(R u106 Z2166 106),Z5856,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u103 Z2833 103),(R (R Z7511 u24 24) u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z343,Z4408,Z343,Z343⟩,⟨Z1391,Z5308,Z1391,Z1391⟩,⟨(R u109 Z2315 109),(R Z6402 u24 24),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7802 u40 40) u64 64) u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z671,(R Z4769 u72 72),Z671,Z671⟩,⟨(R u93 Z1534 93),Z5445,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2508 113),Z6742,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3462⟩,⟨⟨Z999,Z5058,Z999,Z999⟩,⟨Z1822,Z5620,Z1822,Z1822⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z7056 u24 24),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,Z3756⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R Z4180 u60 60) u124 124),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u93 Z1293 93),(R Z5207 u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u106 Z2186 106),Z5966,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z2884,Z7583,Z2884,Z2884⟩⟩,⟨⟨Z455,Z4555,Z455,Z455⟩,⟨Z1412,(R Z5338 u84 84),Z1412,Z1412⟩,⟨(R u45 Z2333 45),(R (R (R Z6464 u24 24) u40 40) u104 104),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u80 Z758 80),(R (R Z4797 u72 72) u84 84),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1592 93),(R (R Z5496 u60 60) u124 124),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2527 49),Z6807,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3533⟩,⟨⟨Z1095,(R (R (R Z5085 u60 60) u84 84) u124 124),Z1095,Z1095⟩,⟨Z1864,(R (R Z5650 u60 60) u124 124),Z1864,Z1864⟩,⟨Z2748,Z7122,Z2748,Z2748⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3874,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1142,Z5113,Z1142,Z1142⟩,⟨Z1967,(R (R Z5705 u60 60) u124 124),Z1967,Z1967⟩,⟨Z2779,(R Z7319 u64 64),Z2779,Z2779⟩⟩,⟨⟨Z250,Z4252,Z250,Z250⟩,⟨Z1348,Z5245,Z1348,Z1348⟩,⟨Z2235,(R Z6122 u24 24),Z2235,Z2235⟩,⟨Z2979,(R (R Z7677 u24 24) u64 64),Z2979,Z2979⟩⟩,⟨⟨Z555,Z4619,Z555,Z555⟩,⟨(R u93 Z1486 93),(R Z5388 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2409 109),(R Z6567 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3318⟩,⟨⟨Z926,(R (R (R Z4835 u60 60) u72 72) u124 124),Z926,Z926⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5529 u60 60) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2579 49),(R (R Z6856 u40 40) u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3998 u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1180,Z5156,Z1180,Z1180⟩,⟨(R (R u103 Z2027 103) u104 104),Z5806,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2818,(R (R (R Z7376 u40 40) u64 64) u104 104),Z2818,Z2818⟩⟩,⟨⟨(R Z296 u72 72),(R Z4308 u84 84),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1374,Z5283,Z1374,Z1374⟩,⟨(R (R Z2293 u76 76) u124 124),Z6270,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3043,Z7735,Z3043,Z3043⟩⟩,⟨⟨(R u12 Z581 12),Z4732,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u29 Z1506 29),Z5418,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u80 Z2468 80),(R Z6651 u64 64),(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3397⟩,⟨⟨Z980,(R Z4875 u72 72),Z980,Z980⟩,⟨(R Z1788 u39 39),Z5580,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2628,(R Z6975 u24 24),Z2628,Z2628⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4124,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u96 Z1236 96),(R (R Z5190 u60 60) u124 124),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u106 Z2174 106),(R (R Z5860 u60 60) u124 124),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R (R Z2863 u24 24) u40 40),(R Z7551 u64 64),(R (R Z2863 u24 24) u40 40),(R (R Z2863 u24 24) u40 40)⟩⟩,⟨⟨(R Z347 u72 72),Z4416,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1396,Z5312,Z1396,Z1396⟩,⟨(R u109 Z2319 109),(R (R Z6420 u40 40) u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3180 u64 64),(R (R (R Z7811 u40 40) u64 64) u104 104),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4775 u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1564 29),Z5452,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2512 113),(R Z6763 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3467⟩,⟨⟨Z1009,Z5068,Z1009,Z1009⟩,⟨Z1832,Z5638,Z1832,Z1832⟩,⟨(R (R Z2680 u84 84) u124 124),(R Z7067 u64 64),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩,Z3761⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z4191 u84 84),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1311,Z5216,Z1311,Z1311⟩,⟨Z2197,Z5986,Z2197,Z2197⟩,⟨(R Z2890 u104 104),(R Z7617 u64 64),(R Z2890 u104 104),(R Z2890 u104 104)⟩⟩,⟨⟨Z491,Z4576,Z491,Z491⟩,⟨(R u12 Z1421 12),(R Z5350 u84 84),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R Z6472 u24 24),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,Z3242⟩,⟨⟨(R u96 (R u80 Z813 80) 96),(R Z4801 u72 72),(R u96 (R u80 Z813 80) 96),(R u96 (R u80 Z813 80) 96)⟩,⟨(R u96 (R u80 Z1638 80) 96),(R (R Z5500 u60 60) u124 124),(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨(R u49 Z2532 49),(R Z6818 u24 24),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3542⟩,⟨⟨(R Z1116 u24 24),Z5089,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1868,Z5667,Z1868,Z1868⟩,⟨Z2754,(R (R Z7145 u40 40) u104 104),Z2754,Z2754⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3879,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1146,Z5122,Z1146,Z1146⟩,⟨(R Z1974 u104 104),Z5777,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2783,(R Z7336 u24 24),Z2783,Z2783⟩⟩,⟨⟨Z262,(R Z4258 u84 84),Z262,Z262⟩,⟨Z1353,Z5253,Z1353,Z1353⟩,⟨Z2239,Z6180,Z2239,Z2239⟩,⟨(R u106 Z2991 106),Z7690,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R Z559 u76 76),Z4691,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1490 93),(R Z5406 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2420 109),(R (R Z6604 u40 40) u104 104),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3326⟩,⟨⟨(R Z930 u84 84),(R Z4843 u72 72),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1735,Z5553,Z1735,Z1735⟩,⟨(R u49 Z2591 49),Z6863,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4027 u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1187,(R (R Z5162 u60 60) u124 124),Z1187,Z1187⟩,⟨(R Z2107 u42 42),Z5810,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2822,(R Z7489 u24 24),Z2822,Z2822⟩⟩,⟨⟨Z300,Z4347,Z300,Z300⟩,⟨Z1381,(R (R Z5300 u60 60) u124 124),Z1381,Z1381⟩,⟨(R u45 Z2301 45),Z6358,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3047 u124 124),(R (R (R Z7747 u40 40) u64 64) u104 104),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z4754 u72 72),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u29 Z1510 29),(R (R Z5428 u60 60) u124 124),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u80 Z2480 80),Z6694,(R u80 Z2480 80),(R u80 Z2480 80)⟩,Z3434⟩,⟨⟨(R Z985 u84 84),(R Z4896 u72 72),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u103 Z1798 103),(R (R Z5585 u60 60) u124 124),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R Z2650 u60 60),(R Z6991 u64 64),(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4136,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1255 29),(R Z5194 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u106 Z2178 106),Z5865,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2868,(R (R (R Z7570 u24 24) u40 40) u104 104),Z2868,Z2868⟩⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),(R (R Z4458 u60 60) u124 124),(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z1403,(R Z5318 u84 84),Z1403,Z1403⟩,⟨(R u109 Z2323 109),(R Z6448 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3195⟩,⟨⟨Z722,(R Z4782 u72 72),Z722,Z722⟩,⟨(R u29 Z1568 29),(R (R Z5470 u60 60) u124 124),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2516 113),Z6777,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3498⟩,⟨⟨Z1042,Z5072,Z1042,Z1042⟩,⟨(R Z1840 u40 40),Z5642,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u113 Z2714 113),(R Z7095 u24 24),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3765⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z4203,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1322,Z5220,Z1322,Z1322⟩,⟨Z2210,(R (R Z6000 u40 40) u104 104),Z2210,Z2210⟩,⟨(R u113 Z2921 113),(R Z7636 u24 24),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u106 Z503 106),Z4584,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u29 Z1468 29),(R Z5358 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R (R Z6504 u40 40) u104 104),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,Z3260⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4810 u60 60) u72 72) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 (R u80 Z1644 80) 96),Z5505,(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,⟨(R u113 Z2552 113),(R Z6825 u24 24),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3566⟩,⟨⟨(R Z1121 u24 24),Z5097,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1894 u39 39),(R (R Z5677 u60 60) u124 124),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2764,(R Z7176 u24 24),Z2764,Z2764⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3848,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1128,Z5103,Z1128,Z1128⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5697,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2772,(R Z7231 u24 24),Z2772,Z2772⟩⟩,⟨⟨(R u65 Z227 65),Z4240,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1330,Z5231,Z1330,Z1330⟩,⟨Z2219,Z6022,Z2219,Z2219⟩,⟨(R u113 Z2939 113),(R (R (R Z7660 u24 24) u40 40) u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u12 Z518 12),Z4602,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1474 29),(R Z5378 u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2382,Z6524,Z2382,Z2382⟩,(R u96 Z3299 96)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4821 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u96 (R u80 Z1652 80) 96),Z5515,(R u96 (R u80 Z1652 80) 96),(R u96 (R u80 Z1652 80) 96)⟩,⟨(R u113 Z2557 113),(R Z6838 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3885,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1167,Z5129,Z1167,Z1167⟩,⟨(R u103 Z2019 103),Z5784,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2796,(R (R Z7345 u40 40) u104 104),Z2796,Z2796⟩⟩,⟨⟨Z283,(R Z4277 u84 84),Z283,Z283⟩,⟨Z1358,(R (R Z5274 u60 60) u124 124),Z1358,Z1358⟩,⟨(R u12 Z2249 12),Z6210,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3016,(R (R (R Z7711 u40 40) u64 64) u104 104),Z3016,Z3016⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4712 u60 60) u124 124),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1495 93),(R Z5411 u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2435,(R (R Z6620 u40 40) u104 104),Z2435,Z2435⟩,Z3335⟩,⟨⟨Z936,(R Z4863 u72 72),Z936,Z936⟩,⟨Z1754,Z5572,Z1754,Z1754⟩,⟨(R u113 Z2612 113),(R Z6905 u24 24),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4040 u60 60) u72 72) u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1196,(R (R Z5180 u60 60) u124 124),Z1196,Z1196⟩,⟨(R u109 Z2122 109),Z5853,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u103 Z2830 103),(R (R (R Z7504 u24 24) u40 40) u104 104),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z340,Z4370,Z340,Z340⟩,⟨Z1388,Z5305,Z1388,Z1388⟩,⟨(R u45 Z2312 45),Z6392,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R (R Z7775 u40 40) u64 64) u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z4765 u60 60) u72 72) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1531 93),(R (R Z5440 u60 60) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2505 49),Z6735,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3456⟩,⟨⟨Z993,(R (R (R Z4902 u60 60) u72 72) u124 124),Z993,Z993⟩,⟨Z1818,Z5596,Z1818,Z1818⟩,⟨Z2660,(R Z7021 u64 64),Z2660,Z2660⟩,Z3735⟩⟩,⟨⟨⟨Z141,Z4172,Z141,Z141⟩,⟨(R u93 Z1286 93),(R Z5204 u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u106 Z2183 106),(R (R Z5870 u60 60) u124 124),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z2877,(R (R Z7577 u24 24) u64 64),Z2877,Z2877⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4502 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1409,(R Z5330 u84 84),Z1409,Z1409⟩,⟨Z2329,(R Z6458 u24 24),Z2329,Z2329⟩,Z3209⟩,⟨⟨(R Z748 u16 16),(R (R Z4794 u72 72) u84 84),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u96 (R u93 Z1583 93) 96),Z5479,(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨(R u49 Z2523 49),Z6800,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3527⟩,⟨⟨(R u93 Z1082 93),(R Z5079 u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1853,(R (R Z5647 u60 60) u124 124),Z1853,Z1853⟩,⟨Z2736,(R Z7112 u24 24),Z2736,Z2736⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1137,Z5110,Z1137,Z1137⟩,⟨(R Z1946 u40 40),Z5701,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2776,(R (R (R Z7271 u40 40) u64 64) u104 104),Z2776,Z2776⟩⟩,⟨⟨Z244,Z4247,Z244,Z244⟩,⟨Z1342,Z5241,Z1342,Z1342⟩,⟨Z2225,(R (R Z6070 u40 40) u104 104),Z2225,Z2225⟩,⟨(R (R Z2970 u42 42) u60 60),(R (R (R (R Z7666 u24 24) u40 40) u64 64) u104 104),(R (R Z2970 u42 42) u60 60),(R (R Z2970 u42 42) u60 60)⟩⟩,⟨⟨Z550,(R (R Z4612 u60 60) u124 124),Z550,Z550⟩,⟨(R u29 Z1483 29),(R Z5385 u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2394 45),(R (R Z6540 u40 40) u104 104),(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R u96 Z3310 96)⟩,⟨⟨Z906,(R Z4825 u72 72),Z906,Z906⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5526,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2576 49),Z6842,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3983 u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1172 u24 24),Z5148,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R (R u103 Z2024 103) u104 104),Z5803,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2815,(R Z7361 u64 64),Z2815,Z2815⟩⟩,⟨⟨Z293,(R Z4296 u84 84),Z293,Z293⟩,⟨Z1368,Z5280,Z1368,Z1368⟩,⟨(R u106 Z2270 106),(R Z6246 u24 24),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3038,(R Z7729 u64 64),Z3038,Z3038⟩⟩,⟨⟨(R u12 Z575 12),(R (R Z4724 u60 60) u124 124),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u93 Z1499 93),(R (R (R Z5415 u60 60) u84 84) u124 124),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6630,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3392⟩,⟨⟨Z960,(R Z4872 u72 72),Z960,Z960⟩,⟨Z1761,Z5577,Z1761,Z1761⟩,⟨(R u113 Z2616 113),(R (R Z6963 u40 40) u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4047 u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1200,Z5185,Z1200,Z1200⟩,⟨(R u106 Z2170 106),(R (R Z5857 u60 60) u124 124),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2835,Z7516,Z2835,Z2835⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4410 u60 60) u124 124),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1393,Z5309,Z1393,Z1393⟩,⟨(R u109 Z2316 109),(R Z6404 u24 24),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7803 u40 40) u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4770 u72 72),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1535 93),Z5448,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2509 113),(R Z6747 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3463⟩,⟨⟨Z1003,Z5059,Z1003,Z1003⟩,⟨Z1826,Z5621,Z1826,Z1826⟩,⟨(R Z2677 u84 84),Z7057,(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3758⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4184,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u93 Z1299 93),Z5208,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u106 Z2187 106),Z5974,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R Z2887 u104 104),(R Z7587 u64 64),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z459,Z4556,Z459,Z459⟩,⟨Z1413,(R Z5339 u84 84),Z1413,Z1413⟩,⟨(R u45 Z2337 45),(R Z6466 u24 24),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u80 Z759 80),(R (R Z4798 u72 72) u84 84),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1593 93),Z5497,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2528 49),(R (R Z6810 u40 40) u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3536⟩,⟨⟨Z1101,(R Z5086 u84 84),Z1101,Z1101⟩,⟨(R Z1865 u104 104),(R (R Z5651 u60 60) u124 124),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2749,Z7123,Z2749,Z2749⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3875,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1143,Z5114,Z1143,Z1143⟩,⟨Z1969,(R (R Z5706 u60 60) u124 124),Z1969,Z1969⟩,⟨Z2780,(R Z7320 u24 24),Z2780,Z2780⟩⟩,⟨⟨Z258,(R Z4253 u84 84),Z258,Z258⟩,⟨Z1349,Z5248,Z1349,Z1349⟩,⟨Z2236,Z6127,Z2236,Z2236⟩,⟨(R u106 Z2982 106),(R (R Z7684 u24 24) u64 64),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z556,(R (R Z4683 u60 60) u124 124),Z556,Z556⟩,⟨(R u93 Z1487 93),(R Z5389 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6570 u40 40) u104 104),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3321⟩,⟨⟨Z927,(R Z4836 u72 72),Z927,Z927⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5530,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2586 49),(R (R Z6857 u40 40) u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4012 u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1181,Z5159,Z1181,Z1181⟩,⟨(R (R u103 Z2028 103) u104 104),Z5807,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u103 Z2819 103),(R Z7382 u64 64),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R Z297 u72 72),(R Z4312 u84 84),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1375,Z5284,Z1375,Z1375⟩,⟨(R u45 Z2297 45),Z6350,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3044,(R (R Z7741 u40 40) u104 104),Z3044,Z3044⟩⟩,⟨⟨(R u12 Z585 12),(R Z4751 u72 72),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u29 Z1507 29),Z5422,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u80 Z2471 80),(R Z6652 u64 64),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3399⟩,⟨⟨Z981,(R (R (R Z4891 u60 60) u72 72) u124 124),Z981,Z981⟩,⟨Z1789,(R (R Z5581 u60 60) u124 124),Z1789,Z1789⟩,⟨Z2644,(R Z6977 u24 24),Z2644,Z2644⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4126 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u96 Z1242 96),(R (R Z5191 u60 60) u124 124),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u106 Z2175 106),(R (R Z5861 u60 60) u124 124),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R (R (R Z2864 u24 24) u40 40) u64 64),(R Z7556 u64 64),(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R (R Z2864 u24 24) u40 40) u64 64)⟩⟩,⟨⟨Z354,Z4449,Z354,Z354⟩,⟨Z1400,(R Z5313 u84 84),Z1400,Z1400⟩,⟨(R u109 Z2320 109),Z6422,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3181 u64 64),(R Z7822 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z696,(R Z4779 u72 72),Z696,Z696⟩,⟨(R u29 Z1565 29),Z5453,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2513 113),(R Z6767 u24 24),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3488⟩,⟨⟨(R Z1010 u24 24),Z5069,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1833,Z5639,Z1833,Z1833⟩,⟨(R u49 Z2682 49),(R Z7083 u24 24),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3762⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z4196,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1315,Z5217,Z1315,Z1315⟩,⟨Z2198,Z5988,Z2198,Z2198⟩,⟨(R Z2891 u104 104),(R Z7622 u64 64),(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩,⟨⟨(R u106 Z492 106),(R (R Z4579 u60 60) u124 124),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u12 Z1427 12),(R Z5353 u84 84),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u109 Z2357 109),(R (R Z6489 u24 24) u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3243⟩,⟨⟨(R u96 (R u80 Z819 80) 96),(R Z4804 u72 72),(R u96 (R u80 Z819 80) 96),(R u96 (R u80 Z819 80) 96)⟩,⟨(R u96 Z1639 96),Z5501,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u113 Z2549 113),(R (R (R Z6821 u24 24) u40 40) u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3559⟩,⟨⟨(R Z1117 u24 24),Z5090,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1869 u104 104),(R (R Z5669 u60 60) u124 124),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2757,(R (R (R Z7151 u40 40) u64 64) u104 104),Z2757,Z2757⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3880,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1147,Z5123,Z1147,Z1147⟩,⟨Z1975,Z5778,Z1975,Z1975⟩,⟨Z2784,(R Z7338 u24 24),Z2784,Z2784⟩⟩,⟨⟨Z263,(R Z4260 u84 84),Z263,Z263⟩,⟨Z1354,Z5254,Z1354,Z1354⟩,⟨Z2240,Z6182,Z2240,Z2240⟩,⟨(R u106 Z2992 106),(R Z7696 u64 64),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R Z560 u76 76),Z4692,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1491 93),(R Z5407 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2421 109),(R (R Z6608 u40 40) u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3327⟩,⟨⟨(R Z931 u84 84),(R Z4845 u72 72),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1736 u42 42),Z5554,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2602 113),(R Z6868 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4030 u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1190,Z5163,Z1190,Z1190⟩,⟨(R u109 (R u106 Z2110 106) 109),(R (R Z5811 u60 60) u124 124),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u103 Z2823 103),Z7490,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z306,Z4356,Z306,Z306⟩,⟨Z1382,Z5301,Z1382,Z1382⟩,⟨(R u45 Z2303 45),Z6360,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3048 u124 124),Z7748,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z4755 u72 72),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u96 (R u93 Z1527 93) 96),Z5430,(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R Z2482 u104 104),Z6713,(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3451⟩,⟨⟨(R Z986 u84 84),(R Z4897 u72 72),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u103 Z1808 103),Z5589,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2651,(R (R Z7009 u40 40) u104 104),Z2651,Z2651⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4152,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1260 29),(R Z5195 u84 84),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u106 Z2179 106),(R (R Z5866 u60 60) u124 124),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z2870,(R Z7571 u24 24),Z2870,Z2870⟩⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),(R (R Z4459 u60 60) u124 124),(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z1404,(R Z5322 u84 84),Z1404,Z1404⟩,⟨(R u109 Z2324 109),(R Z6449 u24 24),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3205⟩,⟨⟨Z724,(R Z4783 u72 72),Z724,Z724⟩,⟨(R u29 Z1569 29),Z5475,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2517 113),(R Z6778 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3501⟩,⟨⟨(R u29 Z1044 29),(R Z5073 u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1846,Z5643,Z1846,Z1846⟩,⟨(R u113 Z2719 113),(R Z7106 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3767⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z4215,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1323,Z5221,Z1323,Z1323⟩,⟨Z2211,Z6002,Z2211,Z2211⟩,⟨(R u113 Z2927 113),(R Z7637 u24 24),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u106 Z504 106),Z4587,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u29 Z1470 29),(R (R (R Z5360 u60 60) u84 84) u124 124),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z6506,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,Z3261⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4811 u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u96 (R u80 Z1646 80) 96),(R (R Z5506 u60 60) u124 124),(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩,⟨(R u113 Z2553 113),(R (R Z6828 u24 24) u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3572⟩,⟨⟨Z1122,Z5098,Z1122,Z1122⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5678,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2768,(R (R Z7180 u40 40) u104 104),Z2768,Z2768⟩,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3850,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1131,Z5105,Z1131,Z1131⟩,⟨Z1924,Z5698,Z1924,Z1924⟩,⟨Z2773,(R (R Z7237 u24 24) u64 64),Z2773,Z2773⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4242 u60 60) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1335,(R (R Z5232 u60 60) u124 124),Z1335,Z1335⟩,⟨Z2220,(R Z6026 u64 64),Z2220,Z2220⟩,⟨Z2942,(R (R (R Z7661 u24 24) u40 40) u104 104),Z2942,Z2942⟩⟩,⟨⟨(R u12 Z519 12),Z4604,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1475 29),(R (R (R Z5379 u60 60) u84 84) u124 124),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2383 45),(R Z6530 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R u96 Z3300 96)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4822 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u96 Z1654 96),Z5516,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2558 113),Z6839,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3593⟩⟩,⟨⟨⟨Z35,(R Z3978 u72 72),Z35,Z35⟩,⟨(R Z1169 u24 24),Z5133,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u103 Z2021 103),(R (R Z5786 u60 60) u124 124),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2802,Z7351,Z2802,Z2802⟩⟩,⟨⟨Z290,(R Z4278 u84 84),Z290,Z290⟩,⟨Z1359,Z5275,Z1359,Z1359⟩,⟨(R u12 Z2251 12),Z6224,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3018,(R Z7717 u64 64),Z3018,Z3018⟩⟩,⟨⟨(R u12 Z568 12),Z4716,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1496 93),(R (R (R Z5412 u60 60) u84 84) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2456 u40 40) u64 64),(R (R Z6624 u40 40) u104 104),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3337⟩,⟨⟨Z941,(R (R (R Z4865 u60 60) u72 72) u124 124),Z941,Z941⟩,⟨(R u106 Z1755 106),(R (R Z5574 u60 60) u124 124),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2613 113),(R Z6947 u24 24),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4042 u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1197,Z5182,Z1197,Z1197⟩,⟨(R u106 Z2164 106),(R (R Z5854 u60 60) u124 124),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2831,(R Z7505 u24 24),Z2831,Z2831⟩⟩,⟨⟨(R u103 Z341 103),Z4374,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1389,Z5306,Z1389,Z1389⟩,⟨(R u109 Z2313 109),(R Z6400 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7776,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4766 u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1532 93),Z5441,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2506 113),(R Z6736 u24 24),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3458⟩,⟨⟨Z997,(R Z4903 u72 72),Z997,Z997⟩,⟨Z1820,Z5612,Z1820,Z1820⟩,⟨Z2666,(R Z7030 u64 64),Z2666,Z2666⟩,Z3738⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4176,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R u93 Z1287 93),(R (R (R Z5205 u60 60) u84 84) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u106 Z2184 106),(R (R Z5872 u60 60) u124 124),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z2879,(R (R Z7580 u40 40) u104 104),Z2879,Z2879⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4503 u60 60) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1410,(R Z5335 u84 84),Z1410,Z1410⟩,⟨(R u45 Z2331 45),(R Z6460 u24 24),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3211⟩,⟨⟨(R u80 Z755 80),(R (R Z4795 u72 72) u84 84),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1590 93),Z5480,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2524 49),(R Z6805 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3528⟩,⟨⟨(R u93 Z1083 93),(R Z5083 u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1854,Z5648,Z1854,Z1854⟩,⟨Z2742,(R Z7116 u24 24),Z2742,Z2742⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1139,Z5111,Z1139,Z1139⟩,⟨(R Z1948 u40 40),(R (R Z5702 u60 60) u124 124),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2777,(R Z7277 u64 64),Z2777,Z2777⟩⟩,⟨⟨Z247,Z4248,Z247,Z247⟩,⟨Z1343,Z5242,Z1343,Z1343⟩,⟨Z2231,(R (R Z6072 u40 40) u104 104),Z2231,Z2231⟩,⟨(R (R Z2972 u42 42) u60 60),(R Z7670 u24 24),(R (R Z2972 u42 42) u60 60),(R (R Z2972 u42 42) u60 60)⟩⟩,⟨⟨Z551,Z4615,Z551,Z551⟩,⟨(R u93 Z1484 93),(R Z5386 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2395 45),Z6548,(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R Z3311 u124 124)⟩,⟨⟨Z907,(R Z4833 u72 72),Z907,Z907⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5527,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2577 49),(R (R Z6848 u40 40) u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3984 u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1173 u24 24),(R (R Z5154 u60 60) u124 124),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R Z5804 u60 60) u124 124),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u103 Z2816 103),(R (R Z7370 u40 40) u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R Z294 u72 72),(R (R (R Z4302 u60 60) u84 84) u124 124),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1369,Z5281,Z1369,Z1369⟩,⟨Z2273,Z6250,Z2273,Z2273⟩,⟨Z3041,(R (R Z7733 u40 40) u104 104),Z3041,Z3041⟩⟩,⟨⟨(R u12 Z579 12),(R (R Z4727 u60 60) u124 124),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1500,(R (R (R Z5416 u60 60) u84 84) u124 124),Z1500,Z1500⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z6638,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,Z3393⟩,⟨⟨Z962,(R (R (R Z4873 u60 60) u72 72) u124 124),Z962,Z962⟩,⟨Z1765,(R (R Z5578 u60 60) u124 124),Z1765,Z1765⟩,⟨(R u113 Z2617 113),(R Z6971 u24 24),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4048 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u96 Z1229 96),(R (R Z5187 u60 60) u124 124),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u106 Z2171 106),Z5858,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2840,(R Z7521 u64 64),Z2840,Z2840⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4412 u60 60) u124 124),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1394,(R (R Z5310 u60 60) u124 124),Z1394,Z1394⟩,⟨(R u109 Z2317 109),Z6406,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3158,(R (R (R Z7807 u40 40) u64 64) u104 104),Z3158,Z3158⟩⟩,⟨⟨(R Z693 u16 16),(R Z4771 u72 72),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1536 93),Z5449,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2510 113),Z6753,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3464⟩,⟨⟨Z1004,Z5060,Z1004,Z1004⟩,⟨Z1827,(R (R Z5622 u60 60) u124 124),Z1827,Z1827⟩,⟨(R (R Z2678 u84 84) u124 124),(R (R Z7060 u40 40) u104 104),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,Z3759⟩⟩,⟨⟨⟨Z160,Z4188,Z160,Z160⟩,⟨Z1304,Z5210,Z1304,Z1304⟩,⟨(R u106 Z2188 106),Z5978,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z2888,(R (R Z7606 u40 40) u104 104),Z2888,Z2888⟩⟩,⟨⟨(R u12 Z460 12),Z4567,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1415,(R Z5347 u84 84),Z1415,Z1415⟩,⟨(R u45 Z2338 45),(R Z6468 u24 24),(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R Z3235 u64 64)⟩,⟨⟨Z776,(R Z4799 u72 72),Z776,Z776⟩,⟨(R u93 Z1594 93),Z5498,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2530 49),Z6812,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3538⟩,⟨⟨Z1112,(R Z5087 u84 84),Z1112,Z1112⟩,⟨(R Z1866 u104 104),Z5652,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2750,Z7126,Z2750,Z2750⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3877,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1144,Z5115,Z1144,Z1144⟩,⟨(R Z1971 u104 104),(R (R Z5758 u60 60) u124 124),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2781,(R Z7331 u64 64),Z2781,Z2781⟩⟩,⟨⟨Z259,(R Z4254 u84 84),Z259,Z259⟩,⟨Z1350,Z5249,Z1350,Z1350⟩,⟨Z2237,(R (R Z6138 u40 40) u104 104),Z2237,Z2237⟩,⟨(R u106 Z2989 106),(R (R Z7686 u24 24) u64 64),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z557,Z4687,Z557,Z557⟩,⟨(R u93 Z1488 93),(R Z5403 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2411 109),(R (R Z6572 u40 40) u104 104),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3323⟩,⟨⟨Z928,(R Z4837 u72 72),Z928,Z928⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5546,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2589 49),(R (R Z6858 u40 40) u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4015 u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1184,Z5160,Z1184,Z1184⟩,⟨(R u103 Z2029 103),(R (R Z5808 u60 60) u124 124),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2820,(R Z7394 u64 64),Z2820,Z2820⟩⟩,⟨⟨Z298,Z4332,Z298,Z298⟩,⟨Z1376,Z5298,Z1376,Z1376⟩,⟨(R u45 Z2298 45),Z6352,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3045,(R (R Z7742 u40 40) u104 104),Z3045,Z3045⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R Z4752 u72 72) u84 84),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1508 29),Z5425,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u80 Z2474 80),(R Z6672 u64 64),(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3432⟩,⟨⟨(R Z983 u84 84),(R Z4894 u72 72),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u103 Z1796 103),Z5583,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2647,(R Z6980 u24 24),Z2647,Z2647⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4132,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1250 u72 72) u84 84),Z5192,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R u106 Z2176 106),(R (R Z5863 u60 60) u124 124),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R (R (R Z2866 u24 24) u40 40) u64 64),(R Z7567 u24 24),(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R (R Z2866 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4451,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1401,(R Z5314 u84 84),Z1401,Z1401⟩,⟨(R u109 Z2321 109),Z6426,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3182 u64 64),(R Z7832 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u80 Z708 80),(R Z4780 u72 72),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1566 29),Z5464,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2514 113),Z6768,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3495⟩,⟨⟨(R Z1011 u24 24),(R (R Z5070 u60 60) u124 124),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1834,(R (R Z5640 u60 60) u124 124),Z1834,Z1834⟩,⟨(R u113 Z2708 113),Z7084,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3763⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z4198,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1316,Z5218,Z1316,Z1316⟩,⟨Z2199,Z5994,Z2199,Z2199⟩,⟨(R Z2892 u104 104),(R Z7634 u24 24),(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩,⟨⟨(R u106 Z495 106),(R (R Z4580 u60 60) u124 124),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u96 Z1440 96),(R Z5354 u84 84),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u109 Z2358 109),(R (R Z6490 u24 24) u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3258⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R Z4808 u72 72),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u96 (R u80 Z1640 80) 96),Z5502,(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨(R u113 Z2550 113),(R Z6822 u24 24),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3563⟩,⟨⟨(R Z1118 u24 24),Z5092,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1870 u104 104),Z5675,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2762,(R Z7157 u64 64),Z2762,Z2762⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3881,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1148,(R (R Z5124 u60 60) u124 124),Z1148,Z1148⟩,⟨(R Z1976 u104 104),(R (R Z5780 u60 60) u124 124),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2785,(R Z7341 u24 24),Z2785,Z2785⟩⟩,⟨⟨Z267,(R Z4262 u84 84),Z267,Z267⟩,⟨Z1355,(R (R Z5255 u60 60) u124 124),Z1355,Z1355⟩,⟨Z2241,Z6190,Z2241,Z2241⟩,⟨(R Z2994 u124 124),Z7698,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4699 u60 60) u124 124),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1492 93),(R Z5408 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z6610 u40 40) u104 104),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3328⟩,⟨⟨(R Z932 u84 84),(R (R (R Z4846 u60 60) u72 72) u124 124),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u106 Z1749 106),(R (R Z5556 u60 60) u124 124),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2603 113),(R Z6873 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4032 u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1193,Z5164,Z1193,Z1193⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5812,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u103 Z2827 103),Z7495,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z308,(R (R Z4358 u60 60) u124 124),Z308,Z308⟩,⟨Z1383,Z5302,Z1383,Z1383⟩,⟨(R u45 Z2304 45),Z6374,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R Z3049 u124 124),(R (R Z7769 u40 40) u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4756 u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u96 (R u93 Z1528 93) 96),Z5434,(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨(R u49 Z2490 49),Z6720,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3452⟩,⟨⟨Z988,(R (R (R Z4898 u60 60) u72 72) u124 124),Z988,Z988⟩,⟨(R u103 Z1809 103),Z5592,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R Z2652 u60 60),(R (R Z7010 u40 40) u104 104),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4156,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1261 29),(R Z5198 u84 84),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u106 Z2180 106),(R (R Z5867 u60 60) u124 124),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2871,(R Z7572 u24 24),Z2871,Z2871⟩⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z4467,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨Z1406,(R (R (R Z5324 u60 60) u84 84) u124 124),Z1406,Z1406⟩,⟨(R u109 Z2325 109),(R Z6450 u24 24),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3206⟩,⟨⟨(R Z745 u16 16),(R (R Z4784 u72 72) u84 84),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u96 (R u93 Z1580 93) 96),Z5476,(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R u113 Z2518 113),Z6793,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3505⟩,⟨⟨(R u93 Z1070 93),(R Z5074 u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1847,(R (R Z5644 u60 60) u124 124),Z1847,Z1847⟩,⟨(R u113 Z2720 113),(R Z7107 u24 24),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4219,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1327,Z5226,Z1327,Z1327⟩,⟨Z2212,Z6006,Z2212,Z2212⟩,⟨(R u113 Z2928 113),(R Z7638 u24 24),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u106 Z505 106),Z4588,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u29 Z1471 29),(R Z5361 u84 84),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2363 109),Z6508,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3263⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4812 u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u96 (R u80 Z1648 80) 96),(R (R Z5507 u60 60) u124 124),(R u96 (R u80 Z1648 80) 96),(R u96 (R u80 Z1648 80) 96)⟩,⟨(R u113 Z2554 113),(R (R Z6831 u40 40) u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3574⟩,⟨⟨Z1124,(R (R Z5099 u60 60) u124 124),Z1124,Z1124⟩,⟨(R u109 Z1905 109),Z5693,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2769,(R Z7187 u64 64),Z2769,Z2769⟩,Z3842⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31723 ok31723)
