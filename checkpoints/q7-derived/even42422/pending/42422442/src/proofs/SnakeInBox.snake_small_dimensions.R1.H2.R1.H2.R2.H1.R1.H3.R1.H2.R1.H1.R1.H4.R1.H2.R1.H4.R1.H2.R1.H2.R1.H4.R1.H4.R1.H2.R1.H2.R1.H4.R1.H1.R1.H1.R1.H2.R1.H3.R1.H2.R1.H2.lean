import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s35552 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195149) (lf 57349) (lf 57349)) (node (lf 10847144912193109418018) (lf 1144030862041055299) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 125908377182341) (lf 7527172397661583638574) (lf 125908377182341) (lf 125908377182341)) (node (lf 16443580645) (lf 140751985139800) (lf 16443580645) (lf 16443580645))) (node (node (lf 1188959098322862084) (lf 3547567) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 3154468903) (lf 14227767324) (lf 3154468903) (lf 3154468903)) (node (lf 1062970472097464460) (lf 698136016963354636) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16980484325) (lf 8707691942095406694412) (lf 16980484325) (lf 16980484325))) (node (node (lf 10671497359) (lf 3277173) (lf 10671497359) (lf 10671497359)) (node (lf 9002857884217955877012) (lf 117659958689846) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16577716439) (lf 972862741596012564) (lf 16577716439) (lf 16577716439)) (node (lf 16980549813) (lf 828752496758816804) (lf 16980549813) (lf 16980549813))) (node (node (lf 963857191810515078) (lf 16912769148) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4362575917) (lf 864785697729937452) (lf 4362575917) (lf 4362575917)) (node (lf 6510338135) (lf 1130533259983028262) (lf 6510338135) (lf 6510338135)) (lf 2072701))) (node (node (node (lf 1335429) (lf 3440925) (lf 1335429) (lf 1335429)) (node (lf 128104447402149) (lf 123154966773776) (lf 128104447402149) (lf 128104447402149)) (node (lf 48933703852101) (lf 9371954895824997842998) (lf 48933703852101) (lf 48933703852101)) (node (lf 7986798631) (lf 1108015258624950299) (lf 7986798631) (lf 7986798631))) (node (node (lf 900812294115631236) (lf 3424597) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 1071961176664260774) (lf 138549069316126) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1728595) (lf 1044920335097200652) (lf 1728595) (lf 1728595)) (node (lf 1648386740300070958) (lf 882783597659455502) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 5435957263) (lf 3539325) (lf 5435957263) (lf 5435957263)) (node (lf 101717107859607) (lf 139651399532616) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564384981) (lf 1130504671606538262) (lf 14564384981) (lf 14564384981)) (node (lf 13798732086115580952630) (lf 9076626837863919976486) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 52228882882575) (lf 819744752982736926) (lf 52228882882575) (lf 52228882882575)) (node (lf 1564735) (lf 864790095776448564) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 1062950677531951160) (lf 1843297) (lf 1843297)) (lf 14093884496544902529086))) (node (node (node (lf 2483200005) (lf 3211559) (lf 2483200005) (lf 2483200005)) (node (lf 90068884478223274941366282) (lf 6715389541134645952528) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128107668906181) (lf 17181925403) (lf 128107668906181) (lf 128107668906181)) (node (lf 197919140266056) (lf 639585919246123016) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 42334217805837) (lf 3539291) (lf 42334217805837) (lf 42334217805837)) (node (lf 12148170899) (lf 100067101294636) (lf 12148170899) (lf 12148170899)) (node (lf 102762089264516544363790356) (lf 747682759824424974) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17248936173) (lf 6789149498030877360148) (lf 17248936173) (lf 17248936173))) (node (node (lf 14161191059) (lf 1008895936393117712) (lf 14161191059) (lf 14161191059)) (node (lf 106115288719541) (lf 1008893184392282140) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810635) (lf 1130494776941264932) (lf 1810635) (lf 1810635)) (node (lf 16577896681) (lf 972885277557784644) (lf 16577896681) (lf 16577896681))) (node (node (lf 15033958544) (lf 138549740724348) (lf 15033958544) (lf 15033958544)) (node (lf 12819292319) (lf 954873083440300104) (lf 12819292319) (lf 12819292319)) (node (lf 827459) (lf 1130533261996294212) (lf 827459) (lf 827459)) (lf 17249067201))) (node (node (node (lf 2617319431) (lf 3359031) (lf 2617319431) (lf 2617319431)) (node (lf 7315234829) (lf 9298023783451228373008) (lf 7315234829) (lf 7315234829)) (node (lf 59928820162573) (lf 85221278613512) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943787) (lf 1098953083654373384) (lf 16040943787) (lf 16040943787))) (node (node (lf 918828891648401540) (lf 3228009) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 93089501971846011145191444) (lf 123156980039726) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9003002017000365523092) (lf 1130537656418992142) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16309182643) (lf 1153011674626949142) (lf 16309182643) (lf 16309182643))) (node (node (lf 954862087049461892) (lf 12215148598) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1548459) (lf 1135019264605519900) (lf 1548459) (lf 1548459)) (node (lf 8389402717) (lf 1098968479434702884) (lf 8389402717) (lf 8389402717)) (node (lf 17248886969) (lf 1153052360986968152) (lf 17248886969) (lf 17248886969))) (node (node (lf 99517145063557) (lf 900818892459933748) (lf 99517145063557) (lf 99517145063557)) (node (lf 614467) (lf 9371729710346070769708) (lf 614467) (lf 614467)) (node (lf 1892515) (lf 130852286480464) (lf 1892515) (lf 1892515)) (lf 3227907)))) (node (node (node (node (lf 548869) (lf 3244303) (lf 548869) (lf 548869)) (node (lf 100617059377319) (lf 9663905808) (lf 100617059377319) (lf 100617059377319)) (node (lf 1026937276696404100) (lf 9371909855430677545006) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 15906676933) (lf 1130533264412213352) (lf 15906676933) (lf 15906676933))) (node (node (lf 1188989885118226438) (lf 3260741) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 3154436111) (lf 17046683676) (lf 3154436111) (lf 3154436111)) (node (lf 1663119) (lf 738675560435449868) (lf 1663119) (lf 1663119)) (node (lf 16980484269) (lf 9076861010750892507148) (lf 16980484269) (lf 16980484269))) (node (node (lf 11745222795) (lf 3277175) (lf 11745222795) (lf 11745222795)) (node (lf 65424767508531) (lf 109964048269376) (lf 65424767508531) (lf 65424767508531)) (node (lf 9076798002144061571222) (lf 1130533258775068692) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104664330421) (lf 882795692287361060) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7896026205551422750854) (lf 17046683715) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4094074909) (lf 1008900885806055468) (lf 4094074909) (lf 4094074909)) (node (lf 6376054815) (lf 1130537658029604902) (lf 6376054815) (lf 6376054815)) (lf 14020088513050675216444))) (node (node (node (lf 1204363) (lf 3359007) (lf 1204363) (lf 1204363)) (node (lf 101716168319113) (lf 864770297587531792) (lf 101716168319113) (lf 101716168319113)) (node (lf 48933166948361) (lf 9298167925027583557696) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638257831) (lf 140754334613612) (lf 15638257831) (lf 15638257831))) (node (node (lf 5033287691) (lf 3424599) (lf 5033287691) (lf 5033287691)) (node (lf 4362461229) (lf 12080971828) (lf 4362461229) (lf 4362461229)) (node (lf 14295916691) (lf 1071941932861472780) (lf 14295916691) (lf 14295916691)) (node (lf 17114718439) (lf 8560262105793049591822) (lf 17114718439) (lf 17114718439))) (node (node (lf 5435957257) (lf 3441023) (lf 5435957257) (lf 5435957257)) (node (lf 135802505322663) (lf 138552156323916) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101272277) (lf 137998776270870) (lf 15101272277) (lf 15101272277)) (node (lf 17114783975) (lf 8781623047872106397734) (lf 17114783975) (lf 17114783975))) (node (node (lf 12819095703) (lf 1134996726899245086) (lf 12819095703) (lf 12819095703)) (node (lf 8523358271) (lf 1135006073419169844) (lf 8523358271) (lf 8523358271)) (node (lf 12986944728738600517712) (lf 1130537659237564472) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 141304358953199))) (node (node (node (lf 10000343173) (lf 3326247) (lf 10000343173) (lf 10000343173)) (node (lf 11745452171) (lf 8264916043329066860560) (lf 11745452171) (lf 11745452171)) (node (lf 1044953874296242312) (lf 1130481580922486792) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 15638257833) (lf 675614716265152520) (lf 15638257833) (lf 15638257833))) (node (node (lf 95117487743115) (lf 3473761) (lf 95117487743115) (lf 95117487743115)) (node (lf 16308920467) (lf 116559775957036) (lf 16308920467) (lf 16308920467)) (node (lf 121510599237829) (lf 1130511268139532302) (lf 121510599237829) (lf 121510599237829)) (node (lf 140753462198504) (lf 1153012774004375572) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 1220629) (lf 1143993478645571600) (lf 1220629) (lf 1220629)) (node (lf 12953526455) (lf 112161460944924) (lf 12953526455) (lf 12953526455)) (node (lf 1827019) (lf 1130511269615927332) (lf 1827019) (lf 1827019)) (node (lf 17249001689) (lf 1153040265016705092) (lf 17249001689) (lf 17249001689))) (node (node (lf 417827) (lf 819749701120606252) (lf 417827) (lf 417827)) (node (lf 17114325151) (lf 954875282463555660) (lf 17114325151) (lf 17114325151)) (node (lf 843843) (lf 1130537660042870852) (lf 843843) (lf 843843)) (lf 17249050817))) (node (node (node (lf 9597689991) (lf 3277113) (lf 9597689991) (lf 9597689991)) (node (lf 130303739125925) (lf 9298113855443775946768) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827885064449117683724) (lf 1044920334828765192) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68726792478765) (lf 9003056017858387312648) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 81604190059559036492267526) (lf 3195245) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 99517816152213) (lf 105565196386356) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426915254295) (lf 140754333843470) (lf 65426915254295) (lf 65426915254295)) (node (lf 68727329415221) (lf 8560172038198548529174) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 47832447049751) (lf 13423108168) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564843) (lf 1144031961552699420) (lf 1564843) (lf 1564843)) (node (lf 6241820701) (lf 140754334023716) (lf 6241820701) (lf 6241820701)) (node (lf 1153056760913526968) (lf 9076897092324469669996) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 125906229502117) (lf 1144014371850010678) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115943860034904130) (lf 8264952087519248678956) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1876069) (lf 135250333057104) (lf 1876069) (lf 1876069)) (lf 3350935)))) (node (node (node (node (lf 155659) (lf 3195157) (lf 155659) (lf 155659)) (node (lf 100617059360903) (lf 95667175669776) (lf 100617059360903) (lf 100617059360903)) (node (lf 1646727) (lf 7822239241346715402292) (lf 1646727) (lf 1646727)) (node (lf 15369543845) (lf 1130537662458789992) (lf 15369543845) (lf 15369543845))) (node (node (lf 110510650499205) (lf 3391821) (lf 110510650499205) (lf 110510650499205)) (node (lf 61026049810447) (lf 98966650126366) (lf 61026049810447) (lf 61026049810447)) (node (lf 130856783528078) (lf 828747552983023628) (lf 130856783528078) (lf 130856783528078)) (node (lf 130307497500845) (lf 738668409583337486) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 11745353871) (lf 3187075) (lf 11745353871) (lf 11745353871)) (node (lf 65424767508503) (lf 123158187999296) (lf 65424767508503) (lf 65424767508503)) (node (lf 53332287348809) (lf 1130538756333289492) (lf 53332287348809) (lf 53332287348809)) (node (lf 69826975260759) (lf 1062939679261327396) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1302683) (lf 112155286855708) (lf 1302683) (lf 1302683)) (node (lf 8389107741) (lf 864786797241565230) (lf 8389107741) (lf 8389107741)) (node (lf 17114603743) (lf 882806692436803640) (lf 17114603743) (lf 17114603743)) (lf 9445872513900345131228))) (node (node (node (lf 1089541) (lf 3522847) (lf 1089541) (lf 1089541)) (node (lf 828755251310133384) (lf 1143993478645252112) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57729796874249) (lf 9371900862525073948744) (lf 57729796874249) (lf 57729796874249)) (node (lf 2023655) (lf 140754334629998) (lf 2023655) (lf 2023655))) (node (node (lf 7453250302387237781643) (lf 3277145) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 167130062766124) (lf 13691584588) (lf 167130062766124) (lf 167130062766124)) (node (lf 1089988771796639890) (lf 1107970729880502284) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 17114718383) (lf 1153052356020912142) (lf 17114718383) (lf 17114718383))) (node (node (lf 9731956873) (lf 9664225296) (lf 9731956873) (lf 9731956873)) (node (lf 9076653869361651925142) (lf 138552693194836) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778333) (lf 1062934734277804054) (lf 778333) (lf 778333)) (node (lf 16577781943) (lf 1153029269094957112) (lf 16577781943) (lf 16577781943))) (node (node (lf 15100797073) (lf 94569274638371) (lf 15100797073) (lf 15100797073)) (node (lf 4228243487) (lf 1008906383364194358) (lf 4228243487) (lf 4228243487)) (node (lf 1585320401323098192) (lf 140754334187576) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 9445881521099197104318))) (node (node (node (lf 11074117765) (lf 3178801) (lf 11074117765) (lf 11074117765)) (node (lf 3020251173) (lf 9297942718657935556624) (lf 3020251173) (lf 3020251173)) (node (lf 15772262603) (lf 738675560167014408) (lf 15772262603) (lf 15772262603)) (node (lf 15638241449) (lf 1153011673687425032) (lf 15638241449) (lf 15638241449))) (node (node (lf 112709673787525) (lf 3162467) (lf 112709673787525) (lf 112709673787525)) (node (lf 31339638579221) (lf 139649520484396) (lf 31339638579221) (lf 31339638579221)) (node (lf 134704738771093) (lf 1130522263255973902) (lf 134704738771093) (lf 134704738771093)) (node (lf 17181802728) (lf 1153029266679037972) (lf 17181802728) (lf 17181802728))) (node (node (lf 10182981046450943836164) (lf 10603749406) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12416622761) (lf 864786790262095900) (lf 12416622761) (lf 12416622761)) (node (lf 2056403) (lf 972867689868099620) (lf 2056403) (lf 2056403)) (node (lf 16577667257) (lf 1153055658179723332) (lf 16577667257) (lf 16577667257))) (node (node (lf 1466531) (lf 1135001675037114412) (lf 1466531) (lf 1466531)) (node (lf 4362575929) (lf 1008923975550238806) (lf 4362575929) (lf 4362575929)) (node (lf 942115) (lf 140750642700356) (lf 942115) (lf 942115)) (lf 2105569))) (node (node (node (lf 10134610055) (lf 3506491) (lf 10134610055) (lf 10134610055)) (node (lf 130304812884109) (lf 1376284) (lf 130304812884109) (lf 130304812884109)) (node (lf 130305886871749) (lf 1071941932593037320) (lf 130305886871749) (lf 130305886871749)) (node (lf 13429788191944845590572) (lf 1153051256106614792) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9961448981879765196806) (lf 3244399) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 134702591025317) (lf 117659824472116) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038939215151126) (lf 747682760227078164) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13724936101522781798452) (lf 9076861016248450646038) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10256777044239291965446) (lf 14227767331) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1466523) (lf 7379481342685233922078) (lf 1466523) (lf 1466523)) (node (lf 15101305045) (lf 1130511269750145062) (lf 15101305045) (lf 15101305045)) (lf 1153055660596461752)) (node (node (lf 8412526040113757855906) (lf 1135017065582231619) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 97926681115943859833552900) (lf 7527172396562072010796) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258149) (lf 1044953871208480856) (lf 7047258149) (lf 7047258149)) (lf 3547567)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277079) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322021408760414342) (lf 109960827043856) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1761415) (lf 9371846808334429126708) (lf 1761415) (lf 1761415)) (node (lf 7986815079) (lf 1071986464089030764) (lf 7986815079) (lf 7986815079))) (node (node (lf 900799099506311300) (lf 3293521) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 105015105872015) (lf 112160789856286) (lf 105015105872015) (lf 105015105872015)) (node (lf 53331750363153) (lf 85221547048972) (lf 53331750363153) (lf 53331750363153)) (node (lf 69826438324271) (lf 1153012773601722382) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1140973581) (lf 3416479) (lf 1140973581) (lf 1140973581)) (node (lf 93696104730989123407855654) (lf 116561655005256) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1549291054346977352) (lf 1130493676490096662) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 69826975031351) (lf 140748494864420) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10478164998020038606868) (lf 139648916504604) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12685058221) (lf 1008901985317683246) (lf 12685058221) (lf 12685058221)) (node (lf 14967038111) (lf 972878684984377400) (lf 14967038111) (lf 14967038111)) (lf 9335178535360133824700))) (node (node (node (lf 4630585349) (lf 3260709) (lf 4630585349) (lf 4630585349)) (node (lf 1044936279962468488) (lf 900812294115098640) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 13490495625) (lf 16844980251) (lf 13490495625) (lf 13490495625)) (node (lf 1621353597059760200) (lf 140754334695542) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 24740957921293) (lf 3391835) (lf 24740957921293) (lf 24740957921293)) (node (lf 1466419) (lf 16912810108) (lf 1466419) (lf 1466419)) (node (lf 48933972254741) (lf 698140415144149006) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114718439) (lf 9002686729286012026900) (lf 17114718439) (lf 17114718439))) (node (node (lf 1543675923) (lf 774698305241579536) (lf 1543675923) (lf 1543675923)) (node (lf 1515577) (lf 139652339056726) (lf 1515577) (lf 1515577)) (node (lf 778267) (lf 1130537656955863062) (lf 778267) (lf 778267)) (node (lf 140204310323415) (lf 1153051259327840312) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 15033680016) (lf 100066833752118) (lf 15033680016) (lf 15033680016)) (node (lf 12953575599) (lf 1008911880922333248) (lf 12953575599) (lf 12953575599)) (node (lf 1153045214564942040) (lf 1130522266879852612) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 2105599))) (node (node (node (lf 13221798021) (lf 3195187) (lf 13221798021) (lf 13221798021)) (node (lf 59926403964941) (lf 9371756716550672252944) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928820162635) (lf 828747552714588168) (lf 59928820162635) (lf 59928820162635)) (node (lf 15638012073) (lf 1153022668803866632) (lf 15638012073) (lf 15638012073))) (node (node (lf 918813498284261508) (lf 3309923) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 31339638464533) (lf 109962840309806) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002018649834406084) (lf 1130533258372415502) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16443662547) (lf 6125057705276382412822) (lf 16443662547) (lf 16443662547))) (node (node (lf 98966046916740) (lf 11678277678) (lf 98966046916740) (lf 98966046916740)) (node (lf 417835) (lf 1135007169977434140) (lf 417835) (lf 417835)) (node (lf 9224371956932425629850) (lf 1062939682415673380) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16443580633) (lf 1108015258624950352) (lf 16443580633) (lf 16443580633))) (node (node (lf 10773348927598900822020) (lf 954858784151855150) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 17248559293) (lf 7379481350381815316524) (lf 17248559293) (lf 17248559293)) (node (lf 1990885) (lf 127553751547984) (lf 1990885) (lf 1990885)) (lf 3162371))) (node (node (node (lf 1237127) (lf 3408193) (lf 1237127) (lf 1237127)) (node (lf 1062952877763674252) (lf 12214255644) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130305886822541) (lf 1107970729612066824) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726061) (lf 1152999579327774732) (lf 15906726061) (lf 15906726061))) (node (node (lf 9731956875) (lf 3482023) (lf 9731956875) (lf 9731956875)) (node (lf 6936804533563976614036) (lf 105565330604086) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14564384919) (lf 882790749048438804) (lf 14564384919) (lf 14564384919)) (node (lf 16443662517) (lf 8781397866791225835556) (lf 16443662517) (lf 16443662517))) (node (node (lf 100615985488007) (lf 14362001475) (lf 100615985488007) (lf 100615985488007)) (node (lf 2056347) (lf 8265105202209998159902) (lf 2056347) (lf 2056347)) (node (lf 16980353237) (lf 1130522264866586662) (lf 16980353237) (lf 16980353237)) (lf 2072827)) (node (node (lf 1368103) (lf 1135019264605519939) (lf 1368103) (lf 1368103)) (node (lf 125908377215173) (lf 9371765740242601426990) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852564549) (lf 1071975468972752984) (lf 7852564549) (lf 7852564549)) (lf 3227913))))) (node (node (node (node (node (lf 90117) (lf 3244301) (lf 90117) (lf 90117)) (node (lf 10847144907794593103878) (lf 1135024762163740739) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1026937276964864197) (lf 9298059828740921819182) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 15638241477) (lf 140751984877656) (lf 15638241477) (lf 15638241477))) (node (node (lf 9740205138888510980100) (lf 3178821) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3154468879) (lf 14362001436) (lf 3154468879) (lf 3154468879)) (node (lf 8707854107422429315212) (lf 698139315498287116) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906676941) (lf 1153022669072302092) (lf 15906676941) (lf 15906676941))) (node (node (lf 11745239183) (lf 3162487) (lf 11745239183) (lf 11745239183)) (node (lf 9002857885867424645268) (lf 123157516910646) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14967038103) (lf 1044920335634071572) (lf 14967038103) (lf 14967038103)) (node (lf 16443547861) (lf 8707691955289546227748) (lf 16443547861) (lf 16443547861))) (node (node (lf 963870386419851410) (lf 16912449603) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4362575901) (lf 900814494748966956) (lf 4362575901) (lf 4362575901)) (node (lf 8523620447) (lf 1071947981182058534) (lf 8523620447) (lf 8523620447)) (lf 68727329366109))) (node (node (node (lf 1138823) (lf 3473693) (lf 1138823) (lf 1138823)) (node (lf 101716168335497) (lf 138548129792016) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729796874309) (lf 7822320312737077985344) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040927463) (lf 1108015261108060268) (lf 16040927463) (lf 16040927463))) (node (node (lf 1138699) (lf 3539285) (lf 1138699) (lf 1138699)) (node (lf 1071952929991475342) (lf 139648580960286) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5839167571) (lf 1130531059214909452) (lf 5839167571) (lf 5839167571)) (node (lf 17114718443) (lf 7969876223440722624526) (lf 17114718443) (lf 17114718443))) (node (node (lf 1140957193) (lf 3359103) (lf 1140957193) (lf 1140957193)) (node (lf 135802102669479) (lf 116561923440716) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101272279) (lf 882790749182656534) (lf 15101272279) (lf 15101272279)) (node (lf 17114783987) (lf 1153022670817132582) (lf 17114783987) (lf 17114783987))) (node (node (lf 10551960982613777399830) (lf 900806791725080606) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362592311) (lf 900818892795478068) (lf 4362592311) (lf 4362592311)) (node (lf 53332690018385) (lf 1130533261190987832) (lf 53332690018385) (lf 53332690018385)) (lf 14093884496544902398014))) (node (node (node (lf 4630683653) (lf 3227943) (lf 4630683653) (lf 4630683653)) (node (lf 11745468587) (lf 7084324422609508073488) (lf 11745468587) (lf 11745468587)) (node (lf 119310502109321) (lf 698134917183275016) (lf 119310502109321) (lf 119310502109321)) (node (lf 197919140249672) (lf 7969633025762309292040) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 81000834017446539126980612) (lf 3318163) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16308936883) (lf 105564659515436) (lf 16308936883) (lf 16308936883)) (node (lf 102762974726248130400632852) (lf 1130494775464869902) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17248936169) (lf 7231871355800711905300) (lf 17248936169) (lf 17248936169))) (node (node (lf 12013723795) (lf 1134996725959720976) (lf 12013723795) (lf 12013723795)) (node (lf 101717107974313) (lf 1134993975837704220) (lf 101717107974313) (lf 101717107974313)) (node (lf 2056413) (lf 828752501791981604) (lf 2056413) (lf 2056413)) (node (lf 16577896665) (lf 1098986069003206724) (lf 16577896665) (lf 16577896665))) (node (node (lf 303139) (lf 139649252352126) (lf 303139) (lf 303139)) (node (lf 17114325175) (lf 963880282695057480) (lf 17114325175) (lf 17114325175)) (node (lf 827427) (lf 1071964473856475204) (lf 827427) (lf 827427)) (lf 141304358772929))) (node (node (node (lf 1543626759) (lf 3424567) (lf 1543626759) (lf 1543626759)) (node (lf 59926403915789) (lf 7527172381168909221904) (lf 59926403915789) (lf 59926403915789)) (node (lf 59929625468997) (lf 137997836746760) (lf 59929625468997) (lf 59929625468997)) (node (lf 9224444023324234301610) (lf 1107960283043332104) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1171471) (lf 3260777) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593337380) (lf 138550143057966) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9003002018649834291348) (lf 1107970730014720014) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 9224480056519836713138) (lf 6789149499130388987926) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 116560313360516) (lf 12214362166) (lf 116560313360516) (lf 116560313360516)) (node (lf 1548443) (lf 1144026463994478620) (lf 1548443) (lf 1548443)) (node (lf 6510321693) (lf 1130537657895387172) (lf 6510321693) (lf 6510321693)) (node (lf 17248755897) (lf 1153055659521900632) (lf 17248755897) (lf 17248755897))) (node (node (lf 125906229469349) (lf 963869282075697204) (lf 125906229469349) (lf 125906229469349)) (node (lf 680003) (lf 7084360466799689891884) (lf 680003) (lf 680003)) (node (lf 1925283) (lf 138004682096720) (lf 1925283) (lf 1925283)) (lf 3260675)))) (node (node (node (node (lf 90119) (lf 3293455) (lf 90119) (lf 90119)) (node (lf 96218610196615) (lf 86871082516496) (lf 96218610196615) (lf 96218610196615)) (node (lf 1026937276964839556) (lf 9371954891426951331886) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15906676901) (lf 1071984265065775208) (lf 15906676901) (lf 15906676901))) (node (node (lf 1188989885118226436) (lf 3293509) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 7449468967) (lf 11275583518) (lf 7449468967) (lf 7449468967)) (node (lf 1958111) (lf 1130493675819008012) (lf 1958111) (lf 1958111)) (node (lf 15906480301) (lf 6789068429939049660430) (lf 15906480301) (lf 15906480301))) (node (node (lf 96217938911367) (lf 3309943) (lf 96217938911367) (lf 96217938911367)) (node (lf 34638441930775) (lf 112163071557696) (lf 34638441930775) (lf 34638441930775)) (node (lf 1777753) (lf 1071941933398343700) (lf 1777753) (lf 1777753)) (node (lf 134705544077493) (lf 1153029267752779812) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1269787) (lf 11275624476) (lf 1269787) (lf 1269787)) (node (lf 8389107765) (lf 1144008874627416108) (lf 8389107765) (lf 8389107765)) (node (lf 8523603999) (lf 1130538757541249062) (lf 8523603999) (lf 8523603999)) (lf 14020088513050138345532))) (node (node (node (lf 1335435) (lf 3408159) (lf 1335435) (lf 1335435)) (node (lf 128105521160357) (lf 900799095143366672) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729259970569) (lf 9371954901322555981888) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577847527) (lf 1099009161364930670) (lf 16577847527) (lf 16577847527))) (node (node (lf 9597722763) (lf 3490135) (lf 9597722763) (lf 9597722763)) (node (lf 3154485265) (lf 12215189558) (lf 3154485265) (lf 3154485265)) (node (lf 16309215443) (lf 1130534357749841932) (lf 16309215443) (lf 16309215443)) (node (lf 1958119) (lf 9076770939857856561166) (lf 1958119) (lf 1958119))) (node (node (lf 10035389073414974177288) (lf 3506559) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 135801968320663) (lf 139651667968076) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564368585) (lf 1130522263792844822) (lf 14564368585) (lf 14564368585)) (node (lf 17114783959) (lf 1153040263003439142) (lf 17114783959) (lf 17114783959))) (node (node (lf 14966579351) (lf 1134993975838007326) (lf 14966579351) (lf 14966579351)) (node (lf 4228309039) (lf 1144013272673927220) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401457348696) (lf 1107986673805738040) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 9445881521099734106334))) (node (node (node (lf 11074084997) (lf 3326251) (lf 11074084997) (lf 11074084997)) (node (lf 15772016811) (lf 6715398548333900709904) (lf 15772016811) (lf 15772016811)) (node (lf 1663051) (lf 698139315229851656) (lf 1663051) (lf 1663051)) (node (lf 15638257833) (lf 8559964864919107715080) (lf 15638257833) (lf 15638257833))) (node (node (lf 112709673787531) (lf 3490145) (lf 112709673787531) (lf 112709673787531)) (node (lf 8929043885775664726162) (lf 117659287601196) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 121510599237781) (lf 85221681266702) (lf 121510599237781) (lf 121510599237781)) (node (lf 15973843176) (lf 9076626827968315326484) (lf 15973843176) (lf 15973843176))) (node (node (lf 29139004465171) (lf 1335324) (lf 29139004465171) (lf 29139004465171)) (node (lf 12416639145) (lf 138549740404764) (lf 12416639145) (lf 12416639145)) (node (lf 2056415) (lf 90170356006948) (lf 2056415) (lf 2056415)) (node (lf 17249001657) (lf 9076843027138708570180) (lf 17249001657) (lf 17249001657))) (node (node (lf 1351843) (lf 900814494413422636) (lf 1351843) (lf 1351843)) (node (lf 9371810785588483047582) (lf 1135019267558703180) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 942187) (lf 1130538759554515012) (lf 942187) (lf 942187)) (lf 17249050849))) (node (node (node (lf 10134560903) (lf 3309881) (lf 10134560903) (lf 10134560903)) (node (lf 130303739125901) (lf 9371900831738748370960) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344827939109294114947084) (lf 1130531058946473992) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68726792429613) (lf 9076842994153359736840) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 9961376916589078724614) (lf 3244397) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 103916265447573) (lf 109963242962996) (lf 103916265447573) (lf 103916265447573)) (node (lf 65426781003799) (lf 698140415546802196) (lf 65426781003799) (lf 65426781003799)) (node (lf 68727329300533) (lf 1044917583902015510) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 47832446984199) (lf 13422362691) (lf 47832446984199) (lf 47832446984199)) (node (lf 1564827) (lf 1144052852273938460) (lf 1564827) (lf 1564827)) (node (lf 8389369933) (lf 828753601303609382) (lf 8389369933) (lf 8389369933)) (node (lf 1153056760913395896) (lf 1153056760375722092) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 125905692565637) (lf 954868679756505152) (lf 125905692565637) (lf 125905692565637)) (node (lf 97926090784102505085681668) (lf 9297969755648862617644) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315726437) (lf 138005219033168) (lf 7315726437) (lf 7315726437)) (lf 3416479)))) (node (node (node (node (lf 286731) (lf 3277077) (lf 286731) (lf 286731)) (node (lf 127005875364007) (lf 98965710602256) (lf 127005875364007) (lf 127005875364007)) (node (lf 15503909065) (lf 8265006135112823734324) (lf 15503909065) (lf 15503909065)) (node (lf 9003074085041038983332) (lf 1108013062084804712) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 110512261111941) (lf 3457357) (lf 110512261111941) (lf 110512261111941)) (node (lf 61026049777679) (lf 100066161770526) (lf 61026049777679) (lf 61026049777679)) (node (lf 53331750395977) (lf 1130504670935449612) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104127393965) (lf 6789149494732342476814) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 6420178585566483398790) (lf 3219847) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 65424633258007) (lf 138551351017536) (lf 65424633258007) (lf 65424633258007)) (node (lf 53332287332425) (lf 140747891441684) (lf 53332287332425) (lf 53332287332425)) (node (lf 69826975260727) (lf 1071946878650286116) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1269907) (lf 116553870237724) (lf 1269907) (lf 1269907)) (node (lf 12953559221) (lf 900815594260594734) (lf 12953559221) (lf 12953559221)) (node (lf 15101321375) (lf 1130511270958104632) (lf 15101321375) (lf 15101321375)) (lf 9445872513900345131196))) (node (node (node (lf 872488965) (lf 3178789) (lf 872488965) (lf 872488965)) (node (lf 1044936279962468516) (lf 7379409277394614468624) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57730333745161) (lf 9372081006510169096264) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577781927) (lf 1130538762775740532) (lf 16577781927) (lf 16577781927))) (node (node (lf 1155085) (lf 3293529) (lf 1155085) (lf 1155085)) (node (lf 167128854790160) (lf 14228455508) (lf 167128854790160) (lf 167128854790160)) (node (lf 1744981) (lf 1130538755796418572) (lf 1744981) (lf 1744981)) (node (lf 1958063) (lf 6051207677487115059220) (lf 1958063) (lf 1958063))) (node (node (lf 9731940489) (lf 79169333723152) (lf 9731940489) (lf 9731940489)) (node (lf 9076626847213796245654) (lf 139652204838996) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 761931) (lf 1130533258909286422) (lf 761931) (lf 761931)) (node (lf 16577650871) (lf 140749837041720) (lf 16577650871) (lf 16577650871))) (node (node (lf 15101075615) (lf 94569275613228) (lf 15101075615) (lf 15101075615)) (node (lf 8523341871) (lf 1135007172930797622) (lf 8523341871) (lf 8523341871)) (node (lf 17248821471) (lf 107762542051396) (lf 17248821471) (lf 17248821471)) (lf 9408965512754617893054))) (node (node (node (lf 13221601413) (lf 3211569) (lf 13221601413) (lf 13221601413)) (node (lf 3020251149) (lf 9371729694952907980816) (lf 3020251149) (lf 3020251149)) (node (lf 1925323) (lf 1130493675550572552) (lf 1925323) (lf 1925323)) (node (lf 1908937) (lf 7231871349203642138632) (lf 1908937) (lf 1908937))) (node (node (lf 112711552868493) (lf 3195235) (lf 112711552868493) (lf 112711552868493)) (node (lf 64325255864371) (lf 98967723868206) (lf 64325255864371) (lf 64325255864371)) (node (lf 134705007206597) (lf 1044920335231418382) (lf 134705007206597) (lf 134705007206597)) (node (lf 1990771) (lf 140747421122580) (lf 1990771) (lf 1990771))) (node (node (lf 10182981059645083369476) (lf 1376419) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12953526441) (lf 900815587817930780) (lf 12953526441) (lf 12953526441)) (node (lf 1728667) (lf 1130522264732368932) (lf 1728667) (lf 1728667)) (node (lf 17248985321) (lf 140751984590928) (lf 17248985321) (lf 17248985321))) (node (node (lf 1351717) (lf 1144008874291871788) (lf 1351717) (lf 1351717)) (node (lf 1441187619047702584) (lf 1144037461929738336) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 548899) (lf 140754334285892) (lf 548899) (lf 548899)) (lf 2105537))) (node (node (node (lf 11208351879) (lf 3522875) (lf 11208351879) (lf 11208351879)) (node (lf 846771849111306380) (lf 11543085084) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 112713566560397) (lf 1130534357481406472) (lf 112713566560397) (lf 112713566560397)) (node (lf 13429720636300764741676) (lf 1153052355618258952) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 9961448981879698046982) (lf 3285391) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 134702591025301) (lf 123157382692916) (lf 134702591025301) (lf 134702591025301)) (node (lf 14564384979) (lf 1130494775867523092) (lf 14564384979) (lf 14564384979)) (node (lf 13724904574675183108148) (lf 1153055655092715542) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 100615985488019) (lf 14228414548) (lf 100615985488019) (lf 100615985488019)) (node (lf 2056371) (lf 7379508364282998194206) (lf 2056371) (lf 2056371)) (node (lf 15101305037) (lf 91269867634726) (lf 15101305037) (lf 15101305037)) (lf 2056315)) (node (node (lf 8412490009117514285188) (lf 1144024264971190339) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 117111747322053) (lf 9371900847131911159852) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852630117) (lf 1130531064315183192) (lf 7852630117) (lf 7852630117)) (lf 3383707)))) (node (node (node (node (lf 1106053) (lf 3326231) (lf 1106053) (lf 1106053)) (node (lf 8486322024707295297670) (lf 112159850332176) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1892487) (lf 9372080995515052818484) (lf 1892487) (lf 1892487)) (node (lf 7047274535) (lf 1130534364192292972) (lf 7047274535) (lf 7047274535))) (node (node (lf 7379454313395251101828) (lf 3342673) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 131404458746023) (lf 116558836432926) (lf 131404458746023) (lf 131404458746023)) (node (lf 1513254010118275088) (lf 137998105182220) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 69826438291503) (lf 828740402130911246) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 44531361898509) (lf 3441021) (lf 44531361898509) (lf 44531361898509)) (node (lf 93696104730989123407855638) (lf 117661166649416) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1549291054346960968) (lf 747682760361295894) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 13798732086116386390070) (lf 1153040262869221412) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 10478164998020038606860) (lf 92369916772382) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 16980091061) (lf 1135002774884286510) (lf 16980091061) (lf 16980091061)) (node (lf 2089183) (lf 1130522266074546232) (lf 2089183) (lf 2089183)) (lf 2089087))) (node (node (node (lf 1409392645) (lf 3309861) (lf 1409392645) (lf 1409392645)) (node (lf 1044936279962452104) (lf 918826692624613392) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 15638143177) (lf 138003205521435) (lf 15638143177) (lf 15638143177)) (node (lf 197919140266084) (lf 5239505895649074839560) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 42333143965709) (lf 3440987) (lf 42333143965709) (lf 42333143965709)) (node (lf 3691421747) (lf 17047027838) (lf 3691421747) (lf 3691421747)) (node (lf 64327403610133) (lf 1130485979371716622) (lf 64327403610133) (lf 64327403610133)) (node (lf 140203773452463) (lf 9076473705580984451092) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3422724115) (lf 783715955024183312) (lf 3422724115) (lf 3422724115)) (node (lf 35737953558581) (lf 138553498501216) (lf 35737953558581) (lf 35737953558581)) (node (lf 104576584825608356753915930) (lf 1130538756467507222) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 140204310323383) (lf 1153052358839484472) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 15033958558) (lf 105564391891008) (lf 15033958558) (lf 15033958558)) (node (lf 12953575583) (lf 1135012670488936512) (lf 12953575583) (lf 12953575583)) (node (lf 843877) (lf 1044942876092203076) (lf 843877) (lf 843877)) (lf 17249067233))) (node (node (node (lf 1105927) (lf 3277107) (lf 1105927) (lf 1105927)) (node (lf 4094009381) (lf 7379517363785671557136) (lf 4094009381) (lf 4094009381)) (node (lf 59928551710789) (lf 1130504670667014152) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449976939) (lf 9002893888271801679880) (lf 7449976939) (lf 7449976939))) (node (node (lf 7527046280383705464964) (lf 3342691) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 64325255864357) (lf 112161863598126) (lf 64325255864357) (lf 64325255864357)) (node (lf 8117540287063797563540) (lf 1071941932995690510) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16443662515) (lf 738672807629848598) (lf 16443662515) (lf 16443662515))) (node (node (lf 116558232961156) (lf 11677491246) (lf 116558232961156) (lf 116558232961156)) (node (lf 94905178124558540946620442) (lf 1008911876090232860) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810525) (lf 1130533259848810532) (lf 1810525) (lf 1810525)) (node (lf 16443580601) (lf 140753461166160) (lf 16443580601) (lf 16443580601))) (node (node (lf 99517413531813) (lf 1008901984982138926) (lf 99517413531813) (lf 99517413531813)) (node (lf 17248559289) (lf 7527055302971760164908) (lf 17248559289) (lf 17248559289)) (node (lf 1876131) (lf 138004279394384) (lf 1876131) (lf 1876131)) (lf 3187075))) (node (node (node (lf 1368199) (lf 3440961) (lf 1368199) (lf 1368199)) (node (lf 8707709974640019669132) (lf 12885426204) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062970472097464516) (lf 1130538755527983112) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 139104127639757) (lf 6789140486433576091660) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 96216999387271) (lf 3178869) (lf 96216999387271) (lf 96216999387271)) (node (lf 9002857885867424759972) (lf 109963377180726) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804250415255) (lf 1130511268542185492) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104664576213) (lf 9002758795676143108132) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 118208171532423) (lf 15033172003) (lf 118208171532423) (lf 118208171532423)) (node (lf 9224227824150015983770) (lf 9371909846634584522782) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16980353229) (lf 1044926383417786406) (lf 16980353229) (lf 16980353229)) (lf 2089211)) (node (node (lf 30239724199943) (lf 1144026466477916236) (lf 30239724199943) (lf 30239724199943)) (node (lf 117111478853765) (lf 7379562416274619760686) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564517) (lf 1130534362850115672) (lf 7852564517) (lf 7852564517)) (lf 3260681))))) (node (node (node (node (node (lf 155653) (lf 3162383) (lf 155653) (lf 155653)) (node (lf 10847144912192639614982) (lf 1144031961552699459) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 954875284611965060) (lf 9371846805035894243374) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 15638241445) (lf 140754334449752) (lf 15638241445) (lf 15638241445))) (node (node (lf 9740205138888510980100) (lf 3195205) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7449468971) (lf 15033171996) (lf 7449468971) (lf 7449468971)) (node (lf 1062970472097415308) (lf 1130484879725854732) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 15906676909) (lf 140746884251660) (lf 15906676909) (lf 15906676909))) (node (node (lf 96217938911371) (lf 3211639) (lf 96217938911371) (lf 96217938911371)) (node (lf 1499191) (lf 138550679928886) (lf 1499191) (lf 1499191)) (node (lf 135804653068439) (lf 1130531059751780372) (lf 135804653068439) (lf 135804653068439)) (node (lf 16443547829) (lf 9076626836764408348708) (lf 16443547829) (lf 16443547829))) (node (node (lf 963870385950048390) (lf 17046683683) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8389140541) (lf 918828893258481708) (lf 8389140541) (lf 8389140541)) (node (lf 6510338079) (lf 1130534359494672422) (lf 6510338079) (lf 6510338079)) (lf 68727329366077))) (node (node (node (lf 1204359) (lf 3490077) (lf 1204359) (lf 1204359)) (node (lf 128105521160359) (lf 139647641436176) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535120437257) (lf 9298077853035035983936) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577798375) (lf 1108015258960576620) (lf 16577798375) (lf 16577798375))) (node (node (lf 1006739467) (lf 3359063) (lf 1006739467) (lf 1006739467)) (node (lf 1071961176664260750) (lf 11544100908) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14430150867) (lf 1062934733606715404) (lf 14430150867) (lf 14430150867)) (node (lf 1958123) (lf 972855590743834638) (lf 1958123) (lf 1958123))) (node (node (lf 44531361882121) (lf 3383707) (lf 44531361882121) (lf 44531361882121)) (node (lf 100617327796375) (lf 117661435084876) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564384969) (lf 1130511268676403222) (lf 14564384969) (lf 14564384969)) (node (lf 16577880279) (lf 882796791798988838) (lf 16577880279) (lf 16577880279))) (node (node (lf 10551960982613777399822) (lf 918823944785068062) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362592303) (lf 954862088324022324) (lf 4362592303) (lf 4362592303)) (node (lf 53332555800657) (lf 1130534360702631992) (lf 53332555800657) (lf 53332555800657)) (lf 14093884496544365527102))) (node (node (node (lf 4630814725) (lf 3260711) (lf 4630814725) (lf 4630814725)) (node (lf 11611234443) (lf 7379472327789397770256) (lf 11611234443) (lf 11611234443)) (node (lf 128106595131529) (lf 1130480481410842632) (lf 128106595131529) (lf 128106595131529)) (node (lf 1908967) (lf 1152999579059339272) (lf 1908967) (lf 1908967))) (node (node (lf 81000834017453136196747268) (lf 3375457) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12282388627) (lf 109962706092076) (lf 12282388627) (lf 12282388627)) (node (lf 134704470319301) (lf 1130504671069667342) (lf 134704470319301) (lf 134704470319301)) (node (lf 17248919785) (lf 9002758786880050085908) (lf 17248919785) (lf 17248919785))) (node (node (lf 14161207443) (lf 1134986279256612880) (lf 14161207443) (lf 14161207443)) (node (lf 12416639157) (lf 94569274638364) (lf 12416639157) (lf 12416639157)) (node (lf 1810587) (lf 1130504672546062372) (lf 1810587) (lf 1810587)) (node (lf 16577896633) (lf 1107993268392165444) (lf 16577896633) (lf 16577896633))) (node (node (lf 319523) (lf 783720904101576748) (lf 319523) (lf 319523)) (node (lf 12819226783) (lf 1135017068535447624) (lf 12819226783) (lf 12819226783)) (node (lf 876647) (lf 1130534361507938372) (lf 876647) (lf 876647)) (lf 2105597))) (node (node (node (lf 2617368583) (lf 3178809) (lf 2617368583) (lf 2617368583)) (node (lf 90673421238057828838834188) (lf 9298059812248247402512) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 59928551661581) (lf 972862740790706184) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 140746615816200) (lf 1941613) (lf 1941613))) (node (node (lf 25840603766799) (lf 3309929) (lf 25840603766799) (lf 25840603766799)) (node (lf 93091568025198314593337364) (lf 139649654702126) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1761367) (lf 1130538755930636302) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 1153022669743390742) (lf 2007157) (lf 2007157))) (node (node (lf 1237015) (lf 12886237248) (lf 1237015) (lf 1237015)) (node (lf 2056381) (lf 1135023662652096540) (lf 2056381) (lf 2056381)) (node (lf 6241820749) (lf 1130538757407031332) (lf 6241820749) (lf 6241820749)) (node (lf 15638143161) (lf 9076861061328427384936) (lf 15638143161) (lf 15638143161))) (node (node (lf 125905424130181) (lf 900819991971561526) (lf 125905424130181) (lf 125905424130181)) (node (lf 1613893) (lf 7379508371979579588652) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 134150821412944) (lf 1990819) (lf 1990819)) (lf 3285391)))) (node (node (node (node (lf 155655) (lf 3326223) (lf 155655) (lf 155655)) (node (lf 127005338443943) (lf 11275468816) (lf 127005338443943) (lf 127005338443943)) (node (lf 1761481) (lf 9372080992216517935150) (lf 1761481) (lf 1761481)) (node (lf 16443547845) (lf 1130534363923857512) (lf 16443547845) (lf 16443547845))) (node (node (lf 110510650499207) (lf 3342661) (lf 110510650499207) (lf 110510650499207)) (node (lf 7449468943) (lf 94568603549726) (lf 7449468943) (lf 7449468943)) (node (lf 1826959) (lf 747682759690207244) (lf 1826959) (lf 1826959)) (node (lf 139104127590605) (lf 6789077437138304417806) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10671480967) (lf 3342711) (lf 10671480967) (lf 10671480967)) (node (lf 31339772698647) (lf 116561118134336) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287348821) (lf 1130534358286712852) (lf 53332287348821) (lf 53332287348821)) (node (lf 9298262528114529304756) (lf 972867685371740196) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 237595) (lf 95668450738204) (lf 237595) (lf 237595)) (node (lf 4094009373) (lf 810743601713020974) (lf 4094009373) (lf 4094009373)) (node (lf 15101321431) (lf 140748629696550) (lf 15101321431) (lf 15101321431)) (lf 114852565098911132447113276))) (node (node (node (lf 1335443) (lf 3440927) (lf 1335443) (lf 1335443)) (node (lf 128104447385737) (lf 918813493921284112) (lf 128104447385737) (lf 128104447385737)) (node (lf 57730333810761) (lf 7822338331533634011208) (lf 57730333810761) (lf 57730333810761)) (node (lf 1958119) (lf 1130537662861443182) (lf 1958119) (lf 1958119))) (node (node (lf 11476770955) (lf 3539287) (lf 11476770955) (lf 11476770955)) (node (lf 4362461201) (lf 12886278208) (lf 4362461201) (lf 4362461201)) (node (lf 14430134419) (lf 1098963530625744908) (lf 14430134419) (lf 14430134419)) (node (lf 16040911023) (lf 1153040261392826382) (lf 16040911023) (lf 16040911023))) (node (node (lf 79724190736521) (lf 3539327) (lf 79724190736521) (lf 79724190736521)) (node (lf 7010591510958326464662) (lf 117661971955796) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101272265) (lf 1044920335768289302) (lf 15101272265) (lf 15101272265)) (node (lf 17114783927) (lf 9076861025044543668262) (lf 17114783927) (lf 17114783927))) (node (node (lf 8191210140077751713934) (lf 1144003926154002462) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228309023) (lf 900819992307105846) (lf 4228309023) (lf 4228309023)) (node (lf 1585320401457348688) (lf 1130538758749208632) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 9445881521099734106302))) (node (node (node (lf 13221568645) (lf 3391789) (lf 13221568645) (lf 13221568645)) (node (lf 8633859947400709554314) (lf 7527055287578597376016) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12175328511995280900106) (lf 698140414741495816) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1908965) (lf 1153003977105915912) (lf 1908965) (lf 1908965))) (node (node (lf 112711552835723) (lf 3514795) (lf 112711552835723) (lf 112711552835723)) (node (lf 1482805) (lf 123156845821996) (lf 1482805) (lf 1482805)) (node (lf 134704738771141) (lf 137998239399950) (lf 134704738771141) (lf 134704738771141)) (node (lf 17181819116) (lf 1153022669609173012) (lf 17181819116) (lf 17181819116))) (node (node (lf 29139004465157) (lf 548892) (lf 29139004465157) (lf 29139004465157)) (node (lf 106115288703145) (lf 918828887084204060) (lf 106115288703145) (lf 106115288703145)) (node (lf 1826971) (lf 90168208523300) (lf 1826971) (lf 1826971)) (node (lf 16577798361) (lf 1153049061109858372) (lf 16577798361) (lf 16577798361))) (node (node (lf 1368227) (lf 918828892922937388) (lf 1368227) (lf 1368227)) (node (lf 1581121) (lf 963886879764824148) (lf 1581121) (lf 1581121)) (node (lf 876611) (lf 140750642249755) (lf 876611) (lf 876611)) (lf 17249050817))) (node (node (node (lf 11208302727) (lf 3359035) (lf 11208302727) (lf 11208302727)) (node (lf 130304812884133) (lf 9372080975723843518480) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939107644646129676) (lf 1062934733338279944) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 68726792233005) (lf 1153049057083326472) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9961448974183116652550) (lf 3309933) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 134702859493557) (lf 112162266251316) (lf 134702859493557) (lf 134702859493557)) (node (lf 12618104422856315822162) (lf 738675560972320788) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 68727329169461) (lf 140747555340310) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10256632915856606773254) (lf 13691543628) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 2056383) (lf 783718704742776862) (lf 2056383) (lf 2056383)) (node (lf 6241755165) (lf 1130504672680280102) (lf 6241755165) (lf 6241755165)) (lf 1108019664322756792)) (node (node (lf 125906229436549) (lf 918844286085726280) (lf 125906229436549) (lf 125906229436549)) (node (lf 97926681079912863791333380) (lf 9371756731943835041836) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852597349) (lf 17181139024) (lf 7852597349) (lf 7852597349)) (lf 3449251)))) (node (node (node (node (lf 548875) (lf 3162391) (lf 548875) (lf 548875)) (node (lf 6715398561535624495238) (lf 100065222246416) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14430052487) (lf 7527172400960118521908) (lf 14430052487) (lf 14430052487)) (node (lf 1892455) (lf 1130538761970434152) (lf 1892455) (lf 1892455))) (node (node (lf 110512261177481) (lf 3539277) (lf 110512261177481) (lf 110512261177481)) (node (lf 96218744414351) (lf 105563719991326) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535388905489) (lf 882790748511567884) (lf 44535388905489) (lf 44535388905489)) (node (lf 9298226494919463764140) (lf 747675608838094862) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1187857) (lf 3375485) (lf 1187857) (lf 1187857)) (node (lf 65424633159703) (lf 139650862661696) (lf 65424633159703) (lf 65424633159703)) (node (lf 1549291054346977364) (lf 140754333892628) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 69826975162455) (lf 1098968476817162276) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1269899) (lf 123156241842204) (lf 1269899) (lf 1269899)) (node (lf 12953559213) (lf 918829992770109486) (lf 12953559213) (lf 12953559213)) (node (lf 1827031) (lf 101165472284728) (lf 1827031) (lf 1827031)) (lf 9445872513900345000124))) (node (node (node (lf 1409359877) (lf 3195173) (lf 1409359877) (lf 1409359877)) (node (lf 1044928033423917192) (lf 774711504548495376) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14564270277) (lf 9371900864724097204300) (lf 14564270277) (lf 14564270277)) (node (lf 1892519) (lf 140754334679156) (lf 1892519) (lf 1892519))) (node (node (lf 24740957888523) (lf 3342681) (lf 24740957888523) (lf 24740957888523)) (node (lf 167130062766096) (lf 14362673238) (lf 167130062766096) (lf 167130062766096)) (node (lf 64327135158293) (lf 140747891376140) (lf 64327135158293) (lf 64327135158293)) (node (lf 17114718443) (lf 6124994653782087483412) (lf 17114718443) (lf 17114718443))) (node (node (lf 79724123619464) (lf 711647910458277904) (lf 79724123619464) (lf 79724123619464)) (node (lf 9076653869361651826838) (lf 123159664394326) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778323) (lf 1071941933532561430) (lf 778323) (lf 778323)) (node (lf 140204310421719) (lf 1153040264211398712) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 15101075601) (lf 95668787241006) (lf 15101075601) (lf 15101075601)) (node (lf 8523341855) (lf 900825489865244736) (lf 8523341855) (lf 8523341855)) (node (lf 17248821469) (lf 138001863278660) (lf 17248821469) (lf 17248821469)) (lf 17249067261))) (node (node (node (lf 11074183301) (lf 3244337) (lf 11074183301) (lf 11074183301)) (node (lf 7315234859) (lf 7084360451406527102992) (lf 7315234859) (lf 7315234859)) (node (lf 1663115) (lf 747682759421771784) (lf 1663115) (lf 1663115)) (node (lf 1908905) (lf 747672310303211528) (lf 1908905) (lf 1908905))) (node (node (lf 112711552835717) (lf 3228003) (lf 112711552835717) (lf 112711552835717)) (node (lf 64324987412517) (lf 100067235512366) (lf 64324987412517) (lf 64324987412517)) (node (lf 121510330671253) (lf 1130531059349127182) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986913395) (lf 1153040261795479572) (lf 7986913395) (lf 7986913395))) (node (node (lf 117110136283283) (lf 11544059948) (lf 117110136283283) (lf 117110136283283)) (node (lf 499739) (lf 1144013269854748700) (lf 499739) (lf 499739)) (node (lf 2056395) (lf 1044925283906158628) (lf 2056395) (lf 2056395)) (node (lf 17248985305) (lf 1108013059601662032) (lf 17248985305) (lf 17248985305))) (node (node (lf 10773132750418740527108) (lf 819750800632234030) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 17248559295) (lf 6641611587432091074604) (lf 17248559295) (lf 17248559295)) (node (lf 106994141370981130044981282) (lf 118757658394704) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 17248821441))) (node (node (node (lf 1171591) (lf 3350935) (lf 1171591) (lf 1171591)) (node (lf 1062952877763674276) (lf 11677319196) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130306960629957) (lf 1098963530357309448) (lf 130306960629957) (lf 130306960629957)) (node (lf 16980484331) (lf 1153055654153191432) (lf 16980484331) (lf 16980484331))) (node (node (lf 87420906365067) (lf 3309935) (lf 87420906365067) (lf 87420906365067)) (node (lf 103915996881045) (lf 138550545711156) (lf 103915996881045) (lf 103915996881045)) (node (lf 14967054551) (lf 828747553519894548) (lf 14967054551) (lf 14967054551)) (node (lf 16980549875) (lf 6789149506826970382372) (lf 16980549875) (lf 16980549875))) (node (node (lf 118208171532435) (lf 14227767363) (lf 118208171532435) (lf 118208171532435)) (node (lf 1400987) (lf 8264961087021922041886) (lf 1400987) (lf 1400987)) (node (lf 16980386013) (lf 137999850012710) (lf 16980386013) (lf 16980386013)) (lf 1024123)) (node (node (lf 8412526037914533249156) (lf 954875282128011340) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125907840344261) (lf 7379517380278345973806) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315693637) (lf 1062968269717995608) (lf 7315693637) (lf 7315693637)) (lf 3178761)))) (node (node (node (node (lf 1138821) (lf 3375389) (lf 1138821) (lf 1138821)) (node (lf 101716168335525) (lf 116557896908816) (lf 101716168335525) (lf 101716168335525)) (node (lf 126458200129670) (lf 7822320307239519846454) (lf 126458200129670) (lf 126458200129670)) (node (lf 7986864231) (lf 1099008061853302892) (lf 7986864231) (lf 7986864231))) (node (node (lf 900812293645844612) (lf 3375445) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 131403384938639) (lf 117658348077086) (lf 131403384938639) (lf 131403384938639)) (node (lf 1513262256791027728) (lf 972862741059141644) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 1648378493627318318) (lf 7969822180245194080270) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 1140973577) (lf 3473789) (lf 1140973577) (lf 1140973577)) (node (lf 101717107957927) (lf 123158724870216) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709622509781) (lf 1130494776001740822) (lf 123709622509781) (lf 123709622509781)) (node (lf 13798732086116386258998) (lf 9076861023945032040484) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 85837127663780156267462668) (lf 774706001822973982) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 16980091053) (lf 1144009974139043886) (lf 16980091053) (lf 16980091053)) (node (lf 1826975) (lf 1044936279022436408) (lf 1826975) (lf 1826975)) (lf 69826975227999))) (node (node (node (lf 2483134469) (lf 3326245) (lf 2483134469) (lf 2483134469)) (node (lf 1400875) (lf 6420241635954756255760) (lf 1400875) (lf 1400875)) (node (lf 14564270217) (lf 138004279394331) (lf 14564270217) (lf 14564270217)) (node (lf 1621353597059760200) (lf 630578719991365640) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 42334217707533) (lf 3473755) (lf 42334217707533) (lf 42334217707533)) (node (lf 92487031301390908245950482) (lf 95669054717996) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327135043605) (lf 738675560569667598) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114718383) (lf 6125057704176870785044) (lf 17114718383) (lf 17114718383))) (node (node (lf 10134659219) (lf 819744752043212816) (lf 10134659219) (lf 10134659219)) (node (lf 171527639580724) (lf 139653010145376) (lf 171527639580724) (lf 171527639580724)) (node (lf 1827037) (lf 140754333909014) (lf 1827037) (lf 1827037)) (node (lf 9372058511608756486326) (lf 9076897063737167347768) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 123158188507280) (lf 112161460944931) (lf 123158188507280) (lf 123158188507280)) (node (lf 17114341567) (lf 1144019869743693888) (lf 17114341567) (lf 17114341567)) (node (lf 876645) (lf 1130531062973005892) (lf 876645) (lf 876645)) (lf 17249067201))) (node (node (node (lf 1006706695) (lf 3391797) (lf 1006706695) (lf 1006706695)) (node (lf 3020201997) (lf 7822284257551779889168) (lf 3020201997) (lf 3020201997)) (node (lf 59928820162629) (lf 882790748243132424) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040960235) (lf 9076680864566774104072) (lf 16040960235) (lf 16040960235))) (node (node (lf 918828891648401546) (lf 3178857) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 64325255864341) (lf 116559910174766) (lf 64325255864341) (lf 64325255864341)) (node (lf 9003002018649834406036) (lf 1130534357884059662) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577880275) (lf 9002749780780306956310) (lf 16577880275) (lf 16577880275))) (node (node (lf 116560313360530) (lf 12080930868) (lf 116560313360530) (lf 116560313360530)) (node (lf 1564861) (lf 1135012667535654940) (lf 1564861) (lf 1564861)) (node (lf 6510321749) (lf 1071946881670430756) (lf 6510321749) (lf 6510321749)) (node (lf 16443449529) (lf 140753863868496) (lf 16443449529) (lf 16443449529))) (node (node (lf 95119098552453) (lf 1135002774548742190) (lf 95119098552453) (lf 95119098552453)) (node (lf 1153027620231151800) (lf 8264925065921484406828) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925351) (lf 129752774836304) (lf 1925351) (lf 1925351)) (lf 3195139))) (node (node (node (lf 1122313) (lf 3506497) (lf 1122313) (lf 1122313)) (node (lf 1062952877763625100) (lf 13422362652) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 990904631520952460) (lf 140747891343368) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 139104127639725) (lf 738667310071709708) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9731956871) (lf 3195253) (lf 9731956871) (lf 9731956871)) (node (lf 9002857885867424759956) (lf 112162400469046) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16577650899) (lf 85222083919892) (lf 16577650899) (lf 16577650899)) (node (lf 16980549861) (lf 9076545771971115532324) (lf 16980549861) (lf 16980549861))) (node (node (lf 118209782210711) (lf 15033720928) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548349) (lf 783720904437121068) (lf 1548349) (lf 1548349)) (node (lf 1135030266232471756) (lf 1130531060959739942) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 2056435)) (node (node (lf 56628540203047) (lf 1144026463994478659) (lf 56628540203047) (lf 56628540203047)) (node (lf 125908377247941) (lf 8265006131814288850990) (lf 125908377247941) (lf 125908377247941)) (node (lf 6778560549) (lf 1130537661385048152) (lf 6778560549) (lf 6778560549)) (lf 3293449))))) (node (node (node (node (node (lf 286725) (lf 3211535) (lf 286725) (lf 286725)) (node (lf 88859811120685952352403462) (lf 1144052852273938499) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1026932878649892996) (lf 9298077843139431333934) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16443613413) (lf 1062977065811017832) (lf 16443613413) (lf 16443613413))) (node (node (lf 1188989884648439812) (lf 3227973) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 4228243495) (lf 16912449564) (lf 4228243495) (lf 4228243495)) (node (lf 1958091) (lf 698140415009931276) (lf 1958091) (lf 1958091)) (node (lf 16980484301) (lf 1153040261258608652) (lf 16980484301) (lf 16980484301))) (node (node (lf 10671480971) (lf 3252619) (lf 10671480971) (lf 10671480971)) (node (lf 31339772796951) (lf 139650191573046) (lf 31339772796951) (lf 31339772796951)) (node (lf 16577650839) (lf 1062934734143586324) (lf 16577650839) (lf 16577650839)) (node (lf 16443416757) (lf 1153022670682914852) (lf 16443416757) (lf 16443416757))) (node (node (lf 963870386419851398) (lf 17046986878) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4094074925) (lf 954857690277511212) (lf 4094074925) (lf 4094074925)) (node (lf 8523604055) (lf 1098969578946330662) (lf 8523604055) (lf 8523604055)) (lf 14020088513050675347516))) (node (node (node (lf 1335431) (lf 3522845) (lf 1335431) (lf 1335431)) (node (lf 128104447402121) (lf 92368640638992) (lf 128104447402121) (lf 128104447402121)) (node (lf 57730333745221) (lf 8265096213702441074752) (lf 57730333745221) (lf 57730333745221)) (node (lf 1908967) (lf 1130538762238869612) (lf 1908967) (lf 1908967))) (node (node (lf 2885804043) (lf 3408215) (lf 2885804043) (lf 2885804043)) (node (lf 1071961176664227982) (lf 11678318638) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16309199059) (lf 1130533258238197772) (lf 16309199059) (lf 16309199059)) (node (lf 16040943791) (lf 140747018469390) (lf 16040943791) (lf 16040943791))) (node (node (lf 5435957261) (lf 3408255) (lf 5435957261) (lf 5435957261)) (node (lf 105015642742935) (lf 123158993305676) (lf 105015642742935) (lf 105015642742935)) (node (lf 123709622493385) (lf 85222218137622) (lf 123709622493385) (lf 123709622493385)) (node (lf 16577880247) (lf 140748629082150) (lf 16577880247) (lf 16577880247))) (node (node (lf 10671546511) (lf 963857187447791646) (lf 10671546511) (lf 10671546511)) (node (lf 4362592287) (lf 1008905283852566580) (lf 4362592287) (lf 4362592287)) (node (lf 12986944728738600517712) (lf 1098979474550980664) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 115457101795695841518534718))) (node (node (node (lf 9463472261) (lf 3309863) (lf 9463472261) (lf 9463472261)) (node (lf 15772000427) (lf 7527046280379342618640) (lf 15772000427) (lf 15772000427)) (node (lf 128107668906121) (lf 698136016694919176) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638257865) (lf 7231799291609604079624) (lf 15638257865) (lf 15638257865))) (node (node (lf 81000834017453136398098436) (lf 3408225) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 16308953267) (lf 112161729380396) (lf 16308953267) (lf 16308953267)) (node (lf 117112149942421) (lf 882790748645785614) (lf 117112149942421) (lf 117112149942421)) (node (lf 140753462198504) (lf 9076545763175022510100) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 7748434236364146507923) (lf 1144003925214478352) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115288719529) (lf 109962437656604) (lf 106115288719529) (lf 106115288719529)) (node (lf 1827027) (lf 882795697320525860) (lf 1827027) (lf 1827027)) (node (lf 17249001705) (lf 140750642348100) (lf 17249001705) (lf 17249001705))) (node (node (lf 352291) (lf 810742495423397932) (lf 352291) (lf 352291)) (node (lf 17114325167) (lf 1144024267790205000) (lf 17114325167) (lf 17114325167)) (node (lf 942183) (lf 1098986071620747332) (lf 942183) (lf 942183)) (lf 17249050849))) (node (node (node (lf 2617434119) (lf 3211577) (lf 2617434119) (lf 2617434119)) (node (lf 95119232770189) (lf 9371846788543219826704) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344237589254090412032012) (lf 1130522262853320712) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68726792478797) (lf 1153040260990173192) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 25840603750411) (lf 3342697) (lf 25840603750411) (lf 25840603750411)) (node (lf 101716973740197) (lf 100067638165556) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426915254355) (lf 140747891392526) (lf 65426915254355) (lf 65426915254355)) (node (lf 68727329415253) (lf 882787995705966614) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 30238650327059) (lf 12885450816) (lf 30238650327059) (lf 30238650327059)) (node (lf 1564851) (lf 1144030862041055260) (lf 1564851) (lf 1564851)) (node (lf 8389369941) (lf 140748495478820) (lf 8389369941) (lf 8389369941)) (node (lf 1153056760913527000) (lf 9076870070726705397868) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 99517413499013) (lf 954863182198366262) (lf 99517413499013) (lf 99517413499013)) (node (lf 46734412161093) (lf 7527082324569524437036) (lf 46734412161093) (lf 46734412161093)) (node (lf 1089999768121016482) (lf 138005084799056) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3293443)))) (node (node (node (node (lf 548871) (lf 3457297) (lf 548871) (lf 548871)) (node (lf 127005875314855) (lf 94567664025616) (lf 127005875314855) (lf 127005875314855)) (node (lf 1892553) (lf 7379517383576880857140) (lf 1892553) (lf 1892553)) (node (lf 16443547813) (lf 1099005862830047336) (lf 16443547813) (lf 16443547813))) (node (node (lf 92918464454789) (lf 3244363) (lf 92918464454789) (lf 92918464454789)) (node (lf 61026049810471) (lf 95668115193886) (lf 61026049810471) (lf 61026049810471)) (node (lf 1958031) (lf 1130494775330652172) (lf 1958031) (lf 1958031)) (node (lf 139104127590573) (lf 6125057700878335901710) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11745222791) (lf 3449251) (lf 11745222791) (lf 11745222791)) (node (lf 65424767508519) (lf 117660629778496) (lf 65424767508519) (lf 65424767508519)) (node (lf 48934106603593) (lf 1130537656821645332) (lf 48934106603593) (lf 48934106603593)) (node (lf 2023543) (lf 1044925280483409956) (lf 2023543) (lf 2023543))) (node (node (lf 253979) (lf 109955995164700) (lf 253979) (lf 253979)) (node (lf 8389107757) (lf 819750800967778350) (lf 8389107757) (lf 8389107757)) (node (lf 1843423) (lf 140754334040102) (lf 1843423) (lf 1843423)) (lf 141304224719085))) (node (node (node (lf 729663413244969092) (lf 3490079) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 128105521160329) (lf 1134986279256293392) (lf 128105521160329) (lf 128105521160329)) (node (lf 48933703852041) (lf 9298113886230101524552) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040911015) (lf 1108016360619688046) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624254603) (lf 3211609) (lf 13624254603) (lf 13624254603)) (node (lf 4362444817) (lf 13423149128) (lf 4362444817) (lf 4362444817)) (node (lf 16309182611) (lf 1130537656284774412) (lf 16309182611) (lf 16309182611)) (node (lf 2089199) (lf 9076861011850404134926) (lf 2089199) (lf 2089199))) (node (node (lf 9731956877) (lf 10939924496) (lf 9731956877) (lf 9731956877)) (node (lf 9076653869361651925158) (lf 123159530176596) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1008925627905638600) (lf 1130531059885998102) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 16577781975) (lf 1153052357631524902) (lf 16577781975) (lf 16577781975))) (node (node (lf 12953313425) (lf 1144001175226966046) (lf 12953313425) (lf 12953313425)) (node (lf 8523341879) (lf 963870387090407478) (lf 8523341879) (lf 8523341879)) (node (lf 1585320401457315920) (lf 140749837656120) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 9445881521099733975230))) (node (node (node (lf 10000375941) (lf 3457325) (lf 10000375941) (lf 10000375941)) (node (lf 1417261) (lf 8264925050528321617936) (lf 1417261) (lf 1417261)) (node (lf 1679563) (lf 1130485978969063432) (lf 1679563) (lf 1679563)) (node (lf 15638241449) (lf 738665111048454152) (lf 15638241449) (lf 15638241449))) (node (node (lf 95117487743109) (lf 3539297) (lf 95117487743109) (lf 95117487743109)) (node (lf 31339638579237) (lf 138550008840236) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311307415701) (lf 972862741193359374) (lf 119311307415701) (lf 119311307415701)) (node (lf 17181819112) (lf 882786896194338836) (lf 17181819112) (lf 17181819112))) (node (node (lf 46732801187861) (lf 10940039198) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953526453) (lf 1135001672419213340) (lf 12953526453) (lf 12953526453)) (node (lf 1728715) (lf 137999715794980) (lf 1728715) (lf 1728715)) (node (lf 16577798329) (lf 9076861041537218084932) (lf 16577798329) (lf 16577798329))) (node (node (lf 1400995) (lf 954857689941966892) (lf 1400995) (lf 1400995)) (node (lf 4362592313) (lf 1135023665605214292) (lf 4362592313) (lf 4362592313)) (node (lf 942147) (lf 140750642962500) (lf 942147) (lf 942147)) (lf 141304224555201))) (node (node (node (lf 1122439) (lf 3391803) (lf 1122439) (lf 1122439)) (node (lf 130303739076749) (lf 10603446300) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114897932) (lf 1130533257969762312) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13429788191944845590604) (lf 9076861008551869251592) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 9961448981879765196810) (lf 3162479) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 101716973625493) (lf 116560312827956) (lf 101716973625493) (lf 101716973625493)) (node (lf 12617996333166656897046) (lf 1130493676355878932) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 13724936101522781798484) (lf 1153040261929697302) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10256777044238822162438) (lf 13690830915) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1466539) (lf 900812295054622750) (lf 1466539) (lf 1466539)) (node (lf 8389369885) (lf 882796796832153638) (lf 8389369885) (lf 8389369885)) (lf 1153056760108089528)) (node (node (lf 6641602578041397330052) (lf 963880277192015939) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681115941660810297348) (lf 8265006130714777223212) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258181) (lf 17181925456) (lf 7047258181) (lf 7047258181)) (lf 3514795)))) (node (node (node (node (lf 548883) (lf 3211543) (lf 548883) (lf 548883)) (node (lf 8486285992611741450374) (lf 105562780467216) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1892567) (lf 9298059832039456702516) (lf 1892567) (lf 1892567)) (node (lf 7449944167) (lf 140754334580840) (lf 7449944167) (lf 7449944167))) (node (node (lf 756683911430455428) (lf 3244369) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 131403384971431) (lf 109961766567966) (lf 131403384971431) (lf 131403384971431)) (node (lf 53331750395921) (lf 1130511268005314572) (lf 53331750395921) (lf 53331750395921)) (node (lf 1957999) (lf 7969741115451901263886) (lf 1957999) (lf 1957999))) (node (node (lf 9346855575561) (lf 3391869) (lf 9346855575561) (lf 9346855575561)) (node (lf 93694038668630720082395158) (lf 112163608428616) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1549287205854937160) (lf 738675561106538518) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 69826975162423) (lf 1107975676206120996) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 10478164980977407000588) (lf 138546787147804) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 16980123837) (lf 963865989043896366) (lf 16980123837) (lf 16980123837)) (node (lf 17114587351) (lf 138001057972280) (lf 17114587351) (lf 17114587351)) (lf 9445872513899808129212))) (node (node (node (lf 2483101701) (lf 3227941) (lf 2483101701) (lf 2483101701)) (node (lf 8560118005452542083208) (lf 810740301567524880) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15638012101) (lf 9372081013107238862932) (lf 15638012101) (lf 15638012101)) (node (lf 1908841) (lf 140753998405750) (lf 1908841) (lf 1908841))) (node (node (lf 42333143932939) (lf 3359067) (lf 42333143932939) (lf 42333143932939)) (node (lf 167130062749712) (lf 15033761888) (lf 167130062749712) (lf 167130062749712)) (node (lf 64327403610181) (lf 140754333827084) (lf 64327403610181) (lf 64327403610181)) (node (lf 16040943791) (lf 6789077440436839301140) (lf 16040943791) (lf 16040943791))) (node (node (lf 1204243) (lf 774708755769425936) (lf 1204243) (lf 1204243)) (node (lf 9076653868811560468630) (lf 138552827412566) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778315) (lf 1130534358420930582) (lf 778315) (lf 778315)) (node (lf 140204310421687) (lf 9076861034940148318264) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 12886196368) (lf 98967322124340) (lf 12886196368) (lf 12886196368)) (node (lf 12953575607) (lf 918839888374759488) (lf 12953575607) (lf 12953575607)) (node (lf 17248821465) (lf 972885282054144068) (lf 17248821465) (lf 17248821465)) (lf 17249067261))) (node (node (node (lf 13221666949) (lf 3309873) (lf 13221666949) (lf 13221666949)) (node (lf 59926403964965) (lf 7379508356586416799760) (lf 59926403964965) (lf 59926403964965)) (node (lf 1679437) (lf 1130494775062216712) (lf 1679437) (lf 1679437)) (node (lf 15638012073) (lf 1153012773199069192) (lf 15638012073) (lf 15638012073))) (node (node (lf 774698310208405636) (lf 3260771) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 64324987412501) (lf 105564793733166) (lf 64324987412501) (lf 64324987412501)) (node (lf 134704470204565) (lf 1062934733740933134) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577896691) (lf 9076861015148939018260) (lf 16577896691) (lf 16577896691))) (node (node (lf 117110136283269) (lf 11543273516) (lf 117110136283269) (lf 117110136283269)) (node (lf 1007677) (lf 864791188308672540) (lf 1007677) (lf 1007677)) (node (lf 1663131) (lf 1130531060825522212) (lf 1663131) (lf 1663131)) (node (lf 17248985273) (lf 140753058463824) (lf 17248985273) (lf 17248985273))) (node (node (lf 10773348923200854310916) (lf 900815593925050414) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12953559225) (lf 6715398563727063498796) (lf 12953559225) (lf 12953559225)) (node (lf 1892581) (lf 138003205521488) (lf 1892581) (lf 1892581)) (lf 17248821441))) (node (node (node (lf 11208417415) (lf 3375425) (lf 11208417415) (lf 11208417415)) (node (lf 1062944631225090188) (lf 12080021532) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 121509793800333) (lf 1130537656016338952) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906726093) (lf 639588118269378572) (lf 15906726093) (lf 15906726093))) (node (node (lf 96216999387275) (lf 3342703) (lf 96216999387275) (lf 96216999387275)) (node (lf 134702322458773) (lf 139650057355316) (lf 134702322458773) (lf 134702322458773)) (node (lf 16577667287) (lf 1130504671472320532) (lf 16577667287) (lf 16577667287)) (node (lf 16443662549) (lf 747687703466000420) (lf 16443662549) (lf 16443662549))) (node (node (lf 118209782145171) (lf 14362632278) (lf 118209782145171) (lf 118209782145171)) (node (lf 2056363) (lf 9371864810638310735902) (lf 2056363) (lf 2056363)) (node (lf 14832804045) (lf 972868789379727398) (lf 14832804045) (lf 14832804045)) (lf 1040507)) (node (node (lf 8412526040113556504708) (lf 1008918477656555596) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 112713432342661) (lf 7527091332868290822190) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693605) (lf 1130533263338471512) (lf 7315693605) (lf 7315693605)) (lf 3211529)))) (node (node (node (node (lf 1204357) (lf 3391773) (lf 1204357) (lf 1204357)) (node (lf 92919941079177) (lf 117657408552976) (lf 92919941079177) (lf 92919941079177)) (node (lf 1646665) (lf 7896107283534492270646) (lf 1646665) (lf 1646665)) (node (lf 7449927719) (lf 1130537662727225452) (lf 7449927719) (lf 7449927719))) (node (node (lf 900812294115631238) (lf 3391829) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 855780147877691534) (lf 123155906297886) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12396644407632368042000) (lf 1130522263121756172) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1648386740300103726) (lf 1153022669206519822) (lf 1648386740300103726) (lf 1648386740300103726))) (node (node (lf 44531361898505) (lf 3506557) (lf 44531361898505) (lf 44531361898505)) (node (lf 105015777091751) (lf 138551887888456) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441764553) (lf 828747553654112278) (lf 119311441764553) (lf 119311441764553)) (node (lf 13798700558169410289718) (lf 9002839861568947552294) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1302559) (lf 783713201077731358) (lf 1302559) (lf 1302559)) (node (lf 1135012671898681516) (lf 819754099502661684) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 17114587295) (lf 1130531062167699512) (lf 17114587295) (lf 17114587295)) (lf 69826975227967))) (node (node (node (lf 4630618117) (lf 3162407) (lf 4630618117) (lf 4630618117)) (node (lf 3154485291) (lf 6641602564839673528336) (lf 3154485291) (lf 3154485291)) (node (lf 15638012041) (lf 129752774959212) (lf 15638012041) (lf 15638012041)) (node (lf 1621353597059760200) (lf 1152998479547695112) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 42334217674757) (lf 3490139) (lf 42334217674757) (lf 42334217674757)) (node (lf 12282405043) (lf 98967589650476) (lf 12282405043) (lf 12282405043)) (node (lf 102762974726248130400632900) (lf 1130493675953225742) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16040960233) (lf 738671708118220820) (lf 16040960233) (lf 16040960233))) (node (node (lf 12013707411) (lf 963849490866397200) (lf 12013707411) (lf 12013707411)) (node (lf 171528109367350) (lf 139654889193596) (lf 171528109367350) (lf 171528109367350)) (node (lf 1810643) (lf 747687708499165220) (lf 1810643) (lf 1810643)) (node (lf 17249001717) (lf 1153055657374416952) (lf 17249001717) (lf 17249001717))) (node (node (lf 123158188507280) (lf 123156577935456) (lf 123158188507280) (lf 123158188507280)) (node (lf 12819292335) (lf 918844286421270600) (lf 12819292335) (lf 12819292335)) (node (lf 942181) (lf 1062957274601717828) (lf 942181) (lf 942181)) (lf 17249067233))) (node (node (node (lf 1543577607) (lf 3424565) (lf 1543577607) (lf 1543577607)) (node (lf 7315234853) (lf 8265006115321614434320) (lf 7315234853) (lf 7315234853)) (node (lf 44535388872717) (lf 1130511267736879112) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726059) (lf 1153029265873731592) (lf 15906726059) (lf 15906726059))) (node (node (lf 918828891447050372) (lf 3211625) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 64324987297813) (lf 117659421818926) (lf 64324987297813) (lf 64324987297813)) (node (lf 9002984002601856041108) (lf 1098963530759962638) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577880243) (lf 9076536757075279380502) (lf 16577880243) (lf 16577880243))) (node (node (lf 954862087049461892) (lf 12080144436) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1548467) (lf 954875276826345500) (lf 1548467) (lf 1548467)) (node (lf 6510321741) (lf 1130534359360454692) (lf 6510321741) (lf 6510321741)) (node (lf 17248887001) (lf 9076861052532334362712) (lf 17248887001) (lf 17248887001))) (node (node (lf 125905692598437) (lf 819754099167117364) (lf 125905692598437) (lf 125905692598437)) (node (lf 565315) (lf 9297942734051098345516) (lf 565315) (lf 565315)) (node (lf 1990887) (lf 138004547862608) (lf 1990887) (lf 1990887)) (lf 3219847))) (node (node (node (lf 40133315338247) (lf 3522881) (lf 40133315338247) (lf 40133315338247)) (node (lf 1433647) (lf 13690830876) (lf 1433647) (lf 1433647)) (node (lf 1062962225558880396) (lf 140754333794312) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 130307900154029) (lf 1153011673955860492) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 96217938927759) (lf 3228021) (lf 96217938927759) (lf 96217938927759)) (node (lf 9002839869819446395028) (lf 116560447045686) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430134423) (lf 137998642053140) (lf 14430134423) (lf 14430134423)) (node (lf 16980549845) (lf 1153012775078117412) (lf 16980549845) (lf 16980549845))) (node (node (lf 819742003734659206) (lf 15033172035) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362575925) (lf 810742502201393196) (lf 4362575925) (lf 4362575925)) (node (lf 1826911) (lf 1062940781927301158) (lf 1826911) (lf 1826911)) (lf 2056427)) (node (node (lf 10846928735012479320070) (lf 963886874261880899) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 117111747289221) (lf 9298023799943902789678) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906709733) (lf 1130538760896692312) (lf 15906709733) (lf 15906709733)) (lf 3326217))))))
set_option maxRecDepth 524288 in
private def p35552 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x435478a90c7083e10cc2158f0d1e1243662668f7ea18f240c40a8619218e1c7c2df863f11ca230c3fe805f02de001404350d78072021a863c05f0c3213942748f0d00f618d420e843521963c244728039218d435630c86d50bda1c7c27284e91e1a01ec31a841d083e10d4865843d1e12237c4728e4f07be244c461805f007222143fe83ed07de021422b84bd022a04740918ebf1d2239f4869c04f20ed434618a90baa19b353c6a590cd209610242018e4f0062014c227805f1cfa1564091847501023c443ff85eb219f21d4473863aa19b17a43068f150c761b5446e891112061c7c1888f190ec63c02865c41f086a18fc2f78f08a19300dc0198e7c835706ac84450c7810e431646187fca18701ac04e43358c6201bc20e433386660d9c19a50c1808e04b406d50bf80c6029400c5035838640d285ec06f0c5a13d420e50bb838a428a85cc04b216f01bc04e50b5830a060c00f8101013142ce0e2830f040a415432050b1908642be4838808a15b177c855c4f9083942a600f801b02fd429e00d8180a14b07141019061010d428e30d8067040942860e28139061a08140b7909f908a23cc40c430383c2055c17fc30306be0bfa7dec07b1f793f1e2cd86af0f55061e1e38fc68307061c0128182a0171cb4805509d8c3217b436a863911ba2444481871aa137072c02881eea13304f40ac484f91f2213a84bc73f1e31425630881f6a127131c2ac50918156035a847c3c1078a086a846ca9515220cec549508b877e0cb2844c13d0301421e43a88e683af070c01e826303ad421609e815ea10702ac08940db8156036a840c13d015600ba83fc1cd20fb18cc10d507b87723f3283cc92d10e70d6c440887292530c6c4948863921e218a83bc0ab01b141d60ca80d8a0e7129c371507191be41be48988fca0db073c122802ea0d70c3c1025069804e179a833c05709b924064798900a0cb073431785e6a0c70814830c87f0fe9417e0428835906a417648987f6a0b7238442ac90710a9416631e90578406415643f88dc9133230c44c505392222142828c9110fe9413e121829e9a1f36a416c8d0ea09b12fc48d88a1921e2282825c4432093013420446dd8bce1df436e8558922f015c20447eb922e1fac823c8c70b5541161ef83eca08715142ab847ca0830c3c5d6503f8386075a81ec06b013140ee50f8a1502d2282a3c3c77507161e1a36cc77d0db140e61ef85ef08460fb281bc803106d1b6636c8558a06b0b642f8804103b140ce2f784270c7d40c619e883f12222192817c7090f2940b609e815a81c3167c1e487b081bb037400e80e0a05715dc1f9847ca053194c3685027877a1dec39187bd0f5d40861c7866d0f151e5e46588cd10f914ce3bd83bd0b221f0c3d7862b072e15d43cb865d204111be2c8902688d311a4299846ea04f1dec3e183bd0f6113c627887ed105940960c685ab09760662811c57b0f2d40863bc87950f2e1b5c30385e682bb057400f81628143028400d809ea03f015c202501d80321f7e3ef87dca03716b43d29019924623127d7c00f00023eba80bc3c70f6540563018402a027073419082250431404604585171fb61fea807c6170c8140362f881d6a0170f0c3d6500989ee1072803c4c5200b134c2ac47e58c5208623edc86510d21f6c3f2890311c6400e38f85bf0c7d3f7600780011fb94006163837a9fff15dc2404ffd8e0e1db27fdc2bf065d3fce0d38ff302253fe602b84d702bd3fde7f088669feb0b7478a4ff3805206027f8c13d03091ece3bd87b29fdf23cc4344fed839601640174feb8c1211d42014fe98aee1562408c91310213f9e48888ee99b7337466d85589fcb3f8446f4fe38c220164203488b9186222a0a8c1a702fe00a4089400d8972003400081509fc3244c41a483d89ca145a3f4c7e9107902c60ca80b09fbf12e47d8c00f000217bc30b8fb09fbb17bc7d8c63f1f4e0fba0a8c5171f6222bc48980bb102205427d7c5171f5e0fba7edc8f311613f3e2b98fc890533f3c4144fd98d2e0a923f9c8290fe623142d64fd7839a086a7eac14302fd3f4e09e817e9fa304441524fcf924a23127e6c24305493f2e2bb84da9f93113c23e4fc78ef6166c35e87b09f8b073431a821a9f87221c401c9071005204e479881291d7241c4754fc18ef21e5a7dfc91311093ef631a82189f772314452c92511493ee640f88c6909b246442648ab9ef2231a454c8cd11551fb63f688a89f6f222c461883a9f6b0e547cb4fb38cb211227d8c00f00020fac28b8faf910a244c4574fad90be243c41047ad8ef61eb27d5c00f000217bc1f68fa98c7e3e9e442891311bd3e9642f890f12353e8e12182a09f4316c448f4f9f816619947cb4f9d82ae0ffc2714f9b924624527ccc1cf03a20dea7cbc24304f13e563bc839d0d261e627c0c7751f013e4e7c283d29f2321e440fc919103d3e3e0ed839904e5217643c891910b93e360a486e509b93e2e15f8f8984860e641bd4f87831a15bc0cc4f859ef221e27c1c4b10ab13e062b787889eff1834204487f922220fa3f8c7f110fd23463ed88d10ba93df609e802e9ef7129426e4f799232245a7bbc8771eeb24944144f73925620be466882e924724944914f71816609e27b7c39904e91fbe491892510ed16c63f788248b5f06342b18383033114c62d885310b5d3db633183750ab1) (ReplayFast.packedGroup 6 0x7fa8acc4bb0a2d44061cc83008fcb071488042198b1e16e20bbcebf1e023c5417f82dd013f12f45d2400d9e1e08647278177022a10fc006822f01410036313843f083a139408a8f01001a42ac2838f0d1e2e027c04c8227009a012477b8f091d7e0fb431083df22a500367808627087e107427281151db64564786800d044e3bdc04c896b07da019c02680491e123afc39085bb21410036780811501361f940268049008e3c2475f8e7d001a45428accf010c4e10fc20e84e520123c5c8a28ebf0142089c77b80670c4242828a2c04901311f96182830d0fc905de10c8e4f1e1e404421f8177013a012488c9144a2af07347de41779e02189c21f841d0ca2089c77b83ed22ae42ac2838f0d1e2e18840bb80490132071409981311cfa3a44052828900ca081c802d0b101d905de2838f1709fe16542728d4f1a963afc50c896912d6451457d808f22a605dc784802f209211548025157844e455c57d512790ce1b5438f91271091455e39983328fcb3bdc0e687e4a2ab012404b44e395de137e26f853f09c5454e25c80430a2e22bc45989131186221448583ef0b7e1c7a8a8c1390972453e0b78517103621d445a51459d7e3c0478a82ff05ba2baa89fc46504c22b1a89ec0470266025a89bc203056a414e829883ea257011c88dc13301311c8602184b902720fbc0b788830b87244440a42199e1e1c8410c85c30eb63c542f985f91e223c2489c914e8b87453c780883d0c4e08642e185bb22363bdc03080870ffa230c4238867040a3c5c1f68741083a3c5421b85f91e11446e10c81cd227e353c6a580ab091a12248a1912aa22b0c34102510580a644da852c34d036d41ae227849090cf0714835483da28a43221f6c30f061a445478b4219a02220f40918e7d023a3a440558d4f1a963c0487e8f17223609fc3139145214a3bdc0e68219220a0c141e6833f10ce21a448988f3110a1fec043805f1db642ac78683ed091a12248a18f08a14b018431090a4a20b3c04313883d21fa073410c8305039a048c73e9145023a3a448a88edb00be021c3fb87fd0fea244c4618911110a21ac40a91052279454608e8e91022a069c0db511b907a43f478b8f01024639f408e8e91022a420c0d38edb00be0c448a280870ffa230c435833f055a194c5c9483da0223c6403e8231039a192c32c8651024639f408e8e910156353c6a5875f0ea63c3478a883d0912123445791431226446c784514f824639f28a6c65b0ce5452e75f9149827205ba8a3c04f1ef942ae31390aaa28b189c6a78d4b006200e401a8f091d7e180c21b8407081211dc239841d098e44b2855c43b2155450e3018053086e101c2048477005e45062548558a27f0474748513d8156189c78683ed1e12014c21b802f083a123489dc4ad0a1144e62ff8053086e44de23c8406a26b048c73e8039006a3c2475f913388f243fa898c47708e61562897c1a7030544b62ca8558a23722141f6c03907be048c73e83ed07de115c25c90ff1d7d4026312843b201143fe0278115023a41de83b8e908e433c3c390911b21fe3c42895cf191e121d4c2fc8f14a2531c8c2f3511b8be6446a893c8751219234e48988d30ba944960e68218a24724444815121800603b288fc75f1e311c8678790ff0e4144762068aae907b107448b883ca2373c5488cc7531e31245e2598916a22f3c4c2478e90a2270714030906b8c4241aa044c0890002022a886c3230431441e1ef803907dd43fe3628f188e433c3c3908ef7222601848838f0d0c4e02243fb87fd1226230c442884721fe0c341878edb1e2e141c88650ff838a081431090fea22b141c76d47218e42444e78090118ec23c62390c1cd1e22441c78686270e423ef43288659083a13948088001006200e40448f090ffe102443a84b3116a145a808d01109663c643a98f15122f12dc25d8f09122e3afa888c81f10551c868838f0d060a1c8476d91111e1210dc32a8aaea22300e4888808b20bb4174442511187be00e41f783ed0972022c25984651d7e1ff473e813d1186013c435833d221f0b340b04721860a441c786805f01121fdc3ff87fd0fea244c43a88c31222221445a890d10d6205419f910f1e2e13a428b851902e215742c283a722223c6238ec7210b8e1c72888cd4d0ea63c5436a871f0e3a187480d510f8c4e1ccc886c741083a3c5421b8f09221700e487351078c4e10ec20e84f909ee3b6c78b805f01121ff43fa88c31222211c4358815220e3bdc884c1c50c420c5410251078c4e10ec20e84f71e2e13e476d81cd220e0c141888fbd044a3c02883d1050eca3c02882c6270876107427c8edb00be139419f8171079a067c78c85b70375440e02b9102a02718a4809510388821022831c1c5061a418c04451018512080a87fcf1721fb1d1c78c50fb859a0cf287cd0cf040543de09c816ca19f433c42450bb861a0b7481890baa1b3006c86c50f58c360c3485d9055035543ce48887f5010d43c611b8aaea1df006c01284cf02b543b63a58f18a1d71d8c78c41ab8bd618fa057c0351d7e04f401c8f09219200c46a78d4b022a056c26384d507e6036405785590a0a06aa874c28b0405439e1ef85f9096e0fba824c439209143962c183a92035438e2528508a1c31b5c30685e6a1bf123c78950dd89720fba86dc1370272056c75f504b8c1a133482550c79206)) (q (ReplayFast.packedGroup 6 0x2bc030805d1dee3a440e68635042e23be084802e815f04f403c800d015e3c5c30c88ef21663bda477c057039a18d410b802f04fe028c084878f1d221fd408e916e815f01e48c28ef711de0224057808691df00343ff87fd10ea230c4738847201e45fc88b432780ae0034219805f11de3bdc0e68fbd00f60c9c1828f170f1e414486348ef80be0034219861b21ea418c7888123226639f2193c631001a073403d82170f1e1ffc43a88e7064e16ec321478f80ae0224043811d21923a44055848d005e05048654327801a403c31f8f130bda1adc8708f1484e3003431b81771c9e3c0411d84331a9e352c75f8ff500f24624030805d1dee3a440e68fbd0c6a085c8c2829d052a0c14193832504fe3c5c789837b0c32403c46e88e311ca244447988c311de21a43fe869d067e0cf4044865b1e320f3416682dd02463c4478a8e7d0f1e09c41cf518980f200d400680870ffe1ff443a88c311ce211c8078f130c5a123c748917f1dee449e0e6911f8d66085a7face4f1d7e00d4006863702ee142c87484491e0208ec2198edb00be254c55a808709d21ffc3fe8f1710ea230c473884710d6403c8c58f13091e3a4408e8ff51dee186c8314ff58c623ef410b83050d6e0cf48708ff4a1d305dc727800d0c6e08ec2198aaea19b08ec5575097a12e3c520bbcf0d21d605da85dc6350c5a3bdc7898f83838a43a20bbcf0d223e393c006817709ca149427a84f709f213cc2908f171db61864557842b219a3c220bbcf0d223e393c7c18ebf217614ac21a8f09228605da85dcf01224e42ec8bbc0790839449e00686370c6218d43168f171dee01848bb918ca17700d4780800d0c6e3b6c02f912708563c248c4841d0c6a18b477b90bb231b3c543aa86cea24f003404387ff0ffa21d446188e7108e403c8c58f13210f18b420e4f839e1a447c72789531f06421c02d806100be017477b8edb1d2218d410b81112111421e21a8f090072107c0439087224d3e0e0068d4f1a962abc2158f09099e015c80f84090a5e17642eb8573083a0094227858f1f05462e006807b00ea3bdc8bf8e90a313003403d90d91dee42ec78a518380c2460c0e68ef6a30f01e408a811d02463a4473e81a71fe602ac0c18181077e0c8400f848f0542090c06b50878ffe21d44739086a30b07341958fbca307018402f8ef71db646061908fbca2ff186c3f2517d8bde45ce30b863ca2871d5478c513182460212893cf170e923c62886c6332219447e006863721d608ea87fc057039a353c6a5811d02463a4473e8073015643fc017847708e6050489650cb9a9e352c0918e7d226243fa843c00d0c32432a80bd0870ffd404635e90169e1f1fd40438089226a06ac788400d9e1e40440065119810209843fe82b31186215a87ec8490baa21d446d50ab80f242aa872c83f122242863fa808091fb12342ac44e380f2141c20e421b823a0202006c21b1dee43f478b86211e023c3c313800d083e138c037841d07da13940e28f190ea63c5436a871f121223cc42288fca0cf15dc26e49179e2a3c0475f82ff09be0b7460848fd840a0804032883d8516445a271c21b1dee3c04006841f1e1e393c030883d003601e476d830d21fa3c5c310911f1e1a13a421484e321423c2478a8ebf0c06135c204483d9c9e086c77b8f011e1e189c006841f1a9e352c20e84e507da165488c8f1509c63c5c80484fd0e663c342148f090c061bbc75f82ff05ba2b9a377c0570812101c26a917489c70184310912684373c04787800d083e01ec8b9821b044e446478a85151d7e0bfc16e91711e2a3c3478484b709c5145603d9166843745cc7868f0f0c4e003420f807b083a13940e68f011a9a393c41e84291e12180c88c8f15122e43f478b86d520ce1a5c24784871d22017408e80810fee1ffc3fe87f5122621d4461891111fa22d4486886b100a145487280ed04fe086c182871f0e3a16ec2b086eea1cb003420f8f0f0c4e01ec20e8595039a353c6a580a3014a450a38ec71d21ca0cfa8a5c5832035419e7878f0122e6393c88c90fd20ce0c1432a9156a0cf3c5c789861d1e2a1b547878f0d001a10a4784860300f6189c20f841d09ca1c7c48688751036419c25284ff08123b6c02b805f2295419e78b8f130c3a3c3c313800d083e01ec20e84e51e2a1b5438f89031222219478684291e12180c2ca90671e1e01ec006841f0c4e10742ca8d4f1a9612242ac833d059a0b7475f84d502b9446688c8f0ea287450c73e506789221504227840720ce40528bdc2ad067d45e61e681b6a2ef0b7481848e9922623a287ed0fd1e1d45d62278558a2e7447c7875031861e40c44335171809a02728b7c0ed22db244440248f1920e23c28b5c2610bea11948a65169a0a60aca89bc1c5226d459e024809ca2c31a74424887511ed2066301881890130a241018843120e20248b180ed014a45828b2c1310131458e08c9161a25639f28aec04d0131440e10b886d8206028240cc4cf22051fee492886d06b5081e40c88f30ff505c620f809c801b3c3c006805b00f601e403780751dee3b6c7278e91038a45743b2874f0eb63c3478b8f15062a188427486d50e3e242448688f310ea21143fd881b040e05bc0b8800501ca020a8aec07b00ea3a440378e4f00f2016c8ae515f8ca2179a8aecef71e023b6c186915b838a0474144808920c2) (q (ReplayFast.packedGroup 6 0xbc30b8305026e0a6e3d4863a852b01343069049080e134c262917482db1acc36540f781160cfc03681cd1db6003486582231e2e186407b8f0d02da18d47de843d042e0c148b3809d0142107413f886d1d7e00c40268047022a139474881391e1239f405283df01da201c406891310ea1f74486829b217d05b604580f71e1a0cfc111806d039a3b6c0318e910c6a10f488140f7801a3b6c07b80631d220cfc0458223039a01b431a82171a9e352c7de831d063e0a541bd8305001e432c78b84e910da107c21c816d1e123afc2f78faf009212cc3fe416d801a1864045841f0872454c78440f7867e022c11181cd00da18d410b8fbd063e0c7418290cb1e2e3b6c274800d0c32352c6a7816d083e10e478483df0bde454475f8049012e03dc748913d05d639f41bd80a5007e09240178639026e0c2a07bc08b067e01b40e68edb001a03dc01781370c721ea644f816e867f3b6c77b87a91d220034033808b067e10e478485ef083e1f6e30d81c5051241623d4c06701160cfc21c8f09001a107c2f7861b20a2437a390c53b06b643a445f46df80ce07148a4909f21450cfe033800d0c36071419f8e91091e3c4c14582030b6b212443a88e711ee156e34e85bd0c750cfe006808b00ce01bc30d81c5101105b60b6808b00de00348b3809d1d7e013478483df0bde109c3904329a17e1f7c40b416d82da022a193c23301390c2e46f88dd122624443ee890300320a6e2e8871e800b43ac7868edb0116003478080051dee071430d830d2146212443a88b511ce40cc31f8f090bd210e482484b30a2e05b627284e9066a3c5a002c00d1e0243ac7868edb0116001430c84e906221f6c193833d10ea0b3440d914902de3afc09b804902be12cc28b88b1116623cc46188e31216400a002c00d1e0218d48758f0d1db6022c0378f17000a1074395850109fa1ccc5908fc515f609fc18580bf022a040c7488f1902da3c4c80788dd122204cc402886a83430294076416d9d223b6c6a78d4b1a9a1a5c14d8487035a156454b855b0342406c2da8b1c817f022c0068a190132458c02680491d223c2475f829d1ff2185c7894005a1d63c3478b800d0c6a0734045806f0c6e10e47848005012a02447de821706521c9c0818f190e7e3c540b68f13054a403c121824b0492237c55285e70d96244c34188851562037c87380bf1cf905b60e68635011601bc88f4005801a022c21c8f091e0218d40378d4f1a963c6439f8f1502da455c7e28093000a185c78987a905360a7414b840d09161cf40d686df06f60f640db400584fe43ac78684b7001a17bc1ef8edb2066237c46e88e3000a244c48888f3110a201445890e707d2145c001803f08ae05a473e80f320ed05b600685ef060a190c002d0eb1e1a12dc76d88df11ba238c489891111e6221440a88691162439c19f851b000a0f342d090f302d914660218518a1d743ac006808b21ea3c5c30c90dd1db63c047878ef7011643d478b8311001a186486e863f220b2374488890321aa43fe8a18f14a1eb10f427b8334a1e7067c0df50ed8c1244127c5c3bf1f152096412835b21d3233443850c7827a431a86ec08b001a17b42f78f1520963c22865c06d04461e3a863c32b0309424e18e837aa0af0714807828b20ad41f62278480a0a3071414590588887013422190c29ff3010c8198fa70a313c3e4338e4fa0aa18fa44fc5c311b90bae17587fd02b212cc09b914e90d703b40528e7c8ffb0bac0b1478f839a443238ec919113d14661ef85ef21b90fbe26a9092864f186419343ed87be0fba138c1c50409081e0e2861b2229045e08b808482ef01dc0e6832b20f9022e72781770116081c138432791ce24348014271801a10cc88e4207840e393c0bb808b001a18dc11a83271db6141c0068f170c3210cc13888750ffe022408a811d1d22069c78c83db036d09c600688e704e10c9e006843300be0fb40448ff5010e0c9c75f43ed801a10cc82842079c9e05dc04584e5001a10cc31b8d4d1e0208ec1038edb0a0e3c5c38e91571dee01841f68867109221d428c471d801a139478082071db6141c78b86190866142c31b8d4d060a05f43ed833f0ede0f3428c88750ffe022408a87d1037d146630c87db116a239c48685170a32403c2ae871c840f0034219805f040e3bdc0e2861b07da43d483182051e2220fc89a90f2840f017c272800d086607347de8305015e3afc1038089010e0c9e87f80391e11081e182800d09ca10cc6a687ff0ffa21d446188b511ce243443585170a32403c2ae871d0e663c5a057c05f1fea081c8a4408b801a393c0bb8433015e022c8c183271db620f477b861b0f1e212441f88751222239c3fa8ff51d7e04f4819863f1e1217b478a82f31ff120f60e69180864f460c0068433064e3bdc30d878f109220fc43a891111ce3c3a3c7c00d0c360714101917f10790c9e0e68fbd06463c5c2748ab4811702bc0068e4f02ee10cc2858637046a01ec31a841d08920c9c76d83210f1e21d43ff8ff11d7e00d48c3808a9feb00d4043478f9fea0032193c07b039a0034219805f064e3afc3c790518ffe21d47fac8e721da3c5c30c82718c7e17b4138432780be00342198035010e1ffc43a88b521da3c5c274915904e33c543ab8f18815f003472781770866142c31b8f01047643a4224827100ae0c9c76d8079027a) (ReplayFast.packedGroup 6 0x244433145d591b617523eec8d90ba91f6646b85d48f6323542ea453b918214ea3d7c8bb0a751eae45e853a8f5322dc29d4799917e14ea3cac8b90a751136447844c86b721c41ad479390de0d6a15ec85905791e4642d82bc8483212c12040198fc60062371c7e10031198e3ec80188ba31f9c00c45bd80f242b22dac1cd211d146e0e590948a071df483941d78bee075a27ec77b1f8d138e3bc9022828f064c0a344cb8efa1b8a126c1cf049913163bd87aa867f1dec3d743298ef61ec210bc1cd042d07de0e581f683eb072c0fa41f1839607c20f9c1cb03e508560e68214864f1dfc331431d8ef21e52175c7790f250b2e3bc87908537074416541ef839607ba0d6c19103590a5e3bc8798852b0e447c042058b3640420c1c63109c503de03b901281c31dec07040eb80f63f1205fc57b1f2900361b78369065d001600680bf000a03ac31a84e31e2e1864045806b083a13e478684e501ee3c2421390331ff2238c75f88f3009222c4102851681ef02fc002863509c6022c035841d0a0613e4079800d0c6e352c6a782950ed903ae0068ef70c3602fc002808b01ee13e427f85031e1a060c78080eb1d220a5c7848427155e3fe41a88ebf0092426214bc48f1a9e352c2448559011602fc0068637009a1b2c3048475080d03ae05f806501d6003430d81c5051243e20c1c00509f23c340068ef70c36022c035863706720c9c02680491e123afc0b5c4271ff103de0068ef70c36071405f808b000a01ac20e862d1e2603dc78690dd02d642d4182828b219e08020b5c08b000a01ac20e800d0c363a4403290cf217503de05f808b000a01ac20e862d1e26175c19a8f17001a3bdc30d80f7084e3c240268407089e05ac748849100ca0a4c2ce81831e0216d4433427d8b7a1a720c1c06b03060d2c04e416b81160014035841d0bae0134203844f209215dc2f08d4b1a9e12342ac814502d503de05f808b000a01ac20e862d1e26003430d80f71d2205de032905681ef02fc045800500d610743168f13066a3c5c006861b038a123407580f71e020c3c31f88dd122220fc145820081ef01ac85a834b155d03ae6a5808b001a353c2f685ef1e2a0a5478440bf81160014035800d083e10e478480bf1dee05dc024840d01d6431c78b861904f903ce111883c81d7022c002806b02ee012405f8ef7039a04f401780a301ee003421c8f090bde107c2069089218e06140cf81071e2e0c8474886191e0218fc46e88e3122223cc402886901e645ec0754177811610f478680bf1dee18d407b800d08723c2420f8ebf097214644428913115e145c27282971e1a3c2475f84b9000a022c00686190c2e3c5c78990cb02ee0cac35e89170dae1cf214bcff9001902fe20f808b08723c24006861b01ee17bc00280bf0092058c13ecfdd040b12cc81641638c3607147278204817f107c006808b08723c2430d843d017e3c3207bc0f71dee0014045830522ae10f420f80951e3201ac7e28635039a10e47848f0d1a9600346a7840d030a060c09e8143211e3afc25c85191ff2221430b89131e2622bc14b851b06f616841ec81c081ef022c21c8f09087a3c3420f840d001a186c182808b000a01ac0c2813d017f3fe475f400581160cfc76d800d000a018c748848f1e26185c05f80f71e1a437487a8f17220a18ea07bc0bf1db600140318e91067e18d4045806d02c610742ca80f7039a352c6a7850b05363c24026829501320c7407c812d005e09f489d429b9db60014045833f00c63a4431a816300da10742ca848f1e2602fc006850b0c2e07342138afb1ff21ccc75f8509009212b40b5c09901f200ba05fcedb000a0cfc31a808b00da058c20e800d01ee3c040318e91060a0c447e28f17020613dc7868099017e01342138f0882c705ac00680f71e02022c76d8005087a3c3421c8f09083e018c748848f1e263f7c7d8900f1d7e12cc471804911e621a419e82cd02c505ae0068edb000a022c21c8f090bde03dc780843d1e1a107c188816b1e2e3ebc25b9096800b03dc780808b067e01b476d800d000a18d420f841d09ca0bac78690dd21ea3c5c30c831105363c248258f150daa132c38f429b801a03dc780808b05d63c3487a8f171db60c4430c90dd067e18d40368005083e107427283df098a012414d8e91225639f401f84cb0e3e43542e88f1509a213f4194816e89fb436c76d44cb921223cc471863a85370cfc04580f7000a107c03682eb1e1a01240068f0121ea3c5c76d83110c3218d420e84f321ba16542728d4b1a9e12242ac84cb21b60a6a262c00d01ee3c0404582eb1e1a43d478b8edb0622186419f863500da001420f841d09ca3afc09c816f103621d4486871f0daa43fa175c33f0c6a022c03680f7000a107c20e8595001a18dc6a58d4f0a16109c784804d052a0264175831d02661db413ece7d0b2a352c6a784fd0dde1824788826104ee1ccc560427784ee0d8413e431d9e2a3c0400686371d7e0bfc16e8ae70e661db2175c2eb067e022c03680f7000a107c00684271e12353c6a58635083a165414a8f151e023b6c31b830506223f1478b84fd063a3afc377860902d90c76285814909760b7417f8aef09ba1acc185c54109210bae19f808b00da03dc002841f001a109c784804d1a9e352c31a841d0b2a0a5478a85ed013213940e68edb091e040c07c8f131f8a)))) (q (q (ReplayFast.packedGroup 6 0x10b47b2860311f2412478cc57720f93c3e7a780450bfa081c08a8f5f026204cc7578f591d12108412e845f014a3c3a478c1331d11169602285fd0ab60b642d1c88d0fd207622adc4b907d9081e7af8207006201340258049008e3d3c78e8ed71d1212e412e90732129081e1038f5f0ab63abc03585a31e5a40f420f8439087e3d3c7b28f590bde186c31e88bd11be3a247df80ab2036146478e8ed703963df22d1c06b01320734035841f087210fc7a78f651eb2190446f8fbf0a3222cc76b90811d11156e103806b1ebe038c81e841f087210fc7a78f650bde404c796864111be3efc7f085191dae04f404b821f2005127603282890c3644da1e8c0a51d11081e78c8e89008e01bc1038f65087e0262103cf5f1e323a24023820700de127430d8f2d0c2e156c79b86371d5e3d6409086d10eda1f4c3e887c50f721b9450b8a21144628941e783d10b4616943c68f9b0f49156e1118096893b01bc77882071d5e018c806855b1e5a18d47e3841f087203c47a78f590bde18e409088e10fc23b6c24e455b89ca01bc75782892026080c843884310fe3d9c47888dd0ab5404e20f9024a01b081c7578fc71eb204842068a1e9f8f01bc78c90131d11081e78c8e89008e01a410380969f87107c0348439087e3d3c7b2900d1eb1081e78c8e891de23d7c1038f1d203a425c7968223044e3d940e6841f015601a402384391e9e406c30b8f671f8e0a747e15097883e081c78e8439087e3d3c7b2861b2035415e2f8863ca03b3c6474480692027011c04c448d8516404a103c0ab00d2389c7118229043e08b479b8f2d1eca019c30d820710fe23748198f4f0c223fb421c9049091212347f1857722813c667788f5f1e323abc82b8069203a45747a7501d814201a40599073212e097478e8229043e08b480e8f36a12f0264562804b04ed4076796901d1ec942562fe903f1f6e0fb2839c4211eb1415e059905720e610e47a78f5908fe117c51d5057a0ae41ce0938f58a0af107c77890571e5a41cc79b8229045e3c747b2908f807a09742f8861b2113209c83bcfe111be18f2839c339061a0ccc50a50578166087c82b50598c521814892821703ea3e2c0f94f19a0b2046478c50718c2207d278cc0b308723d3c7ac847f1e31416608c80b300de026402590579e3a09dc12e8a0ea0a30aa4507503186d209e2817c61103e5409621c9004a0471654835502190323d3a5d7c33906660c345d7501d80ce0c3448b501b808a17c431e88df1f7e3f84822903f08ae093c8605013891e3d9a806c61b202640340968096a027011c806c8bd1d1140167a78d4d1d5d400e78e8ff9808a0fb40ec84b3221d353630d8d4c9feb107c21888811ec912160308ff488ff11fc2a0848487d7010c1f54ff38c6a040c10b4fdf8d161b2a7e3c29d1f8b18bc7eb4813853a204a45ec8bd11653f0e0178113058a3ef61e083308cbf1bd42f340ad84d6197c0564fb1876e0f727d7c5ab0f2a231a7cec9270f493e5612585e69f030a941b78249005e051c7b6c5470a9e1242078c5b50cc103be078800b01dd3c6622f8a1a9e2f135c20546618b3a06b2126c661015b02b41264f159166117c45f4f138e0e1362788c5f5014a00fc1308f0f81863f0c8224f0d8c36223a784c19f1e0316840dd4efd89b2057a77bc45d20710fae25c83ea9dbf113c23d4edb8b4206e275fc57505953a4640f85ae9cfb019c1034e4f8f5220726a7c50d156935362f7863d11ba21fc45c4d4b862213a458049259f7e246646f8640922f17bc0b14913889e40aa488ceff0e7e3bf2487c155028d24362f6863e916700fc459490b8bf20fb2484c87f04e1241e2678408920716741e081ac8dc71b8c07648f9809a180c203488f8512223a47bd00503fd23ce43f81fe91cf073401748db897a30b246cc5bb20891b8e85786e28c87136c2a7847c8c83190c2dd864091af135c7bf48d580de2202466c59f0359232e186830f1dbd230e2e888469183117c82248bf910e1f8424d48bd9f4e22d245dc8b50bde010c46f8fbf07d922e6032917e916f186c10148b58bde18f2459c45f207122c63b886d70edd22be2f68642913f182420348978ca21d343ac84cb0bcd224e1df832e91231b5431d90710de5223e07690b10405204e31782168033204c00c48858c6a1072440c6270839039e073901c90eb158c812487180e242d2437c61b216521ae30d905090d3186c82b48618c363c3a42fc44122e1216e030903082a301c40a8485980e23fca425c77f1ed9212603b90c6907f01748bf483180c21f92413c1c32019206e3ba90208a671de4817446f8a6611ba40bc5771f3906660c68198834b063c0d2478d8eea1e320eac1c303a907660e181d8833706340cd419d831a06720cbc18d032d0fa61ef83e887d70f7c1f543f187be0fc20d1c18f034507fe0e281fe840707141014201838a08023d0c7770f411e9e3bb87a68f471ddc3d147898eea1e223c5c7750f151e963bb87a48a33109c28c4815910220c2407c881104d1e664668798901b2334465424190ea09023ffc8750ffd174646185d09017230c45948099186202a403c8f91125201647c880e9003243c42f479592321e523c9c9190f251ff648c88908f5324943d447e7924a21823c8c8f30f211f8e4798908889b241c22647e1920e225a15ec91305791f7e48988008cc7) (ReplayFast.packedGroup 6 0x2ac8a340ef9ece000c7ac80750c4e04fc7378e271c4603bc76b803501021fd43fc887f0b8621541678f2d09aa107c7fa842f084a13947af8f4f215613cc3018ef1091a04e40b784c9060a10247eb805300b209fc7448f1d109b097415944d59ece04fc73780ef1dae00d404087f510fe0b3c79687f90fc21fdc7f080031eb201d47138e2309123d3c82d8e8909a63c7402888fc89a704fc73780350bfa076423b82df1e6e1d6c7b444898ff21f843fb8fe11eb201d47138e230c0610dc44084890936115c80a8fe308863f1c78e805309a63a247b485fb03dd03be0018f5900ea04fc7378e271c4621340778031006e00e40198f1d1e9e3a24302843708123f8c44084d508e63f1a426c13f1cde10bc21290211ebd03be7b380031eb201d409f8e6f010a1fdc3fa87f91f7e21fc42a87e1059e3cb40e6884d1d1202ac02780ef005e04f4778484d909a015402b8f1d21463d3a426c84d093523f61109058909b115c22f8f4f0b7f180c22140ef82ca3d9c1678f2d039a000c7ac80750c4e02ac02780ef1fae085c0178221058a0894198835d06d209d424d845701bd123624488fc859f187c7c140ef809e000c13f82b3049e04bc84840039ece04fc7378eaf00ba0a3408e80031e6e0b3c246887f22da03bc7968629044a03b405180a51d1201ec8ab8217063e0a9412185bf009e037c22b8f59212e1a86042869f89361f843fc45bf9d5e000c79b813f1cde3d9c246887f01de3cb4112916d00ba047414680ed014a3a248ab831f060a18a403d821701ee3bc40e685c3059e3b5c09c80810fee3efc0b784e51102107c21b843b1f023d3c7af80510ab617f478e448d80063cdc167813f1cde047402e90a0859f04fc7378031006e00d478e8ed7057b08ac302801185de07d2001c13f1cde04747b38011000600e401a8f4f1dae20647af82bd0fea02242178f58857b04fc737811d051a01748b740ef8c3e20c2009c2db216100467b38e251c420a3409f8e6f023a123402e90b50fee1fd47f387f910aa45b407780ed002600440538fe105660ad434f8381079e162c3d18927125621343c9882f04ca0b3c0d181d9060e16fc15e469f8d3e1714350448d827e39bc08e8f67051a017401980a5091a42d609f80811cdd42ce2fe9044a16317ec0ec50ad85b22e8a851c5fd118111462288326a13f0afc1984ff79fee0cf284bc13f1cde107c212842f1e9e3d7c0298603081201ec2908880a0e702148308202a0b704fc737812308be126a478c0a5052603b2246d16f0fe9110e21b8406840f18d410b417180da44f209fc171027e01bc21e912a827f123409f8f3704463cb42218ef100ce08bc7b2861b04523c74744803d04ba209c419887f0fca081a246cf5902e201bc2468839887a0272246ce89009a012c7a78f1d04ee097441c444782620282221ce8902e212342218f4f11e2107c2238f591eca3c3e0938f1491e33a240b8848d08863d3c861804b1e3a09dc12e8f591073117c23f8b84891b04fc79b8229045e088c78e8f651e5a17c412e81ef106620dc43f885511723abc7ac8127091a0aca2e3cfa9208913d6034812d013107be01e825d207d04fe09f81ef1ec911de02182d903b10f46033830d04e104fe09f8f2d02e2186c21e84770c76237443f88b907a23abc033848f1de23d9c27c828b04020c14438447782e217bc2f68f4f20963da21e8c61b1172081e101848d1d5d04fe0b8843d1e1e087c78e813f05b23b5c0b882db1ed2412c7a7806d228a07bc7b28f590846190446f8fbf116623c209fc1ef1eca3c3c10f8f1d027e05c41038f4f07a23b5c267815c87a305c4787821f1e3a07bc7b282071e9e412c7b484f50be2070c0368e271c46010481a883310723f8448088df0c76171c2e486170de63d9c25990bd210e123c20284f309f23abc2438ef100c6156409c866308ee0f42787c13f00da459c76b8f0f05ba0b647b48f1d00963f0e30781f49e1f01b40f78f65013a13d6026804b1e9e081c78e41ef82e21d7c7b5413f82e204fc0f787591ec907be0b8813f20963d3c1668339040e07bc78e42078bde01140ec8fe111be19042118f58827f0b34036833902e23da41038f1d05fe17ec78782271eca3f0c31a888509e613d427c8f59027e3d3c0228423204b0764801cfe50c8104fe036817105fe451408a80491ed23c742fd82cd1c4e388c267901f089e156423b8e8902b600f412e813f03b20bec41b835d10aa0cc4159827f1fad3f0e21e81709e1f05c421e9166840f0ce40b881ef843e012c036843d0c6a455c8618217057e0efc19841719c4e388c7878f1d009601bc80190251f863cb48ab81710c6a085c7c581f30c1e1db480181711f863cb41a2915682e33f0c79690251eca05c4801806f1e1e3c740258207022a07bc0fa824f0bae085c13f90058566416c3204fc3a0e610e48128f6502e2400c7e19004a10314f4284507380de400c7878f1d0096027281ec3991f2d4096801806f1e1e3c74025843f013905c6801806f1e1e3c740258170a0073c3c78e8f5f045a3d94801842d1eb1400e1038f0f1e3a08b47b2821f1e5a190446e887f1172400a80ec06d0139404e3838502a01b18140f9500382623aba7bec8e50c813c3e78781d3040e3d7c0998e8904ee09747be809515493df6744825d03a609dc7be4fc7894a44b27becf59158a)) (q (ReplayFast.packedGroup 6 0xa340478113197945868e18d5d195200c40eb88371076200c8629161009a31c40918de108c2030c0058080a2c332a42ab85450906370c89fc465158d0fc61b1837504f2155c0c98545032a3fb424183f11b8644fc65448ed8c52085a1f8c5450aae06540c98fed0906239c025803106c60dd413c865b07e223b46219161040e3232476c26123a611942fa916b17b623b4145888b208a476c62a84251ae5476e10b86290d95474e13091cd040e35ba8e6c28b16f90fc602a804b032a064c7f6803103c2473413083f118ba048c8e98d6f20a70a2c30f80610566414c10151d3832a064c7f682211b76185c8e781ab202e3a228e7c4311b652d3627b833087e3098423285f522d62f6c5a68be711da0a2c445904507e2053c6788c4b044210ac68151cd8cb6012c0ca81931fda00c464a8c4322c232341108ca10856185c0d58c9911be3efc77b51618516187c03091610405239e8eb88e6a393021480b88b491cf47241b1837504f2064c1b58195239e473447382a0a39b470c0c98195238a47348e98e190516239c6bf51d3a38a474c0c9819508c2378414588e71ae547368e28193032a32a414588e71919470e8e691c31949473612e82611ab1472e8e5828d0512360a8e5c5570a9a15142a98cc119b70a2c66d51c9a3ae0dac1b1837504f24724247829f2396064c0ca91db239a00ba8eecd6f0512331a8edcc8d19023224144825f238947368e5826106c60dd413c91cb239226cc2ed85570a8a12048e991cd23a1475e0c9819523ad47668308084a3af072c01751d5874e0f4a8e9c193032a273401751d1a3a2118422e8c94a3a332642328db2a3970d8c1ba82792392064c0ca8ca5005e072c2ed8d5904ba26cc8e591cd1b7d473e2ab8545090147362ab8545239a120420351cd887210dc11a51cb86c60dd413c81cb1ab2329412e85570a8a0f9424191c7139947260c9819511cd471e22f8ddca38b064c0ca89c5005d470e12f8c888a6715e41cd8532a38303040cd46778cee1a0c2f351bf8c12181c26c51bd8ac23e4c3c551bb8b321ccc0be8508a3730e8c18b83d310f7218c43d51b7839e073414f51b582ae1c1c26f51b382ea05ec01751b18b061ddc0c685630f2946be12482a4a35b1a0433a85e6a357158c05c51a98ac602e47dc85aaa34f158c05c91a59f7216b28d1c54f0a9214228d0c1a5105320a42d540b9871a02e40cd519f84120a8a8cec60f03ed0a9e3958597067d0a8e15383690545466e08186b3054946663dc872b09f908163958204a32f01d420e481b8abe169c40d51958f7e46463589190a327082400682a0a3230f1c19451838aea460a8c7c3971f8146360c18885065d462e1da858b0f49462622a80b0a30f182c0f95115829244528c0c38d033a1bb440789212301460e3e78fc085c309441704fd981c63f620f8c60b03e130ce3bb877518654606336856b0f1945fe2b5881a9f4b1bb47d2517b8f721ac480551718d66040c248516f8f8e458e380831ca2bb1a5c3d240f988aa03e405847dd8422422a2e8c5d10fb9456634286790bcd454e1d487a2a2a30e2c3768788a21b0e74886514f819e0324017514788961ea28a2c2bf05f9450e2a48480a2831824204513b89ba153c24051378aea0c727d2c38b1f4a1e2289ac863105944362ba910ca267248c3d248a3901e228a886c7cb221944b61c8856f223f19943c5511d83b60bea88bc4170bcd445637282fca21f052417f510d8d123f022d3c91f101a169a882c68b01a609e23fec7fd08d5440e1d983b516e143fe1da87a31ee6069287cc0b30cca09e27d2cfa505c943de1b78274a1e71e6449550eb87720a92874c7190f45437e16a8264a1b7436c233419d870e1594060814f0339437607f82a4a1b7201c41148a9915224aa86ac91d100e11aa863c057113d42fe0b2870f066142f6104829ea17718140f850b58bfa07ba858c605009607ca46ac43f11a93fde00982db1fed086e02e821aa12f11dc41a8088a0ef01140098fb721cd1bbe30186eea0b70504017505982520222390c4a30e4140860f7812320bd04fe01b812320be3d7a001c13f091e000a7fcc591067d3fd6472863c921712f4485481380e6204a7c1c2cd03b13e0603c817e9ed700d4214855a9ed301440f940e78fea170c43f87f7038a0f4418681390b9207fc07390f69ecf0b640ea4e258c223892757c5fb05be3aba15ec05505793d962fe8ff88db71b6c14d4f4f80ee0c848924eaf83b220ec86280809cdf015430782f703e9241e45384ec91fb10d4483413f827e39bc757811d1e9e23f479b813f011239ba7afc5f103dd3d66308805908153d3e0018f650d863daa79bd0c51ef93cb643c83d29e3b21541594ef18be2185c83b81ee822f00cc02e81169daf0184167421d843a20f2744c1230111389e27c84351109389602c840891fb04fc7128e6e8007000c7b2813f1cde23f4712c4311eb1388622b904491fb3d9c0018f651eb204fc737812911af022486288e5201d135647290c50111134e1778158800704fc737800302523d62264c5fd0ab5122602b88d681df11ac055c8070f55000e001813f1cde389c71180751eb203bc000805f00c23bc479690ab1ebe10bc04487f70ff212247df8fe10fc23d3c0558f1d11fa014482d8e8881573d6409f8e6f21563d7c21781cd00ea428c2698e891dae) (q (ReplayFast.packedGroup 6 0x3d7c41b883b10aa4314159828b1ae6389c7888d26827f3c3c0f782f723b6064c0ca8e191baa04fc6a88fed1b6e2f6c459413f827e3bc402e8df9091e333a70cc1ef05ee3c3c8ed8637032247848ef86cf1c3235740028617117a351c21a85b703760f6c8664e1983de3c3c17b91db23be2f548f08193032a3fb478a8dc3201e00cc46f88e51f7e43147888e1923c53c560198f1511be23947df90c511663c4470c8d269e2b45f478a8de0a3bf2f548f080330326065432e86c10c5a477c3fb90c51f7e23946b381cb0c163fb48f285e71b9e22cc45a890b0c32379436b8de8a3cb064c0ca81cb1fda00bc02a8cfd116633e28f1c193032a345c6938fed1166348a8efc033022e021402f8e1923bd478609f8ef100ba017c70c8d3523bf123c65c51db97aa32748ed8c89006e3cdc042805f23bd476e0c981950396182c7f6802f192a00c402a8c8323b63c448efce19190d476e3fb90c51f7e2394485917d116a32b465486190c3619746588c8d0dae4192787d1db18ba310c7878c60a3b7310c0f78193032a3fb46288ef118e2474e3608c7c85ef064c0ca82f723a6310c62e8fed18a2400c7af51d38c8223948629118a3a3015c84c51cd9e6e3a2217bc5ef0326473431f816b11be23947df8fe1218a44646218c4b007e42d41f690e718a212cc63a805505ee05828e6c9190c36064c0ca8fbf1fc2146432088e5218a44646218c55189642d40e68c5100aa00ba88cc0891d1244628e3c65d20c9470e30c863e9c33064c0c884f90301277e18789de8bbb177434a4bdb911a1ffc74448e7861e2e7a1f8c12708be291a0f7c1ef11ce2f6c636804b06c60dd413c83f11b7e32948e18ddd0a8a155c241845f158d2f6e0f788e707e236fc652803123a6356402a8bdb1c0e10ac8e3848f1c32185c45e8ddca38f07bc47383f11b7e00c465291d31ab201545ed8e070856335c08b87f71f7e22cc6ee4bdb9b7e47446df8d0717b61fdc7df890b1c3a1d646838dbf1bea471c1f54bdb82462f6c78891cd1be9474e85a883b218a3a248e8c4251bb90fc6652803100b2013402b91c31ab231b4683812307e22f6c6fa8f111a6202040308e271afd47368558d309e23017c0404bdb9d1210bc6ee43f1994a1fdc7f0903f1ebe3d9c2fd8e071b421d6c70e41ef91ce0d8c1ba827903de3c441b1837504f2239c0f78bdb07e14586052811901852f6e130836306ea09e42ab854509022f6c6304f1187e2155c2a2804d090601341308f1087e3155c2a28c43009a012c24191c31e2107be0f788e70062064c0ca8c9902520fc47f68c9523a217d421288bf20890fc60f78c99025201f41f888e7006206448e18c890bee458441b8855056e0f342478135036d45868e1903f191144660948c9883df07bc1f888e70062446423091d11bb2016489fc0051ebe20ec862848f0436332a88cc5570a8a1204091826100fa0fc41b1837504f2291c42bc48f026907be1f888e710ae17dc0f7883b218a20dc401812304c200c4040800b00ba030c230848f1995215e1f8826106c60dd413c8557032615140ca88571fda120c788d1d1158d215e3618d668da7119478843f186ea0fc413f88e700620d8c13c86d310ae44fc88c825f0bee40fc41b88eb22c231c40268dc2a2c344642fb825f0cb619cc8e6804d23a144fe1b1837504f209fc42b85570a8a0f94241913f22c24736621812718c145860258c89024e001289fc5f50062097c81f883711d6458489f8ca8a2c317d41f2865b23a5215e018885722c2310c026804b192a470c64485f5056640fc8b5cfe110a5458613082b310a623a47f0916b03ae446688c8059009a314288ccc5d0096351a42bc5570a8a32a46388261009a120c6e18465170a023c52346d387e209fc473803110ae470c36985f7207e20dc42a8bd50565215e1f888e710ae2f5609481231931215e0ca81931fda09fc018885722c244645ea50a9864242a28b0c19503263fb48b0808490af06540c98fed10ae02248b0c7f70ff23efc42a82b304c232542fa91d12089215e005885717a93b5e6e184251bc12f5664a84251931215e13082b310a61f7c8e880c28da700c48e18c8902460acc42988570fbe4314040800b0186118400243f187e22f54369836306ea09e476b51498b0a468276bd1c30aae1514240800517b711845634bd58bee1b4c5ed836306ea09e447383f122c2196c8e181d7106e23ac339846118c21b4c1b1837504f2239c1f891610cb6470c2fb81d7106e23ac339846110aa048c159828b1ae647448e188e706c60dd413c80570c6a085c67e836306e21b2c11289c79b2a0be4425c2d9157d1b4e5ed836306ea09e447383f122c2470c2a2854d0aae154c42580311912310c2fb903f106621fc8e686d31dae3232369c65b191217dc018903f106e23ac3398fe111be20cc2e19149194218a41128fd723a2324464481c300420d8c1b880570c06320c17c85e705b21b4c4e38bd511a2187434d8cb10e6e2fb28a4c6170c7a107c2158433192a327402b8e27110a03ac6418c8709ca0c1402f9148a39b0d8c1ba8279239a476c6464bdb86c60dd413c88e707e245848e18bdb191217dc026865b0062477c81f4bdb8a8a155c473804d09060d8c1ba827907e2458432d91c317b617dc0eb91df906e23ac8e9d1d10ce52f6e02681950322351c2328bdb170a) (ReplayFast.packedGroup 6 0x12760908191085a127464e83cd0a3a06ea51dcc950d7e108c6504a3594c628ac0608a44944f024c0488a271476030451a4a4384ba351a51fc0af1467064c0ca8a32827f02bc0c98195027e28ce0e589c7809600ba09fc13f1ae63264057837506c60dac139800504ba04c414f8ccb05122df404791c4827f32644848ccb023204fa484c37506d606540c8811307d7123c150427d832606544d9802e84a71b046f6413f9ae63264057837503260d8c1b58195053e332c144893b005e012c139800504ba28f207bc2db16fd031e3ef80c2815f04fc0f7837503260d8c0ca827d039a00bc01880f7194231a46ec8bd504a618247f6805704e63554681825d018e0fac4848df122321fdc3fc8fe110aa3d9c1598d9d04fe03ac1828321064634b470984e9015d242621a8ac487d7115c0ca8193039a00bc02b8d031fda35541b18371083e10bc2498885080637c4266851d1c1e0c0416f8be8818f32840ca81931fda355412e81cd005e015c6818bd51bb200c41f5842f1be2389c696805f1e223abc3fb8e0f0fbe3f8426680c703aa053c56443eb994206540c98fed1aaa09740e6802f00ae340c5ea8dd9006206441f58d2d22321fdc7f08f6721523672129c13f01ee31a46dd8ca11bb2117c2128bd504a503de0f786bf01ed212e0e68cce8d43194c44043eb80be1a8207bc0f707d6212c3af883d18ca31842108c5c909703dc1f58c7d1b9e10946f6483d907a36dc2128dd4907b10a42178db287d703dc0ca819304fa073401781ef107a10ec42586c5196a380488c87f717b63efc6f68dcf1ace117c02a83eb1a25212e48481ee907b07bc4848bd50a9a155c248827d0caa212a34fc58b21fd094e34f911881ef07bc0ca819304fa0734017855706ea0d8c2a68fed086e015c1398885092224245ea80f704a620f44e38ac504ba001474487f90fc229f4060849a938f0d8c1b882f91912320c64882d915d5212e1038103147120f62a68553044a20f43a7850884a706540c981cd005e015c21b8fed0a9a0dac80487b30eca0644071863503160d8c1b882f914823f5c0818a331456291452b8a6714b60e2415d8777076a162c0d2882b0f2609441298c8881ef07bc13e836306ea06540c98fed04e624245ea81cd005e015c01880f719323224641842f193a42ac643805f1d5e1d6465640f78a9a155c21b8491110a06540c981cd005e015c7f6803106c60dc4425800519fa097451f80f7138d28fe51f854d0aa6349c284805f1d5e1d046f24a3fa156349c02f8eaf0eb23792425c1950326073401780571fda0d8c1b8842f147e03ac103822505f229046a88d011b3209744254a4186d60dc480490ab066128fe08181950326073401780571fda28fc12e8d510ebe359a51fc6c5146a0d8c1b58371044a082417c83dd148228fc521833b1b5d24263628c7c84fb0dd40c9836b032a3c3c4848c4318c231540938c011aba0a84638828b0c3e342c7f68c51007a0974159885310a23f847f3827d207d342e62a8c611886155c1b5854506e211f462e842108be319480490ab18f20cdc626831517ed300678781ef0d7e242462a8c431e1e0dd40c9836306d606541508c71051630047f6843704e6314412e8bd89803318462185570a8a11f462e845f172a195c6004ccf8bfe0dc42a9865d0bce1d6c3a784ca92132f5478781ef121232340308d0b1a36333c04287f510fe0b3c35f8ca89a37342c4848c8d00c22f540c981951fda357437d8ca9010a41841674d0b9212323464c8bd5032606542128c951fda357437d8d8d195124265ea8f0f032606540198d0b1b863fb44848d731a7e10bc6bb8819215633c468d805f1d5e1d646c3490997aa342c7878d5d006601847158de1085e37e480490ab010238bc69a87f50c420c544844d5d9aba3c3a715c03317aa36326e1c03317aa357476b8d8d1b8521364268d469b8735cc2128d6e9b1b018487282ce9abb1afc0f74d0b97aa3c3c0f78d8d0d7e00cc0c981951aba072c01780551e2a018404287f70fea3efc43f82cf1bc2370c685845f12160fac71587591bf13c566b98d6f08be1a7c0444d5d806635746b98d6f1a7e42d47db90a29abb00cc03080850fee1fd47f0887f059e357485a8dc29b1b2f5478781ef06ea064c1b181951fda10dc13986bf1e2a01846c64f159e2a36363628d8c9e2b00cc04287f510fe06540c98fed059e357412e9021170617ec118875b1c553c3e09f837503260d8c0ca8ca118d237646bd81231e1e382c78a8dbb1fda09cc6aa823504ba215c51a4f159e1e382c03081230066117c21280850fee1fd47df887f208a16ec15bc831056d3c3e03081230066064c0ca828b059e210c4238855218a0acc042825d084a35547f68dba9c3342a46964ccf806600e464a4bdb8fee3f8485a8dce8df700dc0198c88856f123c669413f83de0adc32e813f083e0dd40c9836306e2154c0ca82f70c123fb41398bdb18863144630825d007a3d7c2168127106e3194401862d091e421c623813509ee458449b84570bce100c34a86fb09952f6e0ca8193027e0bdc7f682b708623264864913e856f04fc0c98195056e3fb417bc2f70856473a17bcc610846317215bc13f03220bdc6218c5118c209747af842d024e20dc6328855056e0f340dd85b718f90bde219842b08622f546d98dd5193243246f0800504ba))))) (q (q (q (ReplayFast.packedGroup 6 0x24de1ba8363032a011c13a80de91ef039c0f78ca506ea0d8c460c275082921b62fe804520be40fa40cc0e703de32941ba836304ea04bc20ac5570a8a065406e80d700a611ea073c1ef194a064c0ca81cb00a200bc02d80e711ee35fc037807500f231b466b8d31023e10546df8039051235340428e070fea21fc10181ff0c420c34711874f1b41105603c8d3100ea335c0378c6d00b6039c47b8d7f06ea0dac0c88819053e0a245b68b93082a2e5c0b4915a9033335c08f8d3101ce23dc6bf81ef194a014440c8e070c36418c6d08289107e210c4238855218a0acc042824f006a146c1778d06903334c466b8d7f06ea0dac1b8843704560a7c6d0832d05120c345fa40e791ee35fc0f78ca500a2107c460805b126e31b42188425085e21b47038dbf1bea34c403a881921b2335c683811f006a24ec1158f1101ce368249dc60506c60dc43b282fd03e924de03788c091ef01ec460c1ef194a213602891d683df213466b80b300ea07ba426c84d18da02cc03781ee909b02cc426807b01252136059884d0aae15142408431084a381c6df86030886006c0f7484d814a046c02e8d7f109a34c40198117111f1fd41448166909b35fc019805d10da045c3fb87f51f7e223c43f8271060a2132447c5bb0c3618847038e23030610dc4608dbe90db10c42178e07215637d2426c19303223e020b3c1c522da21fc10181ff01d217240b386628f1f162c0d246fb8c6210722a9c2f7239236ca269c56f07221e2a24ecf7707a5081e03d820687e303b450642bd9ebe45ac159425385122df209fc28b22d20b3a00cc093003201d4623403b849e42940fb4019988603b4049805b014a01ec62a8253012601ec03c836b01c60dd414f8c5505120fc401d81c5189a310c052805b00360d8c24e813f0bfe2df4139801903e900ee6268c5506d60dc462c832d061a2e3a00cc2cd0a8a154c3b282bd05e2319462584dd18ea12ec09c803b13b200640a9449d87e2024c03d8c5505120dac0718375053e310c1b1827918da09845be43f1893a0fc4049807b18aa0a2403c8c4d06d6038c1ba829f18860294076805b06c6134c62c822b0e9e0d2c1398c79062a2f5a269c289189a0c3447b449d87e2024c03d8c55051201e4626836b01c60dd414f8c4301da0dc412e8c5104563164196830d026a292a1f8c09300f6315462180a501da016c129cf0d18d104fe127813e842f06440dc413f84ba461c62840ed81da04fc5ea8c4282c3064c01a86fb09a6320a09fc0ed024e048c63040ed812601a40768c81024e332a076c1190242326205ac0450bfa127485a40af814a01944474093812603b412981ee8127155c2a280af016a0734513847d06ea064c1b1819502c2049c10b8227043e09cc017808f012628d41f88423027e283a1f8cdbb1aaa09741f8449d9f6e411210bc0b501da18bc893416181da07bc52d80b501da058440980af039a064c0ca89c7039a289c64a8423190204840c98195005e07345138c950092320c10b878f1962186445d84bd097232b43ae8c9c842f01246418c8906c60dc464882f905b22e8c0488a3682c302bc05a81cd01da07bc1b1836b0322088c24e808f036e1b041ee40ed815e02d40e68a27032603b410b8223043e24dc4268c89194232a464a8c91008a17c4211917d11be3efc7f083ed03b240d425982cd190601240b0484d815e02d40e68a2701da085c10f893706c60dd413985570a8a11f4093821f039a289c2ab81930a9a06540c8802f011e024c51a8491022609fc42683f1084621b249bcc991b6637846ec8005216a185c2f7827d9fc2237c31d421781da155c2a280af016a0734513847d06ea064c1b1819504fa085c64c8dd9040e00bc13f804b04e600147af8b45170a20dc05d8f1c842f02bc05a81cd032606544e380af016a03b413e85570a8a0734513847d06ea0d8c1b58273093a00c4024820704fe0a9410b8127109a040c1f8484d9b76351c426916b1ebd085e6508c950846085a24ec193032a00ba13eca3304fa0734513813f093a108c650886d84ba355224ec1cd144e04fc0c98195005e00c40248217024e097422f8d55117e40e210bcc89194232a464185fd0c2e22ec8be84b911be32747f0843d03b2053c5a340ed815e02d41ba836b044e18a410b80ed054909f664c825d000904fe5218c9481db10fc43640b5816a242405a8131015d02d61b18375147e09cc09f80af03de127405a91cb0d7e03b401e825d10123d7c41b883b1006222c13e88b323b909f60938609009a289c49b827d012a101c22b91610d82339a404ccd3051235ea076cd3f051232f205ac13f093a049c1b58375053e0d8c51f827303de155c2a6893b138a263412e80b51a7e32f4032849101da202442386bf1a7e22e46aa493b827e1274093836b06ea0a7c1b18a3f04e602bc0f78193032a289c49d802f1476298c12e8d4708463552531ca3d011e2df251dc5570a9a275a513c193032a0134017493b827e1274093836b06ea0a7c1b18a3f04e602bc2ab81930a8a065423e893b005d275e35f84909277289c51a808f1725127609f80af03de155c0c9854d032a32346408491093a00bc0268c9514761afc6a68ca0893b07bc2a68557015e04fc1b58375053e32346408121051212442ed89b51276025484389d71476412424e8a5b8d7e328252bc7b50639) (ReplayFast.packedGroup 6 0x104449b854d18aa04bc6a68c46882317bc00d841111be45f431e8c710c32421c27b8c788a9b00ec00c807f01cd132662c801906c60dc4027805118960be4628823b215910467f08fbf0bde00c4027805107da312c628841103b111de895809282c301140b043f192160b7c2d140ed808a17f481f40d9832606544da802e80ff065406b868b01b100ee01d80e70aae153403f809300ea275a03fc07f126e0fc403a80ec87e3039c51d803a853b088447b416f832a064414e8073022505868228fb7207d01fe00d80930076039c2ab854d00fe07e435f849101db04bc484407f81da01fc01d801b01260144027805301ce05841f8812902de1d846f643f181ce00ec00d8093009e014403f80ed02c2014c01883f10ab61b5c04487f71f7e3f8423b8d910992350a23bc01b0126014c028803108ee351c4858d610ea6359a23bc4770026371c3a98dce8daf36dc6a88d990bfa425a23bc5fd08ed170e509814f1411156e00d862701ce0dd41b582251096081c1528ff314190fc603f801b012601440278ced00a633e42fe80310076039c2ab854d01121fdc7df8fe1216640fc22b824f0d7e022c06e42b78ffe02220b7cdb319fa00146ca85a51ba9058600d855706c615341b89009215610ec35f876509220be452080eb020628640948cfd000a37a46938d95022f0b641888c0e81db01fc01d801b0126014402780530062039c2ab854d1ade33c469f85fd1ae604a404487f71f7e3f842ad83ed03b235dc0a7843b0d7e28ac045c12f092101fe01d801b012601440278053011601fc01d801b0126014402780530062109441e8cfd000a42ac3b285fd1a4e3654788883508ed01fe2128cfd00fe109420f888109ca20f40029009215617f46f48d2702721d946ca8477062220cc2e1816e8117006c0498053011604a46d9408b8036024c02880531a8e013c67c803b006220f48558d2300be3abc3ac8dc6807701f4073803b0116107c87682f7011600ec073841f21da36ec2128dd88117022c15b8d7b00c200ec0768dbb0072039c0ca83f1003601d408b816119a602146aa87f70fea09bc7df887f01be1f9422b88d887e3022c01d8193032a0fc46aa81cb00a200ba1f8c03b056e022c6bd806101da36ec01c8117010a1fdc7f08fbf00fa074c2fe8161046a0fb40ec804f1a06053c53842b7811600ec0768dbb032224dc02780511a0635542fe8117212e0adc6ce805f1c310ade045803b01da36ec49b80511aaa17f40278d030072021484b87f71b3a3efc485855b1c1e1d746f8416181da36ec2fe8039032a045c042886d0fee093c7df8e2101bd045e0948dd881db039c0ca805308f2037c83a824f04de355407689371af503b601b811500c202143fb87f51fc221fc81f82cf0b760adc705408b807601f40738195056a03b40188039006e058404540ed856a00ec08b80ed07e220fa076c03b056a045c07683f1926e014c6d940ed856a045c36b8193032a03b47f680051bc235cc2f8855281db35bc1f88061198e047404291cb01d91b5e02d807b1011045e15a81170dae016c404c075101235ca36bc117056a1b5c41fcd7300c2123c404cccb023a476441f46d7822e17bc1f282b507e2472c36b805d01da1f7e08e808481db1fd4862887f11ca22dc07646d7998237842a9c06110d50fc603e89091bc2045430b8d7300c2154a08bc2b50076086c36b8115126e014407383f111be3efc7f0811701ba093c41380048daf123c08e8cca8823053c53e43f1a2fa378215ac12904371354320408b81be09bc045411788ae045c0b0416789aa45f20b0c4791b65045e2f790448077024c03e807b00ea00ec11a813507e103b66bd8d8322fa35ba01dc07d012601ec49d823900ea01e402d80ed026a00ec08b8cd30862332a08bc1170862349c64c8d730066029415a4117994234b46bd8809006602940b3403b80ea01e403d805b007632846968cd31af6202410d403b8036016c03d807900ea045c2ab854d0076124208bcccb1a4e32646b9811700660294447403b804e039c32e860b0c5a179c03a807900f6016c01d8cc11972320430d8033010a1fd4862887f11ca434431e8ce30bda1b5c66f403b80f6016c00d81170fee1fd47df87df10fe22e46468033014a22cc6b780e70c16006c0c8803b0186115c2088fe2822f021408b81609277024c03a807b01da01f449d8809131a01d42088135147126362188d730512332a49dc36b012601d41ba807b053e2a9a47bc0510c1609bc0f94819825a024a3fcc01b008e024a24fc15b06011056099809281cf039c6ee42b58512059e0b390a0843700cc08b80a502ce1fd20f7c289061a086c83081fe81cf0ad40f78ca501ce0dd41b182750266105215acc6d056a206466b805d023e039c6ac803703de329447b8053083e10c42178e071bea180c47e84091a0e13347578e1c856b06540f78ca511ee014c1ba80e706c609d406f84571ab2206466b805d023e00dc61f818b06d602143fb87f50ff23f8443f88550fc2127c49b8d7f053e22e43f282891c0e16ec0ff82b5056610dc0ec82bb07020e8c1288b530ff6158c40e819a926f064c0ca81cd00f600ba47bc0e71ab236fc2fe80450a8a155c23d881919ae07bc652819511ee045449b8c6d084a0174042886d0fee093c7df80df009e341c84b8f6b121636846fa875d1c39)) (q (ReplayFast.packedGroup 6 0x1eca29cc5390f4537a63598fd09bcb1a243e288ba9b7f1a5c6df435986b21e826f0c2bf1f160efc3bf8c949bbb165444244c98d1609da070c0e10d4613226ecc24b19f93756059819a9acf1abc6b34dcf8b3641aa6e3c68709c5370e1c185a29b7f038c8354dbb996a24b2234c49507ce11a26dbcf73034536ce53390bf034536762ce86b31b39368632a86c89b3b04448354d9983a233e2673c243078e1ac42ab8ce70c663e8a6cac6b101c135ce1d48d729b23462c7ec878e9b0f14f48a14d8386ce0be26bfc77f048e0dea6bdc39903d21c1417d4cc78b16331a6bbc6970d9535ce48a89211adf28dc65a4d238e5a348a6b3c59b065135863dc900a820f04340834d5d8caa076c1194d598ade1e2a6aac2b90ff50d661ac828f063135461d881a491df043c4774d4d8ade0e4469a81989a0f042c6834d479e4e3bb41868f329a6b3e8414a4d318d161b1a696c6e50f110fd61fa847e9a4f0fcc23f4107820e00ba691c59b067d346e1b7836106ea338a689cb3502d22a7a685c36f06c20bea683c105005d340e16184ca9a030bec17e805503e533f6229832699f30b040174ced8e0a1da2650c57707e6328426c4809871e15bc4048c9c8e771b9418047378e761cda673c2a119ae0a92671cf991f2a0dea5eec2ad055e2f7266fc0512019335e039912499a7076c11a4ccf88161122665c6530f721b3a47ac2c306f5226644c88f4998f03940d243f987f21c2c3094c9199220c02173c39905cd33060f48276997b00a40c2421580da08520f3c1e704ed0b9e13a82e706f51cde39b85e6995315dc65441878f72061a64cc52b193132e61d18f92996b1fc41e94cb18d621b22656c3c106f532a61f98ede994b05a42c481a29943153c23d4c9f83c608ea64ec56f017132661f984de992b179c6468213065d32461b7827a8dcf1b9c4694c8d8e4e1cc42f34c898d4a321e35585e699070afc7de4c8183b608ea63ec595092131e61cc81e918eb090c13a46a78d4e1ab42f34c718eee452a636c58f1389110e020844283df01840f74c698c3606aa632c385237922f621188bc98c3108c6a64917884e245a62ec61703550fc649b83f08bf717b48e141178bf6045a369c1190da531661cc911c890b10cc2424c55808a42523f2c0650fc91e460e487908483071c120444d87c211325ebc38d17ad299e2c58a6694870ebc5214c518b1e41aa626c58f138d22ee1cd88ba907f0e4441f483d8b3620f2625c57320f9311e02290b29887159c8a8490b8852442a021c043121523f602b88fc946b167451a44158c1a105261fc059205d30061cb918291f308b48584445888a23e2442c07b1109146e02c851a97b70ed47ba89230b16299c0d1870f02ca142235dc3c70d7608347d14bd78ada47025eac56d07a63e448e04b6d8b1624547ba8923034a2d1e146918a94cf0ed43d14a63872215bc40f8f790332445414a4a5b8412422a521c58721d1290639387310ced28fe2c883c3067d28ee2b480b8946f162c7ba892303460c443d145a38ada168a51ac3c5022206b2519c5830b55289e2c085630b55276635887b901c1275e64f8c9d0ab1240e0be8902938f15cc2dc44f189e2068a4e2c4910a8216e24c6c44f0af61a4c240493b8b56242680c87a291b30efc85e48cd8b3e0f2419f48bb8e020baa45bc6af01c1223e1cc90f705f5212e1cc835103b643dc88e483f8ade066a41ec6b90e52131240cc19b1013203c490878a8ff31a4c27147f38d6a179a3d5c5a1037d1b5e3f981a48b4702ec0cd455b8cca1b322abc3c70d621eb22a6c729225113261e4859f01c20cfc354912888eb0f24466447188e211d42ac44b98c0e471a23bc12f21a50d561ab83550f55110e25d82df02a510fe7df8fe11ec9105602b8f16882323542ca843f0c06412447c8577094a45d21f8c603086e110c03d8409110205be2bb844f1f8d058e0358ff0822f0b7c0ec40e7897a0b7c5d2407f861a058a01dc6ff0639006600c80e702de28ea00cc117007601fc6328c6118d210b40b78c4702420064073819507e224dc62a82891a9a22e462e884308f2215406f824f05650fc66328c6118d210b400c801b00a6013c62e84491896353426484b918aa22ec30c861718f231c4359832320fd0bde2f7842710d505be03a82f712120bdc0b7807f007631c408b8c650032318449b803100a6013c0288c5d1896314421084b90bfa0fb41f88fbf18ea237c8be8c690ea631f217bc03b00fe04bc00c429d80d2206203fc07f00de105203fc0e70ff201bc03f809282c317f40b041898bfa01141f84117822e01bc21e8476822f00ec08b841f086a317421d8c690bde062449b80310032013c625805118a20fc463a829d18e245f446f8fe1206a1d7462c429d8076474c0734189886a317421d8c690bde107c62a861b1a9a22d462388dd10fe123c03a8c550c36107c0c9819118e221ac14580670402103462683050311045e01d829d003204bc01d80e7022e28ec63441178076006407390ed05ee045a14ec1170076006407390ed053a0bdc634429d803201fc00c801b009e01448048c7918a2312c8558c4d06c60dc43b28c5914820be418882d915cd045e01d801901ce0d8c1b8841118d242ac6268a3b00ea04bc804890918f224dc3b2829d009e31645208c5118960be408b44118076039c00c90ed18ba) (q (ReplayFast.packedGroup 6 0x38761e48e1d054e061291ac68f24671bf4175523185760c6e1d6831a968306340c78b40a45f181c386492982d224a2916c69721d30ebc8744cc78766331a915c59921c5472e1df91caa4531ccc0c051f7876e47da43dc39710f5489e15d82e4a44b0e5c01d46db82861b6a8dec2c52379488e0be8a34a1fb071487e82008a73248c3bb853906b148861c2878aa4371c9490d521f8dca1d9a90ec7250e5e456290dc72f0ced486614083168dbb18c436e521787ce12fa90ac23f070e1e4a8fcc38b0f19428e2eb860b214546f61a58a5a90f70edc8fc47f9873a1fe218cc2bb074645d443d83189f0f46f47c342e587120b948c452138056009c08951f38e5647ca370c66504ed12b615d882485371b84256829aa4230cec8ba51c987720e548e44e2184120efc71042e385760b8a907c3a91b7512be25784caa3730aec8dc520da3fa1e92905d20b024e04a471f520b9d0a048c73251b9867646e26c8cf7512463642874c58721d1482633286e50f19477e7c382950292477a903c81f231148168c48fa11885480e34586d0a40316648f951fd872247f28ffc6e911a547f6493892d196b200465a51fb8396073411951f98f9247de1a483dc807715e401d467b8f9219ea172c14f05c907760ee80d504ed47d63e9867aa3e7148487151f1922a20741c48f8705ae0a528f7c359122947b618a8a66a33b1a1c1654c2187460ea4610465f8af6197a83cc233233a08e212bc25720f11a361dc867b86a60f7232fc68d0dfa0b2a271c57b09c60c7433d868d0cbd0d1e1db834707b947ae31385e6a3d315ec343907ca3cf128c26051e58dfe0b2a8f1c7b7116d47768ee88d8a3c30f0c39687bd067d477e37290949a470f0c69151dd86de296a8adc7b91c3920061c8915a8ba302cc2e842e1903a20843fd880105c14676025919c92530ebc38c8929148536563e08d94864b0c9414f51db84ea476602891d78c0a07d28e9c2c7239f1bdc28151cb9eea248c6d9836f1b2147261218f9f124e20ac6c851c58cca1b427e5cfcb0a9e40aa8e0cf871e0e46f616f82948e071c0c3b85189871215a40a781989f4b15bc0a78fa4a30721e48bac3a307a53e7e1c8856f103e3de47cf4d91876a3642652c3ad19493e7e41f8f9f0f1545ae12190bf878a42fa8b4c81f033141c602c9070a2b7207c7bc8f87226b0b7414a431b82d2162418d91350345454611e87fa9f5b0ee41ee42e59f5a0b928a5c7030bcd450e2b783911ece20fa7e1c27904ea01447e150ff8f6e3652816d02d21fd44fe17e805505f528de1d78a37103944ee2c583b503451e3e1da878ea25315dc241854f09c1443e359906a9ed71b9488741bf9ed606fa88cc1112231449e088911d8d66445a82fc69701c60a8a7b5cf6b20bd446635982a2a22f455c1514fcb87e63f2a3eec1790fb907b60f682fea0bf417c0dfc1bf159a0abc5884dbb9b761e9288ac2492311442e0e781cd05410c2e29e830aa1a723bc8694fc788a63f1a87fc2f9215a07ca87bc20d054543a638c87a6992b0afc38286f9192943960bc8173005d42fe0888a35217e01dc14f50d3854646bc108802ea19b0ebc2c58a670626068a82fc39320be0ee478b48f58efa23d2864c04f00a20bfa85fc2a5053e18bc8924a5787361c0452b47b38792167c3d990bd8a0e11d2454c8a909d942d62568558a167124422991169c270f0470949f793ee00ba7b4d0ad1ed20be2858c9150f1536ce2c583b51eea248c6d950ad85f2183c17e50ab87820cba854c07903093fb622784910d4a3fb2656c66520f92fbe15f8cac86b70d6c6634bdd97ba2fbc5fe435b905e0d6a12cc2590f25429617d860b1a01428e119823b00da3f5a850c3dd077606e284bc57b212d2fbe15682ab17dd425e34382968ba3199478c41fd83fa07ec2e843598756248c3f383590ff542562908f7aa107014c848507f8b3206b283ac6530ee1418e841801b212141867c28294a0bf06fc57082ab159940be2bb847aa0431c1437c8c88a0331b9469a500d8b3a41aa805c3bd1acd34d669a8c9c9fe70ef43e083dc9fe319543684f67901e3d9a7ecc3bd1fb13fb624886ab0bce19dc306847a9fcf15442a184da9fb31f046b34fd1903a0ecc7ba8cc69f8b3e441e944f1894616242784e2f82f205cc83642e78ef20e6417382750a8a0bc414b47379c5e1da235ac59b06520cfc35a87369f7b1f3434486c89f6f02ec0cb4f958722168a744c3911f0d06fe74481bf07763e2e08a81b89f031a2c3664f7789561c9437c8d029ee7456478eccfd0bcd36de1da858b1b6e462a710c3b51c4106fe0df8f1d16213d061f38f409d5f02cc7574f1d9e3a3dae1a68ab690330e442b788189ecf24843c64f1d837e3c745884f65820e198278ec3991e2f1f4c1ee4f15903e20fa788c92714853c3e2cd883d0fe60ca2786c589076a290c0b48db69daf0ba41bd4eaf8b6220fa744c1bf162138be38787a69c43090c14f8fa301c61a5c710878e9c5701b48924e27847608cc036907e9c4701b47e24e219ee6462a0dfc3cd037d387639688cc9c3312dc7984e0f848637a263cc68518f106fe08a8e0f048606fc6f4c3c51bd1384e399817d0661383e1568ae09c1715ac230878a9c0f0f24700c7b91acd37e608a81c09bc30afc6bd8f8b0efa378239dc1490e7537d62bb913a9be30e143c44ded8d5e) (ReplayFast.packedGroup 6 0xe0c7e242678b4206ec126c3db00531f140149265049a1b0c64083990d8249f435286ab0d2e1ee42d087d303c202cc06980cf022609ac01282c3204205240ad888f037607a413382e90322179c28188f50e1e0e845388197103a248c5dd426ba4ca00a43e985a103c2034c08980b3049a1b0c64086c104d6142c64080c9019e034c1cc927d229e0b0c6cc81551af6333c95e426b8f721acc34b8937157509360149069005249942d087d303c2093409792a0849b00a493285a10fa6078406480cf25660e6436586650cf21a14137826b0032093401380fd255a106c67c91590df24a5a126c0190b42078409785a103c23db49568f89040e33e40dd81a91b324a5c2ce82f90eaa1cfc38384150a1211245e6824d1c863a8c75284251d2d09367948aa683c3495c09a40298f8a33f4247802881e30e945b6402999fa1acc9328135049a02cc01486c30476078464f823924c21a9435586c10d2e1ee42d083f90376064494a807b01d610349479021191216d40788c8d0a1614ac68188f502ca2d94250837d126e49a42d588c5118e229440f84ef03362da249bc58317f216ac1d483b3118e2ffc78a8b5087f31acc126839307aa24dc953402999fa123c67e85a10f721f4c932813521921acc12680b316921b0c3608697037606442ce8487081a49745c58583177a2fe43d2850b124e112440f8c3f0052037c1f9926d14e22d3c0cd4029805200ac810929705fe0fe40ad836507dd2ef61d483b317212d2667e848f19fa1acc243848b24ca04d42d087b90fa61b0434b81bb24ba06445a48b8b177a0d9c1ae836d07423da45fc92bd07de40ba5dec6970d562ef4361866112a63aaa5dec50b176e2fe41d0866097172ef45c582a917392fe62c191330b552ede27c9176969333f43618487091616843dc9265026a432405986970046037c843802b20422edc755876d0cc21c3c1d08b49124e2eee3d08aba9693497440f8f7924be2d2c5a4917f16892ede0c884f909e61484330857d06da15621fcc0290056065447a8c8907f218349424bb58e0e46d4789905b09bd2e061d483a507462fe240dcbbd17762e045da8bb70b06206a67ec7c50fa649942d08cfd03763c762ce810120d533f62d092650fa63c7467e52bd9566144c5574f1d837616740808491026a114c95d8f1d0d2933f60dd859d020241ac67e5273839a49ca95dc1bb0b3a41ac248845501bd4ae61c6819aa56f0e841bd50c98042408486452b59ae645fa959c0d31fbe1a2c23f82770ca6426c71250698caa320267cccf911ea106c8344f89a55a3e2488b40238046006c06f4f1d8e0a432267ec6cb0ea61d1c32686451eda04d478e8d0321920d8406f8cfd0056179a7e2cfc503353e2615f82a3077e24dc7c491af01bd4a0e301928296f7160c2c2858116f5411e2c29046a5633e848bf4f7194c620fc1b78f70a55f0a343c74d5181ca354271ec11d0232048471e52a187321b147b6927d0c4e19343a3875325414ab62a5855509210b0e1cc927d20420b0a71dc129024e38ea755c18320421db2754c0230036035a74ec6350bcd3a5e7548e971c863a749488eaaa557161440e881f1eea231c954c1a5024216b278ec6550e8e1d4c6818f1ca54f23d464452a598fa107293ad275143149de93b8a18a547144c2498b2285870e6493e888f05fa07a41614bcd979a2f042868bc2979b144c2888bcca53f1c1494f52a19a063dca648cc9108094a7e0f486129ee7179c1238f72a53b175c20e529b8a9e150426e429787360a5a484c9090b594a3e365816d20421a94832928f01d544ce89988c4a533160c8a9529786ce0d7417d42c38586322294ac0eb12062212949c583167d4a46030886e828305040ad527d839649f2947c7270ed94a361d48c70a51703ac11c528985162b52943c4311de10b0625482c0a0270b0c8094bef83222fba5eac38d17a94a160ad82fea507014c20452818b0616b293fc383033549f60e78274a4f7182c34a52799c4a11fa93bc513143949d62888a1e9e3b191432687530d8a34040e8836f1e3949ce31a8676a4e33f8c201901f0c1a0bfa937c603081149b6586850d161d49ae598850d166d49a62c08b3896bf158c2af855d16bd324602c8c909277160c49d52678af611ea932c5a10fa607021d6c3b5075a2c1a931c3b1105149860e581cd046d497e0cd883f071a2b3a118c1cb0461243e068802e85830b04487525d8ac2158c5a545e38bb6178c34a45dd8bae177244cc8990935496e38582fa822715842b1855f16c1007600e801b022549661cc82fc936b26d415489b296cb15842b1855d16c9495e08081ba846307341185255903e2f5a929c609080549462328bf0969f0e0c1c08385169d20a62c28829034532461cc805300ae3242927c41d0bbe12c2926c5a10381206e249881a984b15842af8c2499f33e6467c837a9e530a341448f28a4970aa454752498b0a0e9c36b5247876245228d0c585074e4682922c2ad154d490e15682af157949062c084ec997b008c65e523f95862b5c1558a16a3cb46248888ca4a2971bdc8a5509b889e034c7ff4d598af24792170c18d029e0b848c441f1987e07c484d847e8dc30e4440f8f79107e356405986e0a47b0824081829ea4773e6c3c54d139a262c0a41ac087106a40fa006c34b0412003446c52398c1e1c3291bc60b03ed)))) (q (q (ReplayFast.packedGroup 6 0x11746ba487184022fd466180951aea048452543eb86e60db410f8229065e0ddc43883eb11062fd2438c27f06e60db410f8229065e20d4116877f0efa072c4388883812a0542438c76d0c1e179c432c41710e120d621e84f910e1188e46e88830c82188a34ec77f0efa072c30885e68c5f17cc25b845d07d1188e116821f04521dfc2aa83790a96150c0e586231b7a18bc70a86dd21ea17a4305860f1be6382470884b707d218fe22e8dda8c5f08b410f82290c4636f41ef8d7d1b3e1dfc3be836d06e6072c3878621061e0cbc31785e70bd2182c3078e091c221b5431f8e0d0d3a1f6e144848f19a91a766be830f06ee0db4247829f15a918fe145865b21f918be6be830f06ee0db431682a125123832311cd7d1b3e1dfc1bb85550efa0de42a5836d0a860dcc0e5861108721b742f38e15065e18b418782a11c1a0a2c5fa45bf8efe1df40e585bf0bce185431688b5201e37122dfc60b0c1e140430d88af1b1114060d5890d1c3d131e6bc88b919a1122e2f785ed1b9111e61cb8b4a813701b4111809a88e701943ed44438fa60d3c7d644118c4618bc11a43f18c3618fa192c36f06490fbe519879722e90dc61cd857522dd0cf643c887d0527207c7bc880d03eb21d414a41ef889e3fa20b8c25f106904e6035916680b3195402c412586e20dac19640598e8e1d3404181250272015c02687410e9e016400d862505fe107c20e873315522aac5b68bff085e39d416d8e508273049420f80830e9e1d043a687470272012402588d516d21ccc20f818305fe137c0f781f502e23c2a0fac41f08423d8c76a8f1b17fe0b6c25e8c1083df2db46a38b9e82e3137c7a48f511da20b6c25d8ba4824b1d343a381f5024a04e609c8e5f1cce10847324139827210bc2148f4682733d242128f52824b1d1c3a6864d010607d420f840702e2399c70283f103063cac7778125061a0184366848f1d5a0a240f781ff006e211478d8fef21f6475a092c4790d7e3d4c7438f61024a04e20b8c41f0c9a101c3a381f5052610bc0b884790d7e37bc9058e851eb60fc40198d8d1e4d05c632680830e9e1d043a38def02e21b340c183f1091e3bb46a38f27067a3a9c02f8865051223ca149c74718fe0fc472b81831c9a019c3268409080e15dc14991390d7e1a2c71f920b1ce6461c09f825d1ca10a4e3a38e570106060c726830d00ce39c4366848f1c8a399483e8289024207fc42188550566093c12f8cdf1ca107d620f90b682e30b340fa8b6c827300cc6c64083810605c43a787470e9a3cd409c8e59085e3cca09ccdaf1b621042041c1710e9e1d1c6d78db10106104472c40838e8e1d3c0b88daf1b6219343a08625086e23e420485bf01063ccc08f8e9f00ea05bc20e40838e8e1d3c6d881710e8210dc47c83f11e463ccc3a3874d0c4a1d043a7864d02e2222421b88f90b7e04e422b84091b5e36c4041847908e63ce41f78501083a01d42458e9f1e76187c32d829311321a72041c1710c9a10dc3a3874d0e821d3c4448ee511f2102431285bf0272131c2bb805f1b5e36c4741907d006611c404185010fea10748b6807509163a7c4788f3a82733cd477288f9081215dc79f88bf00be36bc7669067253642544b48a19006a04e42a3841d01061b7403a87f71eda204432e81530886426c166851b1e0d23e679f805700b20bfc7668f0705be2baa45fc4b30976102402b8ecc911305c421b81828bf300cc89841718e9e1d1c0b88e590bf204a479945f98e8e1d3c798874d1e6a1d0479f81711cb2242c44687ff00722ef42e58f230106017c77281830cb246122e5c061010905c65de874f0e821d1c79f8f310bf21d3479a8bcd1e6605c4741845f024e22fc1f441718e8e1d3c5de87411e621d3479a80470b963ce432a8f3f11123c1c02290e7111a1fa4441887f02e23c8c35f8f3b059e019c46a8507199d222611688f68b971d1c3a78f33177a1d0479f8f310bf21d3479a8bcd08ba0fa4443888911d6240447c86730b961bcc1668cf91e0e08b48eb4cf98e8e1d043a7874d1e6a2f347988bbd18aa23e6127825f11f23c1a5dec74f0e8e3cc43a68bbc999f3bcc7728ee1008a004a64fc50d144d2ffe0c191571dde0c347954bcd9c323cfa5decf3508423cca2a7c54f0a8213625ddc57109b22ed62a385b8975f0e4c94b83dc9213160c4844b8b8aee13625b6c0051eba0b6c7994b69910a1ccc8ab4b519f7216a25a5c7cf06392d262b8851d1ef524de74491110345225e2c18385075216b446288c7119e248c7bc87f122a61e241e9870f0dca0ce43b6488f8f92463a14bc701052d206e34385b48d6f0e5c3e68dc68bc71f2491245b58f8a3562257c563141112861c4819880e701cc476441b876624ea20ac56d1f6d0fe61a88d5c822f0e7491a40418082045a084c10922290b2616484ae85d31adc6ec42c386ea0064332836304f109360b28bae83c3192c44b402980f24632011c029068a1ee40148339049a499401185a103c202cc0dd8e0f01a61f141a88113155a2e041358a7084cf2c242898b0c80470934014833924ca1ee42d081e10166099c2ce81010f8a0d441a287630ec20b0c33286c11e3a124418592bb222e008c2f1845500a62ed422492bd02262e2c40d8bbd04d631945a542c380521d841a887c5049a1ee40b686cb0d2e0ce45c58aad0b062ef45a78dba84d7) (ReplayFast.packedGroup 6 0x21fc45c8c49091e080c0518c7318fe028c31182030916237443f82cf0002003c145863f0c360d4428384d718ce238442a88df1f7e07143a5875718f631dc2f686d521ce234c62f865b0a3631bc127826f18c60acc0938c4489af080c05186230c7e122c46e887f1172312430d84d7060a1d4463d90d1189e13e489745078406028c311863f0a0e319c3b18c7e8a0f10b463144d784020a2c283448b8c7e190410180a30c4618fc30d863b0bda31dc3ae83e598c610b463342298846318a101c20310fe237442390c510823efc31f861b0c461df43bc85f909160f94308885905e21c3426b87571106375c1148431201d220e2428d1490b318ec07a84310c81122e42c848b0c3618ea42cc77d0ef20bc4307870d09661d5c6e988358bde10ac88345f9840621fc46e8847218a18fc30d86230eba20d431d80610bd617b407a8e1f086217e421a90ed195d20d6311875d040621fc46e863f09160fc4218842b1b69080e030863f040610c4138c8b9059e378c2478ccc840718fc311820304e21d5c6e98039106909c631f820310b209c4030863f04060b3c45c8dc510e3123c664485989160fc241ac5ef0efa1de4178860f0e1a12cc1f68fa707e1080e030863f059e080c15a8de28fef18f480b85ca8feb21946de463f8c4608ac6be80a318d60d4431f87f510e236f23fac85918d518fe1a8822b014631ac030877f0efa072c41a88711b7a00e404287f70fea3efc43f82cf1c1a18b42f385e90c16411431f8e0890e31f6c28d4865884a376a42cc4291c2e210e3b18df2906b04a46ed47db849e1a74030862d1c1a376c094813e8c47028c11c86058396181430fc77f0efa47aa283c48f18e50fae019803519090f46867911284e3018447290c5034108b62329044845336e46fd82038c5a1a720d0c42b21ad03a627b873c815f1c646d68d8b061a34ea051c0a301d202bc87a86310d3a07ea057c1a10146107c025854b0aa201bc0578509210e459495640af834203a40518229043e01bc20f804b06ee15541b98551039644ac04c8115026202c40178137028e07fc1018dcb1ae2325c6648619015d080e1ef84231a5235d46cb8c9b199a019c73e81c5007e029446141ff8c2223f20d0c0a3083e08a410f836d06e601ac0c1832f034213e441a90872559068605180e9034207ee0fd8db90846375a0fdc427085a36d20d0c69d0c5a028c20f804b0c22101c8248229030608b47ef8ffd03ed05463a48dee81eb17b46f340e9845a087c6be80a3045203d4074806f083e012c8b28d7d1b3e34bc186837306da0cb41bb829f255a1dfc3be8543039618b434e85e71bb636f43058edf1c1211745fb40f580de08b410f8d7d0146107c02580f5108642bc0a881fb19aa019404c81150266068465141fb843e08a4051841f03060dcc1b6832f06ee0faa0a8c22d043e35f4074c28b01d103d6116821f1afa08a46cf80a3083e060c70a830f0c421f941008cd50516123c70640a3814608b4311887f0452367c10f8d7d02a234bc3be877b03f6335414480650fca07fc4338615060a03d470a41fb845a087c11480a30c4621fc6cf8d7d0efe15541bc854b0a86072c2478e0d0c3e0a2c10081fb061e1b7470a41fb8c161b2a0a8c067061a0b3c0ff80e98fb63832051c62310fe08a432088df1f7e028c074861b117205440fd806707a20b3c662848f1b4907ee6908cbb1a5607ec69d877f0aaa0de42a58543039618c436e869d0c16183c6928d331a7218bc69441519172186c0a88d21197643d469d81fb861e0804145848f1a6d054630d83d121a243d46d640e98146087c68e82291ada0dcc1b6832d0c4619044718fdb2246012c1bb854b0aa203a4318862d1b160a846c2831102a235e42848d4a82a301bc21e8bf5051a459466140e982a201bc3bf877d03961a742f38d710c1e36240748d8b06221b5438f84e509d2107421e8d7881d31df43bd873d21ea03a20a8c77f0efa1dec0e586150c321a742f38d8b1ae2183c39e90f51b1203a62728d79096e145a051c64111be3efc05186150c3621c2051c62310fe1df43bd81fb014622e4101827104fe0c14074863101eb141c39e40e9860a08a40748151198903a6311887f10ce054467240a3843e08a40fd86230c82237c7df916d00960db41b981cb10b20cbc438862d014633cc0748d71087218b42aa854b10ca1242074c16b1af220d495640a38c5a361403581631fa646cc209819f0146026408a80f519860a34074487186e60db410f822910b20cbc025877f0efa150c2a881cb0d3a179c6b8860f03c636240218cf302c604f427c8efc90b31dfc2aa83790a96150c0e5863121ea1b7434e8d790c16183c6b88d751b0218bc6c441fb843e188c32088df1f7e21fc3bf85550efa0de42a585430ef6072c00081fb0c6243d428381830dba1a7439e80950c1e0c1442c8d791ae2439c6c448599172080413f885919a233248738ce083f70dcc1b6821f04520cbc1bb81fb07d7123c1508151826205420fdc3eb043e08a4311887f06ee0db414f81fb10e222e4672830f198921c66618d7502422b6404a8a1083f707ec44143eb86e60db410f8229065e188c43f877f06ee1df40e583eb053e21c444188b905163374316869d0bce33243058fab19b2117466648838efe1df40e58cc3051a3614316869d0bce35c43058fab1b02)) (q (ReplayFast.packedGroup 6 0x6ae04b80070436003c3bf83770efa0db40e58e091b7a23dc3058ca30c46179c22f8d7d0c5a3834150828b15b5025e07a800f03e606ac025806f045236f404b813119aa04cc3698ca2845308a46e280f507d235c42f5847310e10fa6003806f001e081c409827f1992048407a800f200a098489e8c96845308a433286cb045b003c35982068453001c22e8665043603d4007877f0efa150c2a881cb0d9618b42f3860f045236241168d7909b212dc5e4422d9b1201bc2a18551087a459c67984e111b508763178fbf043908a630d845d0bd62efc31e843d11be23744708fbf10fe1f8424784c70c5e126c0908ce0835707cc3328007043603d40078c6b18e6317c22e8229035623843f0822d18ae31842478c48845b204c6248121093508a6635861918f62efc2838448843b237c0d541f38cca35da0f5c27f0516081c62b41e9a0ba172a0d0c12300c241ca0a8d0e71f4e40ca021c1a11a65001e07a800f0efe0ddc2aa877d06f2152c1b685430ef6072c6da86051bb607cc0038ddf0c16456431186dd0c2a18b46ba82a11bd6378c145917d173a2e4c46e841310fe2e5c38c8200800f181433286cb03e6072c3be877f0c5a179c0f581e90c0a376c10e82291bce093c6da80f5001e190446f88dd11ca3efc862804319fe001c30d86191aea37ac103807b230a09fc6949005034204548aa8c62800f379c6da8fbf008633fc6ed85ef07be150c3bc8551045a05446eb84d921ce12dc00383e9179e2e9433391fe845b365c6ed8de71b6a17bc1ef87791bd61b5411691571aea0714430830f11a23eac3338bb2845b0db41b99099066108763028ddb0452379c0f9824f1b6a17bc61c80f5001e1dcc1168d7522ae01ec10e8305064634a46f586d50c32116c6f18813199a018c31c88dd11ca448c862871f09ca13a48438dd7087a318c01c87de88b7186436a85ef07be196c62e909d11be23743cf879d11d23efc4699123229a19c40e3800703921c7c22d84630f0a1c841f6422d8452379c6da821b0c7e18146ed85ef01ea0fc446f8fbf045a326c2398477199918fe3028ddb0c3617bc07a8cff1f52010a114c6051bb636d407a800f0efe15543be83790a96150c3bc81cb0c1e39bc31186dd0bce33fc30a863f0eba08a231fcdeb1aea17bc1b683731b2e0cbc18783d1175a05ac631843d1bad07ce6da86051bb617bc10d80f5001e072c0f98c9b0cd2377c1168fbf11be18fc6f3860f0c4631a46ba463f9b6a17bc23283df0dca19bc323863e8cdf1de45e546698efe1de493d41f38c0a376c007805103e6183c6f388f71bbe36d42f783df043603d43bc863f1572191e6f786470e9237aa323c5fb0daa186446e8647170a26c433388d08c8f19a433689bd11a118fe6f38db50a861de42a88dd709b212dc5e48b870cda2f3a319c4771991141e3a486d08a031d546f744d59bee23dc4eb44cd801e1dfc3be81cb11ee182c65186470bcd122e0078e1f11ee32ba116c03f0459107e89e8ca6856f342447b8c8484530bc47f3870c84432f145e086ed1745004602a80108437003c2aa854308fa23dc23d40f5883e03d410d811d801e42e207ac11d0c0a03d46de80c38c0a072c30886231afa003c3ed8c3e802b23ec47f88d11006005406140f5823a10c407a81cb1b6a18443118d750d3a185431d806111ba21fc13840f5823a107c6da800f20e2389438380f484370474302841f001e31ac62f90711c4a086c2f6870718ed086e0e5811d18be18442a585430efe15541bc86dd18f618146358c63083e3894259869d0c2a003c83882cd085a319c266889118ed03a66398c5706ee0db415080e883cb019409f411d823a108c215841f001e42e463141df865a028a08ec00f0c0a2194635841f217103a61458b8e81471df43bd863101d102268ab8b4d1109003e051800f0442022431a869d023a077c4328c6a83bf10ac114411d98be36f42188db481130adc044848b001e072c311860b03be079408e821a8343017c0d0411d822a15542a18123023a11ec64d80db1999086e00780890916088410d8dda856f003c0e585008113003c0e580890c1e188a044c48b001e08840e5850709aa18d434e86230bd204a415b849b011211748628ff51b790ade15b889a8bf300e477b45018c22188a26ac5f90a0e122c319860b0a0204a426a4633801e072c311c77f0efa3a722fcc00f04421dfc3be81cb1c1218d431145078916003c110877f0efa072c30a869d0a0e17e470486238c16179a2fcc2b50915141e28385bb856a36f2283c5bb09af00e422e9045110e1f84094849a8917003c11080a30efe15543be8543039631ac31a869d0bce317c2f4860b0c1e077c0f183df18de31dc32088df1f7e122c631847b1dee117400383e90a0e135c30c8c7f0e9231ea283c77916521bb43348be689af23a4373866e891731dc32088df1f7e317c633862f18c50bbe2b0889684df13ec3be877b0c660cac39e400f801e18fc0518c5704de35c4311842b05de35e43ae8d890ea2362c2fd88df1f7e20d4259848a85df10ac3bf855506f2152c2a181cb05de362c36e860f1b12249448542ef885617bc01c877d0ef218648e1816b11be33cc7df82ef106a439c25992391b11122e0218cf305de0572137c0a3001e315c31f8d75040704a4218869d0c5a235c6c2400f8406028c31f848b11ba) (q (ReplayFast.packedGroup 6 0x245c4dc90e11ba5093669e81f91c0a00046d8854b0aa238e428484e9110208cc126411d83f236c41b68373023a21143f181831c720cbc310830f0ede1dfc3be88810c4e139438f86d51c6a18042f38655137104760c18e390c4204743f28e31091e33a213dc36d06e61c3c197904084c7374c71480011ad20ddc2aa83650a8632dc13d848304c64942457c3a70706158c955819a80e3090c46c83bf06f6296c00c80710cca213413a48a386de0d8417c42bd84ba0af2065c0cb121d226e5598d4f156d22669368b10912f182c8e3484d909a024a448c01f214d22265788c9f15e51e5e2b18a330f2e2182441ce91118d21c607f83c51f9921be1e290dc90d346841468bf890cb164426248618706080a42cc7c90ff11ffe1db87fe90730ee47d148358caa1b3a20fc583083d204e3e488ba8fff0d0484f47f78fa6194c3b7467b872e19ea1adc18f0eee0ed41ad47df82060a8a3edc6530d9d1e7e0008d531a9212dc6b1479d84be38a2390c7eb0f151b9e000825f000918be1bb862e8da703fc481469d86a6428223cc39308f119c612f8e7e8cdf1c3c90f4669875e31c22e3c5ef008a171a323d23b231518fe09780928c7b178c0dd463981c61e3a317c00104e918461cd91628c1f0e34130819a8c0b00041bb836504e9104e1c984128bf32d448c445cb85b23c6a2e2c7b51a4516fe3da87f88b770f340dd45538f2e0f4a28cc3c9054d0bde1a082f68a0f360c1ee450187ce479a175c39d0d120baa26bc35d1acd130e8c488a3098513561f38ece899b3e6c8c544c78d1231d2245c7cd0a6511e61a08fb088bf0e4c22f44639f22066222fc2bf06820bf222dcfb90a6111261d98bf888870ea449d4439918e3de4621441f892e16b2209c34f07b90fae386877087d30ee4827431f8b1a16e217bc3931fe50bc69588bd6856f08a47ca42b5838e07243c9426f8726110a116c5370b5908a605d90da843716dc7a3420387520f4a0ffc391103e3de4705883e83d71b940a48d4c83d302cc40c41718bee05c20d5c31f212505de3f285c50ce50476187828b040103d630b817680bb017408f8431010903a602f8037010d030e11889ba816b097401e846103ae40dc8b0403588be02d2008cfc10aea06ea007c04507d9000e2ba84788003072c00780010c2241c434e82cd000600446cb8035096618d43bf855506f2152c2a18d7520921b74631885b1bd500d600180350c0a376a01ac00300021a7401a862d1bc500d600780350c6e00048388c3f0d2e1c1c7ef8f58806b000c000869d0c2a03d46f3890d0006000434e800f20e20b346f385ed11be41bc37986d50c6237aa008c035001e0004838869d0c2230fc2a1855105e2004426e8f590c0a18b47ef40358006030c01a8de68187000c2804035806a0004007907106ca0dcc37281ff05f900d63b180031bdd001e1c88f9309a5000e001800108720472001c00101d2030c0e580010c22188c074820300021a74007907101d2072c30886230252152c2a1877f0aaa0de436e803505e2001c30a80f500c2000c04290c511ca2162074c00f0002001c61f824f0d3a03d463788f70c0a18b46228c6b18e6049c0f59004806b000434e8611001e1dfc2aa83790a960db42a18373039600d462d86230dba18b462b832f008731ec18780e8806b000434e86350002030c0948007001e00d447b86370002184407a877f0aaa0de42a5854303961b748e68042806b003c0008c3f049e1a746c0862d00c204fc70d40038c6e000430880f5001e00d40d588f70006342443780111b4506ae000861101ea003c01983eb0022010a003c665000d010e6518c8f19664a44649400780021a74302862d0d9500060e581ab0c4617a402186050002001c07a81e909ae36f20f4c0430002001c07a81e90bf222343ff905883d3001c302800101ea16ea0d5c0430c0a000400380f5035617ac0f48d7108e60184664886b091e37120f4c007008603d40008605035617e47df88df0b7d06ae6de8d7d007217d422e812903d2411204bc61b02521fda021c04300021814704800701ea0ad2021c0430c0a0004003821b01ea003c3be81cb11ee182c33491590c4618b404b845f194632ac64785ef0aa5025e0e5860b0c46181400080f51b7a08a46b8806110d1010e10d800f06ee0db40e580431b8208a430586970c460a846b8828b1729010e04b86050002086c07a877d039600e40218e090c1619a48ac84cd0c4618543168d7d1c1a0a2c0d04043800200e403e8605000e025c22480f50bde40e44468fbf0ffe237c0219173056d010e2f780f500860fc46c04043800203d40e586230c1e387c2fd800304de010a04bc21b01ea003c5df40018c0a001c0078097035600046378c5f11ee0adc622861711790006037800104520adc1168ca7001e44f2116c00104520adc70d85ef000e22cc7df88df01ea18e430d822d1b010ade003800f0efe1df40e588f70c16179c30a862d117a32aa114c77f0efa072c6e08dc50c16321a000c007043603d400781cb0002370447b860b0cd2325c311824f1ae2049c14590048003185c00380f5001e17bc114863911be3efc45982f70a3200042458e6f056d0bde00785550a96150c2a884d4800303d430b80070bde18e446f8fbf116601bc00781cb21ce000420f88f70c16188c17b8c8e845301bc025800f1071) (ReplayFast.packedGroup 6 0x7946644147808e0dcc2a881cd04461454036809b2186051c8a7411f823e317c0af837706da2e0c36082231b8a35c4150828b17b1047e0008d49086200dc41386c11fc2371446f861720ad021e04080130002021c08f87570c25047e6de811f02bf1d8c0fd411f9b7a00046a48dc104be17dc6da85430aaa11ec1bb836504ea1dfc3be8bf113962e0c23086cb0bce104464b9065218235c42398cc8810f150c2aa847b0102004c00080870bea057c309811f02d6078400286e7008a09f441341e182d60004211809f1ac608740b8c7631aa505ae000837706ca09d43bf877d1aae376c12f845d139a321c365411f8a86155423d800106ee0d9413a877f0efa18542f3811f1aae376c12f845d1399047e0e686190c36047c6ba845d13d9057e3ab8012823f108c0fd87511bd504762108842813f17d4022825f2111021e6ef8e0908461d5c70480010efe1df43098e1f010e185430d85e7039a3602043c0011ab601140a887631bed02063b0801280ff0984645405b809a430a007c0451f7e3f8400786ed03b1004e009807f1c0a016c3b28e1680b701fc702805b1c72004c0008d690be218640408d1504fa027a040c08100fe38142aa854311fa133c304901f0902021c6f7843118fe039e037912a810f00046b485f1010201fc702805b1c72004c2aa8543010e34f4073809f1a2a23f42678609203e1204877912b18fe057401b8f8281cf20cc7f0887f11be43442fd8d8f1c6a028e0e6860d0c45027e0008d6900821d7471a408780fe3814040805b1c72004c0008d69176e175c3ae88fd1c6a34542fd8fe5008102060408e1700fe38143b280128103021c63f8def025202040008d691ba617f4022807f1c0a016c71c8619012e22d46c788e5110a431427c808500be34f2043c0811ba601bc6f780011ad200d48958cb68103374c0408e17084637ba040cdd3010231fc2128dee8103374c03f8e05002600046b483650a860dcc2a8806f045e459c3ac8d15060238d427080e680ff016c71c854b06da0dcc2a8850b0102374c03f8d3d0a1213a44428d8f066e0c5460f84270852385c46a8c7e80ff02046e9807f084237ba03fc05b1c7202040438e170c4e1dfc3be807f1ba6142c2a185510c0238d426c84b70ca22f02043c0011ad2374c2fe804500261df43bc8619084e05440b590331c6a345446f82f3027a3efc21f800f009e12cc9178262810302043138e170c42016c04086350c4e021c0008d691c2e17c46c78e392386047446f88dd18fe3f8443f809e810f38e470b8d8f0a1634f427483150dbe028a040c50b00b638e40008d690a9615440408e170be2021c8e188dd10fe047c69e850921a222146c7411f80b638e40408e17000235a42f880872386237443f88df1fc2027c63f8037104e04746c781cd0c4618243ce411d800235a471c8e170be2470c47290c50a161214051cd1509121d9a04fc079002600046b4804d01e6363c04c88b91ebe33a40968cb6810f1b54040c77f0efa180c2f3865512a5016e009833900b6020c70b407f92d2179a02dc0130ea23814310801300b631fc8658d8f000235a403785f107e2237c7f087451c6a010468a8049013204cc7af8cb680b7004c3a88e05030634f40008d69006e10cc02f8f37010d004e0008d691b62027c63f80810026385c2f8805b0146060c7028d3d0866017c03f8d8f04762da202dc05b002638e43b48e171b6200046b4809f18fe363c11b911304f621042158fe11ba640d42448d1480b7004c040809f000208ec8ab40138026016c3b586010c3e016c71c809f18fe36c40098e05010200046b481cd1b1e0c3c42d89e505b210a468a84891ba5016e6d880011ad21dfc3be836506e61894326874100b2179c71a82fb05b62782009c0130e9a38e2009c08100b636c40008d69013e31fc01b877f06e615443ac8e35002620cc43f91131b1e073431481e12249020604f8c7f023a385c04081cd0c4600046b48db1006e0c147fb8e350c1a374c21586071c5218d408f8d3d00be05c208fc183176e1dba08ec081039a188c31a805b1b6200046b4809f18fe00dc1b683730c02180c71a8dd3002620ec445890b1c0a40245db833081030db41b9832f03060cb202dc36d06e6016c03d80790659016e03d805b004e36c43bf855506f2152c2a18d8f010238e403c80a30dba34f4702864d0ee218341868e17122e374a040cdb1000235a404f8c7f006e363c02d8867108e4314040807519d2047c6f7409f80de00046d8836506da0dcc08e815f049a027c3a68759065e0bec1138aa8849b00046b482db0eb238d204fc15f023a00046d883650a860dcc2a887591c6a0bec126916710be34546e984e1013d09363a68e390efe0dcc2a8822703c2277c6c7415f823a43d470b811d1b620db41b98e390ed209340af83310c6a2eda0afd04b1ba618640008d6906ee1df41b287790e3e345402484d10fc60b34386815f0c0e04f471482751a7a097c1888ac08fc700046b480450be209f40ec471f800235a42f8827d2069093671c80011ad236c41b2836d06e6363c119832f061e459c68a82f905b22e7a08ec11d049a363a36ace170c4310b46f7424d839a188c32687710c0e1b4208ec11d1a7a019c6d8830d06da0dcc0fc832d0efe1df412686310c42016432689e50bcd18860fc8e0500021dfc70b82330ee2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x134020866521da227c22b86c100d201942aa854b0a8615440058ca3193610b402e400b86ee0db41508001010a002c002805f1aad002e01e825d010e376c6be8127051604fc159800b018e214a043c3390ef2025c7af883710aa200c419887f0c2e097401e828b059e2f7c10082b100160e8c00380c4810b00047068d5f1b0a17c47af861b04f901a6019806f0102003c02090ed002600d43608033009a0194034837706da0a848a08099013a04c404d808517b2097400983db17f61dec602877918060ce40438b7116a60ed42b7826a810b0a340428cc2813700046ab8d4101ea32fa043c7630a960db42a18551035a1d5c1a8909909b901a60008e0d1abe32ac8478d8480cb088c80e4041801e00cc0208065009a00d404c813300fe2b12032c06f00650106019806f002602040078033009a02740208223010e01a46ed8e090bee097c6be8cd50512019409082b310a621447f0916d224240fa043c223010e025e6ba842d0ec635e2043c0410be201a40438ccd085a1d8c66840878c36433c45c40858aaa152c2a185510512336a020c04d000200146ab804100bf10b40b840418002355c0378d5b0bd6027411180868067003c0408013000200cc020806100be355c12f8e0880c30004629825f18dd017e0098081001e00cc020805f000210c40308d5b0be200dc04b8d810c6a221403d854b0aa20214365406180be04a421880010bd6097c03080879a8211cc365848f197d018602f877900f618d432088e10fc2126c3368bc502da078202fc6e71bbd0106000806100be001463185f1006e209c7f088df0c761864020405f80c200cc01a808700be04840348c4880bf00cc02f8069891e1b2a02fc061006a00cc04380690c6a01ec02f4069989200041bb836d046a0a7c1298c5680bf01a413f805f2009021e000854b0aa210c45c182350d9601ec4428635010b1acc7eb876306460c84284406180c200cc0008d571bb6382463585f7025200dc81f8833106e21fc4758855056609fc0438457229a3834247862d19aa05dc042408780a600d420385d7010e335409780da810f09fc14480859afa01ec0344061806600d42aa8543090201fc0308ddb1c1231ac65184610252291c42b86ca80c300cc03f803500c202140438c44810b10c40948084810f01fc09380850862017e216805e80ff0004043807f1ab5021e12f825d194d0216365885714890186000800518c6326c0918f5f057a20cc13f887f00c235d403d863500d30784103406180c209c2019c03500021dfc3be87790c1243b434a86c124e608d40348033000a318c64d8de31aea048c14582bc80670ddc1b682a10066000462b8d411b0a4a1c64740338002186c042808718a6357c6458431051600cc0d040878be209740b58c44810b2e0c5be8431051631ca034c0011aae376c6358ca31c1a35f4094825d20a500d6000837706ca09cc876862e801f0204000877d010e003c6ab8ddb1b7a00d4127806918d61094094886d00c235f40e6863522b101a61bb83650002039c13940358102003c6de8ddb00260474040800f1b7a00046ab8ddb010e004c3bf85430ef215443b18df3006a1a5422b8161188e221c3f087571c22136425b87d318460abc24d4035810237cc0008d570bfa011461e87730a861de43bd85510c0e1a0c8df8e1121ce12dc4468c55178230b46178c310fd2094412d917f03b2245416a87fb075e0d2c60e400f810e004c000877f0ef2003c0028db5008a1b046f1861700d2057c2e384570d2a181c6f38151006901a600080051b6a01141bb8365049e09cc41388371fc2215446f917d0856318c023806f028e02646ba811505160aca020c74b1bd500d63b18dd6801f021c0098041001e1b04211803502ce011c099809b013236140348c6119b900d601a8617084617bc00085430aa21d5c3b1879f09b22f047ee822310d6350201ac61708461dfc3bc80350b8e415c22b88df1fc203b412786950c0e021480d92ac810b01142aa854b0a861544657815100bb1d8c4eb400f8026021c02084230bde00043bf83770aaa0d942a1877900ba11f413985dd0d2a181c3608085007204a404b81670c2e45f445e88df191632bc647807b001e047a0b3c0011abe00d46554085810a31ca02ec013010e0104211805d010a1b0463940858002314c022877f0ef2185c8be85c711be115c7f080ed049e1a543038c7702a2017e3b18c6680bb004c0408087008201740e684230bde000401c812902ce1b046af917d11be23947df90c50c6a188c88380850c0e1e7c02f8bb71a31059e009808100ba04a421186c102ce0622007c5550a961de40078a6522e207861a58fd6831307342aa877d0a96188c93984910c0e38b40c484771a19047e2aa854b1472022e8b8820680bb108c00085550a9608d402e8c57025228e4360808a80bb108c2f7800106ee0db436082a117260a2c6af8c73008a025a020c0011a9217c408f825d192e01046b8805d18be05ae2188037012d01766b880011a9217c4023815f08e613d466440418002352408f825d192e010462f80470266026a020c1cd0252188c3038dc90002352401b84310c82237c47088e51fc21f8486280410936017467d84570c65047e0008d49023e317c21880372006209a08fc37706ca000408f8273008e1b046e281471ae201bc04c8115025a) (ReplayFast.packedGroup 6 0xf4555403f86ee0db414f800106e60d9417d850b0ef21dec6b68d411b12330c16d85b717422ea45d58b8d174e0ea4146856117f100f6000830f1aca38cc67282db05122e3201cc031006618dc005800104662aba01ac5610b061c82018c00f00160db41b98635110a2edc27b833101d61acc31a888506e60db45db84f7066203ac5db8a3506ee0db429182a5020606e2007c0310016003c0e686230c1a00cc31b876d0066002c018800f039a188c306800106e60d9417d8609110a00e401a854b0ef21dec2a8870f030600f460b8c190e6603ac51a8c7516e62f945ed869f122a038c8bf910f182900f60c1888509ca0734311860d0c1201ec02e8057007e190446f88e311ca3f847ed90c5007a34e416d8d20807b145c074803d05b6387c63b81d7013204cc657403d8ef200f46d4403f800213943bc8d63007a145c4058f7c807b1bb458f4037806e36b201cc0330002354c0058d9b187600c401a800f039a18dc1b287730ef21dec1b98623110a18243068df705f637f40208c19182e1e143b687330e1e060c0758c0f1a5628d463a83af060e2dcc5f2825714cd00c601a800f039a00cc00580311b72188c48c80011aa601142f88fe101da0764020860704be37da018c035001e00cc01e80011a9201ec0e686230c82237c7df805b006200e401f8c532236322a02dc0011a9217a41f6879f0c0e356c77b8004807b003c01a80330016004c01e805b1b2601846d2805f1de2324a030cd9300020ddc2aa83650a861b046cb8da304ea11ec12f845d17e1017e6d292ad0c2e406a02dc637000215542a58c5b0476081c6cb812922e228e201ec00f110a18d401a81cd006618dc00580010efe152c1b687790ef6154401e823b22ae081c5e28bc723761ccc5b7876d17b632548a589151746310c5e0403d8066003c0e686230bd200d4005803d00b601148128033006a002c00781cd0c4618dc01e805b110a18d400980010a961de43bd8551059a017c30986650eda060c39980eb146a2c8454b8b1f17b624543c3405f8b4a181c3bf854b0aa21cfc8a5850900be0124842405f9a12344430c809e80b700041bb83651b92181c02d825f04ea2b1201ec00106ca0dcc37282db05f62baa01ac03303f6004c0058033001e017c01e86e500020dcc1b282fb039a18dc1b687790ef601846a980410c4618246fb803504be2dfc5f58bed0eda1e0c8fa87d10e1e2f8c5f483cf12750186216803d0dca18dc44280611bc61db439986b301d5018634b81cd0c46182431b86ca80bf366c2168d9680b718343038dc0807b00f421681cd0c46379c30681fa807b37f405181fa801f00cc01e800f001600cc31b800121e200f6019800b007a01340008637046642da01ec00b002600cc01e80010c6e08cc02d873f03f61dec5e3836d06e60cb45d6854b0aa214240578bc280b7002c1b68373006600f419680010c6e08cc1b285430ef2154417d84d900b62eb41108da91b120c3469c405b83f600ca01ec0010c6e08cc1b2854306e6154409c82f900b6136c02f805d174a060c01e405f827215442a1805b09b600041b9836505f20ddc2aa877d0ef21c3430382752186011c03f848316fe2e1c5c28b83168a0f9c0a78cfa8083366c16d8dfc807b0dcc1b6832f00020d9417d803d008212dc6d48d8911ce38ca020c37306da0cbc6cd8d7911ce37fa01ec37306da0cbc6c98d7111ce372a019c033002601043af877d0026002c02f875300021dfc1bb8365007a01a430185ff04ea15442a184d900021de4030806500d6354c6b18d4908520882032c5510a8613643bc8da900ca0882035c06b04be37dc6e08e1f085241da035cb8316fe0b6c6e484291bf901860008c5b18a6018407b8c7680d31df43bf803d00020ddc1b2836d0d86187c88586c50fa609d44da80c2807b08c401e40659b36364c2148c5a80bf00041b283730ea60bea02ec00100ba35146b182dd19dd017668782db05be33da020c03300820174010864d0c3d0176035865501390106009875f00261d1c2a8854b0a12235201ec64b22bd00de0008d6505b23442019c00b002600041b28373006e00cc119806d008200f417c912b0002355c1bb8365194609cc12e8abe807b010401b8001006608cc03691fb009200046ab81c306ee155404c8131026633540588ca31bb602d4052802f007a09747048137027a07546978833106e018c401866322c20f7c22b90c71b79010601b8001006608cc03691fb1aae367c16d82d91c2234140248099026204cc66a8ca31bb602d431186071c1100ce01b80011aae367c019804117460b646828049216d0106019803700020d941b982fb05f2012404e806d00b900ce01b80011aae367c037804100660b648b38d04808301bc000836506e6459c17c4033806e00cc6de804100be43d439f8df31b7a150c2a88e1109b212dc5d2405f9afa367c1b683731c2a0cbc473404186da0dcc4428ddb084237cc27c8088806f00046ab8d9f06ca0dcc635823b006e0bec70882db17461fd4019c0011aae00d45bf825f04ba00ca01bc001047631ac6cf8ddb0252010451c805f1afa00dc13d8e1480bf15542a5808a80bb367c6be827b0e7e3852020c42f0eaa37ca01bcd7d0002355c01b8d9f030634bc186873f1fee3842019cca321da3822007c3e5086210cc6eb400b8102004c00780350066)) (q (ReplayFast.packedGroup 6 0x5ba06cc0d9055e255206cc03712c9027607a8960806f03641a78167013a0d741db803682cf02741db896082a3248c3fd82850f49036604e83bb129e036404e83bd130d036604e8151013a0edc0b38961074225743bb818f01b1059e2c5809d07420734493882b034a038c1d087a507aa04fa0a8c3b912b104fe146828b1d31036615d921512a902c6412819c8147149c10c409d81620d4c4d9809d01b2028c03580b106a60d243b987790ef6072c4db89c1138626fc4dc838b0ac20aec1d78c411ad2094412f87fb216103661ed80b1813a0d9478b40a3813a0d941a78f16813b073c0e8809d072e0dec2a280190cca223a04ec09d0162073c01381d107ae04fa04ec0b101b2028c32a86530139028e0e681cb0145036605880d902a102760108027013905460e7802703a204fe1bd80d7012503661ec80b102ce035c0e582610ce1035e010802b0266035a058c15102d600840e7802703a20dec1ee8093027e02c4059818b03220084013835306920d3c4cd898b138226cc06c89b9136e0e343ba883f047e0ec4256416b87b608c44a94167803205447cc416181fe0a7a0afcf0304ba3a020a8c95307ae051e32a91fa827f0084013802b01ae024a09ec693073a49f209cc1cd004e00b40e881812156061209bc1cd03a2224a076c58f01d904a619d81238dc2460a08fcf79103e0e2c40091c0823b1eec28c40f7874e0ea44d640ed8fa216e2073c1cd03a20f040be8733066d01ae03587d112e615c42948218813f15c418f40838ae214a42dc406b80d625744c09205129501ae2f0802700ba148c296841c80bb1f1c035403b976a137201bc0e912ba00dc016802101d20564073803b1f3201746d8875323f6254a01dc0ed12ca0e8c4a58389031a0aec01b802d004203a40ac803b013e261c3bb80f7078a2564041816522ea21dc3f392190ff5020e4ac81cb023a254c08f80831c4d047e3bb8389031a0aec0e5811f1d960d64782814f122a0b7c4b982951e7a1bfc4c0411f8e320c544bb8eb7029e48044b9411d839a072c7608ef5029e0b7c4b98f1f0e7e1d54790922b0e3225da07bc96512960e2415d8027005a05fc4a791d5125221dc43c89771246207c53391890e1e25cc29084a5037616cc284409f87921eec0dd403b81da25941d1894b0712063415d8037005a00840748159039a009c04f898707920f1c0bf894f12b203dc4b9803b13021dd408e897702d23294415879305023b8a08ec59723e503de0e6814f23ca3b0475b8977062a1cac765409f81da25944a582bb006e073407b8959078a253c04f8981007625cc17286e5226e06ea04fc58b07460e248fe809f23da3c8a07bc79b01da09fc1e581a9129600dc016802101d2056407b8981129600dc016802101d2056401d8973029e3b32076c94b07120aec01b802d004203a40ac81cd004e03b41d083bb07720ef40bf8959130e0f5408e80f71302178c4b9814f1d82254c118813105123a2a08ec94f0b1625640e6892f24260d6c6a880e5105e3a4c746892b051e0c543d340f78eee0e240c682bb039a072c7668f231e0e3b9416f831523de0a52076c0e71f321f4c6d84037805a0084074815901ce009c0e580ed02fe03d41dd8f99023a257416c805d01ee0c3c01b873f1ad10476016802102b225740e68cf3061e344402e873f1a2903d64ae833b12c903b607480ed12ba00b40108159039a072c4a9811d1d6a3acc18782db1d7603d475c411d92a607340e5830d06223af476382db01ea3b1207bc1cd039e07440e5833b05b225946a083bb06f503b607481cd039603b4186831112ba0b7416c89111df503b607481cd039603b476c82d912b903b60e580ed05ba0b644a98edd119603d63a091fa81db03a44ae40e7804200b4074815901da257401680270322039c0bf81cd039603d46b58d431a3e33d418a82df1b56369c39f8dae81eb07340e580f505b2345c1868d3e81eb33c41868cea81db2584073c36b03220734013802d03a2039a074c021005a07440e582fb05f21c1c0ad40e7865a48a419740db867648c2063c675018e0ca429e85491f820d8419340c786ba0da47e08541064d01b639c806c818b0cec91340c384123fea05ace3d1c7639040918e768163064c0ca802f0c7e46da057c2a5238e0a7a051c2331365027e24e81a28137087c71540998eea159c3ca40978a221264298408b8b0200fa044c5631465021e2c1855d0fd6310a042c243053e3e5c44b827281030e0c231886080ff207c7bc91de80f713748e884d880db165c262406b8aea0862034c81f1ef23a247c6878880cb15a40a784c280c31ae43f9405f8642085202dc26904da0dea022c59b204d010e3968a3e808314b43298766807f15742d5403d8fa220d2019c58b006500e640e8915107e134c0598665189500ce1da8f7512461e3c3d280e30d2e3142018c4a30b0213ba00ac3930a0d004e2cb872b0989003e00a86f28017003c00587490025002e01e8039001600cc0188637000208cc01f84470c36000424780410862365c0028deb0be20f42020c0010c6e08cc1b9836d065e010c62d403f9aea10c42238c56807b002c0198031001e142c31b801300020ddc1b2836d0ef21dec1b987490eaa0cbc17d8233053e1f4c01f803d198a16dc1448b9d17362e645c68b8f172215841c583ee807b00041b9836505f6) (q (ReplayFast.packedGroup 6 0x1db47fe87d320f20e7c248820905321b6c1bd417b86a606da016c1750b2a1484871841902f60086359802d004206540bf417b8a42105c32a817522961db43b383530fa206ea0bac6b3094a14841e28a3502221034707817b02ea09c401b9119054a46bc017820d06de092c8a581830996179c200830b09b109c6911912684db1b3c32e86d084d31f4418f410b8f8e3afa082c10b020a00bc87291bc84c71954052c239009608ca031c063014a1b8a12ec727058e0cc212dc5790dfe1f142da86810cea0c743b3835f0c8a140c2f34257894e07ba129c64d0e0509463b580590ee109361d48583241908de13b8235a0e211fa118d0e5146908be0b28db6839f0dfc0e74195877e0652113c7d10fb501063e8804080631434018405b8002016a110c3670649028e2b880a2818f1edc063421d872a3eb207bc36901ed010e3dd8042842b0e3417041fd8722477a0e2c1c503f907461d58538839f0cec18c41cb87123e1a0cad10b21a506062ca90b2827b494c648413999123dca09bc37f237104be2ff90a2825b0d146f0412987861ad207bc3771a3503863dc80e081eb05bc0ca81930832032c01783ff208503a62ca910e81cf0ef43de82a681b3103407a409d8aa616aa015c0d30991009e4aa8027072a49f4344802a80d704fc75882891e5d00ae4c081cf03960e5413980b324fa199440c894a804f009c4aa81cf0396027493e82771ede0df41ce896512ba02cc4a5806b01b20ab41d280e701a600ac4c0818d016607340e58775107e20744078921052a0b4c16d87fb05020a0c0978e8e81cf01ac4a581cb1286250409480e712790366035894b039627744ed812901ce275204ec02712aa25944ac868913020e944a58383031a19940e681cb0eea134c0038915123e0ce42d881391d12257416882d90ff60a041428eff0d823be2038c28b051a3a52013c02712aa25940e68839091e0fa2013c9550396076401383cd00d60702013c94b039607341c1802700e20e9c0be91d510f21b844c081cf03a2072c3bc839d027a49f41398665016600640f2837b078e27ea038c0d9039e07440e5899b00e21de41ce813d24fa09cc4d28665016615b400c92b704d501c61c181cb039e03644d4812313420efc91e402792a60ce40e581cf01b20f340e68021004e00b40e891fb0462025400580e9013a056446c8071026e422c1ce80f7025a0a743a0818109f6137c25282770a0a11c422240e986720e64074402b8042009c016802b04d607942b189f682530e0c094417d82fa4752100cb470f1d07ee15d892883cb15b413541e18e1e036a062c6e5018907661ce84c683af008c0df41d58712168a0e1c3830ada06620d4c50d1051056e37586e90ba9039e073806b0b75039e4ae80f712960e0c010802d0782039c0ac915b02b606a43878987075247f494c41a9839a0744197833910c2261a0adc56310f221f440f8f79101a20fc4bb80b30b02289c2d6850b0a22382c4b48fcb12d904762888a2681ef252c4c0895d240a25ca035c0f70a4601ac08e80e9073203dc4a5898112aa1634178817712d9047607b894b03861c3c0358345130225841d1806b068a0ce41c18021005a04740b0815b0dca06a20e1c1d501ee252c4c0806b068a0ce41c18021005a04740ad81a90dca0bb43ab81611c6e38e41d08f98835301ac0e881cb06020d740e1806b0fa206a208ec06b0ade16341c180270ae21294383909500fe14240a48fd310f2020408e917513d1035e37280d683ab03dc4a5806b0e561d2c3a28981035315bc19c858d0706176c010802d138e027c205815b035207541d4808102c2075c25e84bb1e91075e4fa82f1139d07564fd82f113a5070e3dd82a682730e6409c41a983a2072c88040f781ee1eec26b87bb00d61644010802d03a2072c07481a90b7215c40ad83010e8a13f20d4c0e9004200b40e881cb0a521d7424f416789460192061c343018503de03580f7067203a41cc803712a504e60e881cb05f607ac17c40f780d617840e68027005a17940e880f70e7a0d14074835d07320cb40c0813913a606c40ea4139805a009c0c0806b01d20e644a581cb027227440e5894b00d604e40d882af128504e61d483830ade06a207bc06b129603dc1cc898100d6261c1d481c281ef01ac09c894b070625dc0eb81b101ee261c1e988771246059a0ebc1d707520e0c1e988771246290c4e482af1279075e4e981d5855e251a0e1c38303a2072c2b781610e7602020d4c1611ed6020209cc1cd068a04e419941a18fe221820cec7bf116d062e2c8919482fb21dc7ba8923028d05de3e889c682e30cec0b5c38519721e220b0d06107a5051e3c7905f231504c640e8bd6813f147404f40d782922d2201bc03701ae259206cc1cd039e0f140b040d7828e0d4403580370376255406c80d7028e05ac1c0835100d60d2c19c81cd039619543e2823502621b4436786870d2e05c40be83d302ee21dc4cc89230313160c3d2417d839a073c1d0829f170105de5ea896c82e30084013802d005626546108bd513ed05ae0e68027005a072c3da8e1d119a11d43a781310469035e06c8191006e051c1a8839f00d625f419c81cd039e07440e58655046a035c04a800b06f60e844c0838107a621e47bc85db004231948bf866512da41f423f85770811036606c892e82cf290c4b040f58016) (ReplayFast.packedGroup 6 0x6340da81b307c60f8408d8949128a24d43bb8c01221a162c33280ef1271046e2b681b307be0f8c1f080bb08ce2254403880f0b460d541d089ab0b16281a02ec1b506d61634020805d0ada24c43eb8fd90b7206cc2ba8495134627c44f98c330b160ed41c8811a80bb01744c740a387be0f8c1f0818d0176028a1d0c5750b710ade1ef83e1056d0dae3eb819c86cb3a242b78e4e86b30e844cb856d13f1035e7bc881f1d12035c14a419d989a25ba02ac58d00a900e601980388133002c07a4011802225bc2b980990a1603b204cc19d002225bc2b983e30362254404c898900860ddc4b1852312f216241ac42298d9a1bd41474099833a25340d889510b161ddc008896f0ae6063402083e307c203b4294897506d615a404c8982833b00444b7822922f214a449883d1130614a4291819112ea25e44a68567031a06744c49205055e0d944af895712c604b4156895a87a301041b543cf8fa205ec41e919686d7113c2b986870f9647a493382cb00a63dfa114c7d1189a08a219fc4e914cd08a6008896e81331ea401c40118132466404c8011008208a2180c9750a1e25e2114c7bf0b221abc27e89c50c62465a098c5710f9616e42a386ff0b6a2eec86384dc81df03040774099813215c400880ec81330c044c4809912ea25442c5894d070606342b2877707c60f843d4881d122a070c25d81310f12260a04cc975131215941f1877707c225440c7858b0f52245440e87d1002225341b583ce80bb1254499401180ba26241e683df07c216442db8099221a0f4449881b112ae25342b680c117ae208c403846d0cca0044085835d0e860cfa04cc5b70a46142c02083e312d625e44c1894d04521dd42b5818d126206c44a8858901320c5451f88a70e1e13b21ecc315120d02661d3809884531254114409992c616240b4809887af1014201801b25390c060d883d680bb0c0402e83d792620f461e8822912990f46020849512d50f3e4c1910d12ae2f5c4a643018a520c042b6856513250c06294858b031e1ddc28583df07c60f843d4881d10ee22742918975129a25e48c484bf09822f5c4308f0d12be1b940a4895706720c044b143658eee0f8c1f0858721e6290a02ec1b112a101060208951036214b41b28041079e01744d543cf8b2614b41e785750f9616e21e7c98306cb14b4498877506ca25340c6856f079e0abc32987d107a225bc1eac0bb238a20621e8c7d10ca60d941d4804107c60f840bb857f0b261e544ce892722ba34c21e7c7d1126226241b28041116e062c156899e87971994363430f857e384a0f4c3f3061e1b94650854f0cca07a4815439f8dca1e2c3328ca086cb259c0d9804112a108a61ef83e11b8615b411440ab8a5a0862020c52d008215d4055821882630f8c1f0894d0ada44343d4813112ad02ae3e38040814702ac2334099831e0f8c1f0853b102a068a020c98306ca028c02089750a5a05d2020c3a7070a1dd40c783e307c2159c1cf80990f52249c415891503460f2c4c491530f121c3c37280408797010c206896302d225e2051c0a312ce06d4498894d07960e7e2c4839e87970e442b38775031e0f8c1f080990f5220ac40e89151aa23a2405c883f12b612ec4ab80b30f1a19947da40a392ea028c3eb89668237063c1f183e10a76205440781a50236066a1d0c56f0ad626421b2c365073f10344bc436ba44249fc2308f5286cb14b44c183650ad6159c4b7897507e60daa1bbc5910f7616e21b5c3df0fa23d221b2c7750b1214b40c783e307c214ec3d78799102a1fb448f8ca509da258c38787d10ca601043b786e5069237c44b3435b87c60d660b484ef115a205465243438b3637b219bc2e10cc10cb6269878b0ad628b2134c52304d10ca67ba892304010c9e18283259f720752191c243051e36847e143218ad6107a18fc39523e90c667bb87070532212a18ac3e107c61e52188c3bf23250c3e2bb8d4d052a052448f8eaf0c8501d603a8880860f1a2c7da43058abe107a180c2bf24b10be607f82a285e71eec432410595d629f40a78b18804f009c082425b804e096a118c027046103d601380f480c3009c03040cb804e032a176c0270c3d04e6013813885d3009c8a542e1804e439216fc02724350b6e013921c85b3009c27142d5804e3fb2167c02719110b1e0138f0e857b009c7b24129804e04a2159c02711dd041e01381068563009c68340e1804e0382096c02702590a86013854c853b009c5204299804e4562147c0270d4d0a160138c8c84fb009c8d9427b804e46b2139c0270ced09c6013914e8497009c2374221804e179a017c027005d019e0339108839b128c82641bd95f22b041548ad4832b194c20441818202070201bc57b2339009e4a98037049e009a0bfcf75007105ee3578dce82db15842d38c4280ab129428e8508805b015426f402180421acc20b8595005a05ec081816c82f70a8c8ab82a30a421ccc1df90e3054a3d3c110836106ea0ddc12591cf19c6452c326876c82db14840b681758ae203b20b6c175037100b60ba86b3039a442c15183b9020606da010c6550d660084016874b0d9d00b632a816d0caa008429086b30e4a47ec01684a5061646fc0c0402d8caa1acc36787d10fa6040c0ba81bc804319540ba86b30a42165487184190042096c016877f05d219e4229824b0cca45c400c817b0ede)))) (q (q (ReplayFast.packedGroup 6 0x20e433c82250c52335c110877d035510fe2969074886f0e5407744338ace1bb48fc430784de0ee41ca868b04860c1c18f91db0da110be359910f00ea1b3a00ecc4b003a3f3a216c00b091910a637c8705059d0dde2b9852d06ed049e0938e78803b00748a044278f7e359a210c34b23b9107e3458d2687df0fbc0dc8a1f161e10461568adf081f383c205c2af1595101e1d28c08845b19b405e891d123e201c406822d08d5101634b920e880319547fe43ef966a06e41f78d9507de06e450f8b3915060eec1f68af1064e367459243ef9fb20fba1f9c8c707e3207c7bc883f0ba2134a1f7cb370372287c56f8b3907762a0c3e983b30ac20fb45789205064e2cb459283f109320fbc58d43f18b0631c48d386971f022b2a1f7c52b03d10f2e46288c712463de43d2878b0d2e0f2a1f6c7d3082504ae146812a873f0e7c3c443e58f720ada1f1c8af0232049c92443e19f3e231a1efc2bf14c506761a0819c87b71a2c81443d98fa61f6a1e8c72910c907de415882d0f26218c90c410b8caa0dc4104834b046641e4131810b0d0207da1d0c01f09610d5e29481768287050c1ab435b8ac200d40f98bf886af01dc0c2431d8d1216743bc8191017e15ec8f4844f24ce1b64306900701aa04e42078408862b142c180c1e924e90ade27e86af0e4620f414c81390c9a1b1a129d1f1242907be1da8777031e3dd449190cd0ff506761c982bf14c6041a0c0c7d30fee194c36888b10d9e18ac14c41758ade207448a860f09a5054e1b091f6823715b41da81e5146e49fa083c82b124e299c89d870f02ca1ffa077c7d323ed028e2948174802f060448140098012005a008c81d118a245441f8e0b0b590026703800912a1003e28f81e88013253408385630022002408d80ee8013041c2c2894d0ac606341f183e1001e054c3ba83910a761e6418a880f123e231c14a878b10ea002405189ea82371dd44c1400f801e1dd40a9400f929a06341f083e3020e158c2c28799123e046c00786e5052a054e00889828237041c2c2801102920c744c1400f929a00441e8850b09be25340c683e107c6041c2b185850f32247c008800f0cca134c08d89f907e6419c4f884a50a22280a08dc94d031a0f841f181070ac616143cc891f0cca134c18a88c70b5a046c008849313e21abc665400f929a041c2b1858507c20f8c0c6853b101e066c059850b09be4a6c18a88c70b5a1e6448f811b00223ffc00784d313f2124c4f886af086e1b2a007c94d020e158c2c283e107c6063429d880f03360c5446385ad08c225ba004c94d031a0f841f181070ac616143cc891f052a0c5446385ad0a76203c0cd846103321fc440a85d30b9e00242e485c10b9a0e9c0ce800f07a5046e00881070b0a094c4a68563031a0f8c1f08a070eea0e4418e853b0f320c540778149101e247c463850b03360a543c585ad0166382c37288750cca27f46fa8a00802f094c4c44011802e067c12980110376039c4c440a384a60adc0834017820e005c05181ee802f005c051c19f002218f200bc94d020e158c07783570b0a16ac463881f03321c7446288a50f02094c2e783e30b92028c1ad92410e362414408906f002e462450085c513cd005e4a681070ac6173c1ef801700120f8c2e081530de212fa051c253129a041c2b18a0502361ed452b88bb0146380c21a8fea858f142c1804253858e25341d085e304a60f461c8898287430f8c1f08107129a160c2b18777031a3ebc4ba81ef0a2610344b54253929a041c2b18253101e066c059819902920b1c2c183e307c246c446385ad0eee06347d7850b0f32247c2f18983052a1e2c70586e50cca37d44b742c792ce041c2c1894d0ac60f8c1f091b1118e16b43bb818d1f5e142c3cc891f04a6203c43c89270ba6173c00485c90b8217341c183a925320f4c2d7927f0f4a1c3c19c81270d2e0b1c4c182950f16382c43a800f85ba183c00742c78f8a1dac3b786cd0dea191413d4253929a041c2b1818d07c60f843bb85830a7501161de804504a60b1a08dc9ff13c6041c4a69189029e2084450811a86d7096c340867506cb1cbc392822086b302cc656435584920b8218ec94d031a0f8c1f0836480c30ff41ff806100ba41aa13ec59904fa06b216fc6530ede0b7c81441ef83de25d2180d1a318f90ade4c4897501ce07be2868978833b16142b083a72551046e1ef83e30aba1302083c01112fd03be1f183e1031e16147d740138d52004a02ec05d03dd028e1ef83e307c237446e68fae80bb12a408340418eba1d8c18e40118022028c4a64011802212cc02e8041060225aa051c11b002215a40c6819d01de01741ef83e307c21ddc29d87a9101e22748c484c1097e0524372897912be117c051411b823626220cec11b00ba06742c585891409067608d80ef036601744d38587135d046e08d80ee81471ddc0c6819d0e32258a008c01112ce028c4c4811b8366046c4a8419d87c60f6208dc24b130601744bc8775031e16441f183e10b1225342b7853b102a32948f089628147253407789750faa178c29481b3036a028c6268358814706740c6877707c60f8405185870a76203c4c18f951261028e3bb805d008227bc4d380a3127d0176291805c814712542c5856d0145017602e80ef8022259a02ec36b0b1a01743eb900b129a1f5c0da856d01de0adc49840ef8ada) (ReplayFast.packedGroup 6 0x3c9a25ad199020213cc6128b151626160c1d98c710b5a1a5c53d88c70722207c7bc8c7d061601fc0cc878908962c3425a91b089e7164c27985530b3602842a6459b8202240c572858314ea2b6c56a8563070616b446388cf103e1fc42a3927f22ea12a4059833915a62a9c38085488a07140c50845938b2602842a9850320a1164e27985530b2615542be45938202240c2b185550b23150c2bfd28d05160a340758e948afb0aa4539457985522b122b4c23f0161154e2a984f316162c54561855f0b0616b4463881f17ae29ea2b2c503142d154e279924d0202240c2a945558f8a135a2a9cb0b162a2be42af86690d2e1a243e286cc8aa3160c208454f87320a1a2a6d2431421151e55e8bd714e9150e1548ad086d714841b585b48a771a041b240b1871a063415d80b08a0714ec05085028a770284921450395860aac56b440f83c60b3a050c0a10b42383c0dc40a18b4206e4926839524ca0eec1ee834f081a493493280a10b42103a243c28b1e4d103e1ca83bb07ba148420c840f0a8e0b6c29d440f872a0eec1ee8353082e14842cc84a5035a103c326875b0a2a01ec2a084870e9e140c1b78274890f1afc952440f882e148424342879ef2103a050c0a1249a49942d08395069e4282093c40d24ed02860ae9265249a0e548fb81270142103407584d724ee133c25782371d922844143828b17f112ae1ca91f6881f44b420744858efe3f1a1f4c3950909049e073924c82330464093854c842308441f4429b809a012426d4139887610f494540a1a4ca49341ca85a12142028493281390eba0baa0d3c3950d3904e692685a124ca0e5485080a10a4a49341a9834f0a42150a050d26509ae028205acb0715ee489c59940a1a4ca49341ca854f081a49341a980a1069e49941ca91f70b2a0a6c32686450e9e1d6c09c84ab095a14241b7851f034e154405a807a84eb476c13c40b5816a0c2c8ec86bf04e91546926834f06a6150e07385428537499414d84ef882e121e368826d05b60ba43b3429ba49a49942d081b9069e0e548fb85a103220eec27785950d9e1b443458685053215f414d84870efa15622a7c5a12141153608c8ea683eb20ac7ba881f1ef223140fa454b834e06e22a4c1db1a163e3a2a3c1b9034e48aa253c13d094d0fae45883ea8a8b2b745698ae5010e2b8a2a1caa915662aec55c92bd010d14ee3a786d08a732b742898ad888bf117c26145278ac2157c603429b89560a6c6bf82208a3f0a6c28484191fa914761c5838916b914662b185130bf10a4e1c88927052624aa28bc6cf0d9a191414c44778e0a19343b8440186a21002201c477117504f6201860d0279145620b81388a0f129429091ba87c7158c1f145058a4248ac259c5210e5e12ca1ffc3ff01aa11fa27dcc1b186e46245b544f58f8a1fe2279c7b50a3113be2ef85d70e5e1c343b344ed8d1216d226bc689022e0bac37a8139059e1914364423789ae29aa0eec0d503ba08da274cf751246138e3c78dbf23151376514918914a9135e5188a59240a29b2268c1932169133e2e18a1c8997161436b406d8d5e13f40368735053204e432786c889930ea44628d6f119d0c3e1a2830e898f14fc84044c58cae334a261c6910cfe0882246c5610aba29a2090c4f30919046609081191d09130607583f88003000476b44bf960e0cec57b44bd98862cca25bc40d001512ce25282e906ca0ff45c544ad8956132a254c37f2421129e20b849f853204e4326929e893b0ab4572449b867605ae376816a8903144c7a0440b881a099a123c4810066102c2d08247037112261678fbc848f0bac37a81171bca1a241cb83bb0cf60f747e1875b048e3ef43558220890b0d3485044838b062ce2240c40b0f9200ca23ed0831dbd102e5878033038244342054025804a10720a1c143053d0c8e3e2839d0d120bac08b86f506450b5622786d905a9031e3578d6709fa20f4063835d0e460a8413d923288f7083c09c440b8816287a0a2c145215111de347867d04410f1e35d86b1078e19543dc8cb10f5a1c8c14c4473870a20048ea44718caa1ee441e84fd0d5e1c8c14c86c88343231c467880103410c867ca8fb9064111be1c4819a88d70ce43b842b78f7e0ada203c3a9080d0e861d0914c80c31dec2cf825700c1119e3e09190882315842d688ab22fd103e40f8f70880b12648d343ef9fa23e52019c033166d0f3e3e88ff086ef1acc01e4015869a076c00a41ab8d661b340d586ce81cb0ddc1e74033943e0fbc0728405164a0e142088b3907520ab456f840f153a00cc40e887707a62ad4205868b1c422a0c580883f067602cc81e8af08823062c50f82ad15bd10162088a9d0ad60e141578acb055a2b7c0c58b390b162ad47108b011ae637c491086e50cca1f44425865515e21b2419d840488c719543b4445f8efa400222ec1db1edd111e33983a191d61112031c3a108110026004806282b700240ad41c580120712222c0090f61089600487d881cb0fbc58780e5088a1f5c2178224888b039458783ef164a062c5418b3903662a748e482f1159505fe44282a281cb2c3c1f78a1f15be2a0c22281b3153a03947ec8b3902fe1e3a222ca1f15be2a0c59284451f2a20747ba8fd9198e2ce2222c1b3153910be3598c4d08761b3a112c58f085d087662591411f9d06ae33280190bfe0e5410e824320f6)) (q (ReplayFast.packedGroup 6 0x1fec42790de845f1494117449f872224dc41f814901660bf49048278890f3ddc28a437d831a209405c428b957e2b241458ac486871c047bb8813069e136413d86550e5e1da2145c4930a3104f62068f77027a145c355849e85131654290848680e7194c337405982260dac5af402d80e601640508ac7143600b47ec8b2b14fe160c8d38499081a2c5a117c73309dd04fe2f18b2280b301cc56d802d1fb201cc595802d00b2044c2f18b5e80b300b40d78073153200b43e980591fb201cc09f8b29081a178c58b92a30511016601681af0b2a01cc2b087d315320b1c09f881f1ef229fc28584d31d120a5433284bb20521b343688b23162e1a5c02c822f21c507961a491f70e661dac1be8d2c827f0ecc2c1924717f216ac07188c5027e0a2c07541058f16199481440738686079403984970926041451182f1081a28aa277c3490fed0796039849703ca0d0e039802d0686039c26fc493081a2c821a1c02d020a01cc24981af0686132e2068b1e868701cc2498343081a2a5a243c4ef0c9a14547bb87250dee147c25643438926157c16381ff081a29f2116c55f0a6d07960508a0e80e701cc05081050abe00b426581e501ce0d0c6068487045a2f821a1c02d020a01cc05084cb03ca0c144638f79068507967ec81e514a1132e03980a1020a00b407384df094e0414039802d01ce132c26fca250142157c2c185ad118e207c5078bd7082228ba265c2ab014229cc1908ace890f30348bf8be086872b8c8bf8abc80e71034016810500e60d0c0d78a8e8687039c572855f0b0a16b446388c51eea0ed4484913b0e1e05941a1850b0a72131c571807f14e90d0e3e985850b5a231c0738ae31ea614842a28393069e104c1b38a6314e90a2e1db834923ee0d7c6d94073805a157c24380e70fa60a242a987d3076631c434b86cf05160a3432a80728513142c2c283b10b5a132c46280e31eea068c0b28343096e12942ca8419082e142414487331fad121e26f802d0abe14ec07384870aa706bc55144878fa6121a29dc55f0762132c071802d0fa6137c075828889bf00b40828733035e0d241db8531118e3de42af87d3086e0f741af833102ca498c26f45038d0a330226fcaa122fe2a32207c6970ab507b61468e9a82af1c2c0ab81ec820b00b420685e3020a142c20792bc89b31f341cb870111763794209834f06ce4292207c7cd0caa0d4c368826d0a761dba201d1f525790416016840d081e157c2018493092e286459081af0bc61f341cb910312762fe438786970d9e1b34322827b1eee1bd40ae8105095a3b541b3876507b9100e016840f09b2137c3e685310bc6100a26fc3970f9a47dc2af848787662fe4243841905163f5c79344d98f9a178c183815d1da62b74569814f14e9121e34b86cf083219244768486896f2c842898b328807231c40f8b3315122f5c8c48ad115ee105c7bb8402896b2c841f38b32894f0aac56840739e4e01cc753449b87662a3a207c0e7005b12d425b802d0a06044c5948adb14fe0e948cc8b2b081e2a6443482c701e2142c40f878903321b9425d81491646137c2068fe305521b84563440f896e00b453f924d23322cac2c184b515b60e9459485030b2a064420681010016240c57e849b01d6129c19c833b15da2ac47bb86550466103c26c44a787a6483c43c8697061601fa24dc49b094e0c6225bc36b096a00b48cc8307081a126a183c7c5096d0bd63e98306805b115c016400185ea00020d5c7d7035501860c8806087b71f4c1ed408b8a1a022a21fc7d1087d095e3be82568a3b0dfc28e43239bca0c8a063c7b7018d091e050824680271ee400942238486236202fc22300bd030e1df80c280ff0e4403f41618706058219ec391067915462b185a889372cac58b8b2315da29fc2c18513007e053c441402d805a103424d85512332124c2af8a97163e2c8416381ff14f9154624d802d081a157c24987c5096e0dac8cc8a9716422c6457582c7103e462453e449b881a00b425a85531c0e0644005855f092e124c2ca855115b22c7c5908101074a0aa42c18ac50936136453e869703fe3e7224dc10112062bec58c84a709362baa2a9c4930aaa15e456c45518142283c1548a108a4f15841c2809c8a070e141c18b6086b70e141ad42c78b0a249c41588c714ce462c89d878f0b561c3c34b816501c60b1a279c6090da112de7bb88bb082e09ea25acb0b005a124c2068b08805b00b478044658ac6157c53f43438b0a16b419488c486330aa456341e5947a29342a88a52805b0794016850283cb00b405084b502d70ab4828402d896a13cc016852702462b8c08089030b32064456d8ae515aa160c94685ad08221a5c4678abd0fe2103425484b709b2129c569402d824600b40808903096a13cc089859082470f240808342805b46642798113096a0e9408089030b3206442a98775070a15fc5958b0702d6105c2908a8901d60634144840d0016136435286c105d200b418c84bf15ee31941e9812303ca0aec43b8fe308ca1fec1418ea08633105c18c90b7004500b6067802d04ed13662908417094a31f4185845305d2136494d86ef218e1b2a0b5c10112062c1c59984a7097e05ac57b44a79eee103425345538202240c2bf8b3e805b3f8c01644b5896a2b5a29bc41122fe19b429b90d4868742f41a144b5896a1592144cea70512) (q (ReplayFast.packedGroup 6 0x6bc05840a7959a2b8411f804d164e063c1d887d3014e2bcc1c9834f08f23fcc5428b03167a2f5c1c687770b1620747ba89230ff644ec3c78313016d029e0c783b1047e029c0ad8b3a81630aac51040a7876208fc2f180a7165e2c0c0b88b3d0eee02c454241718bc62cbc0738b3523ca2a120adc38f150902de14687a6814f1f341cb8347156d01365938b11009a02dc58181710646079459d8b3d014e383c54f40a7870a15ac127897b1ae648846f886650cce029c579903d0166046c54240a7870a09fc19d84a902fa21dc0fc8f7503de073c3c780a70e2e09040ad4171816e2c0c0268b11164e2b340b881ad15e6074459d82f1150907460df8a210f8a074430841ad835a2cec8bf8f85095106b60d682af144106b615d833b13b22cf43bb838107462a140c68bd7103a085449187fb165e08f41b5886f245a2cd20b8cacd016e2c0c0268b11164e2a7c0b88b3d038a2cec3e281ad15e606fc3088a2103a314f42a09170838b0e0495a41ad816e2c445668171167a2c9c5428b0305760cec3bb8a9f07462f5c40e82151eea2cbc89d836b1a2505c60c3804c816f013405b8027156d02de026917b167a2a7c05b8e21156d02de5668a9f009a2c9c8bd8b3d150a2f5c40e8f7522761e3c0b280e308422ada026cb11164e2b842318b3b037601345708b0305522b347038b3d016e2bcc2608ab6816f0e142b583a506760aec254817110ee21e437586ed0dd2248c3f381d11ef22cbc521870f24422cd43338521150a48ac040826b02ca05340a580b7038a0c5a026c19116220f041548acd009a2bcc1cc82bf068a00046bf8d7b0df20a141108473065d013658882a9159a01341568a20809b2c448ad8b3d07820e9454291fd240a2cbc2ce8101002e06b459a817902e6161c13887a5026a1a5c18584911eda1a8422a86cf05c20a6c024804d0eaa1382148c29103dd118e3e28b1109ae118a239c20f156d119e0628b2e88c70aa4566445da41e249c19c828688030cec53c43df8ada49fa1ecc1b115450f1e53d8b0d029e2ba205ec3c7017a02ec53943c79412030450743b98366282a1aac50f09e10bce39582f2867b06c45504309875247f48c5847310564aba02ac16500a90bee59f8f0d16090b9e326822085171584910427d806a231c40f860e82a71ddc1d9841b10e61c4438a815284cb0d141ef42638d6644643ed888484b30ef4209425582020c2a116c65506961b3c368826d0d020a143b486f5097241e2112c39b0e0222ec1a282bf0d0219d4852828508c5013e6ac852b009d04e643d85e304de1c041a784d90caa1dc409c852e832f0e341c98baf05fa074c0a481971046213c13241118cca47e2000c39903220f041a282bf228a44fc17d8d7f1af600041428110841b207c7bc849e840b167c80886b101fe0be4195847483cb1ee435883c71ac2339a0a9c791044904663e28532822338bc641402786960824131802711b20d548ee40c38a16096a028c8f5051d013e12d86810cea0a12016c02d040a013c0288b0b0232013c59580c3005a1f1429d802d0da61452061c04f00a22c2c08c804f14fe013c0f28b2302222b1c01680c315fa01445858b29070a0ea42c18777031a0cf4149817502a6218494c87a515320c2434b915110dd07960278a7f009e01445858b290a420444563802d01862bf41d4858302ea248c94c87a50e1e1a5c0a98a9924560be40b281f922ae04dc2008aec82a705d41c28d7303de09542694111809e2ca40888b2314fe00b4121804f240a2bb45588f7707f2117410682988233028450d82af158d030e0278b290e6604445918a7f009e00b49028aed01862ac2088c021005903761d483a716ed023e3e4861080a3013c016805105ce286c359849907b22c5a02cc7d30772466c0a9853a80a31f4c016826f08ce013c02c8b2b14fe2bb43bb8583031a0e242d688c7103e3de42379189094202cc591836b0a422ca4269829503ca199416b8afd1f6a0ebc12c8ac6809f013c0288493092e103450c40518a2a00b42bf802d0a2a013c028808f017a08b408880a10b4203740e081190f9a4a4c2a8408f8abe28942c185ad118e207c5eb8a0880a3028456885830042103405085a1038209bc145404f805a145407f8903078a013c2498e0f035e157c091919b081a14dc26f823d161229f457d838117ae03043bb83a9031a207413589230ff60c2494c404f8a2a00b41e280ff20fe166448181231c1e1acc8b8851f081a0c2c7b691af089613e413e808f026a02cc027805100a6001426d84810a6212dc2c1853b0f8a1542298c55f0a62231c12f87fc890314dc2408ac88aff1af408887b28af3025409a4565951a2f5c5374553959e29cc55f85e30aa50a2e1458a728a2b14547804537881a2b1210fc21f026914562d082e70371104624b841085cf00b41dc851510f619ec1734515805a1f4c28a85368aa7462456445518abe16b420888c724aa2a1a2a2c6ad21ed14ee35988350a3d14de2ca86b322e2114e36786cd08a6193434a451f8206445a207c40f241d0b9e081911c84570e5c7d683b904860bac0ec868905ce3f0c11586d085cf1a2417340118722157c008451986c2466a233c59708cd14561dc8243233505b6289816c8a1329bc5508a9123022a6a277cfb90aa106061a78180871f0e3c336877517ae030440e88232286) (ReplayFast.packedGroup 6 0x2824332832d000e206448f8339016616c403681c30146133a062c7d108e2028c7f8803d018a2a245998665023602ec8a186ed15ed029e05382b715c9029e15680a6818b19543e88ff104da199434280dc814f0adc512409f855a2832027c04d0026013c04f80c7154e1f4488680a7067203141cc8ab90ad60e14078878b0cca1b3434b918b124e0a1c53840db870a0ea4207800680cb0afc03240c5831e0ea43bb8ab90ad60e1407892210cca1b3434b918b124e24ac491882f0f1e0a0c3c98a7123e22aa2053c7d1221a2ae42c5856b070a03c42079220813f013c15b8aba80cb1be46819145227e0502027c7d1079e195401e86650d2e013c1d48065013e15ac1c29221122a246c490892311421fc43d287a107a614d42c3870f06721dbc3b4850b0a4614a429686e5165a485c58d409fa21a0cf2032c03d0d2e0f3c33280650ad613349104065879e19e4342803d0caa1f448868a8700ca2c1408d8af5067607ec59b852305b6027c3b380c51661019632a87d1221a0d2c142876f0ed2142c29185290dca2cdc59884a300ca2bd41fc86f920c9013e1e786790d0a199401e86550fa2443402780db070a037408d810b07b219e434287d1014e0384150829915262a448468ff905760d9c7d291cf1535042e54480e114dd036e59f80e11541013e1e786790d0a199401e86550fa2013c1c280db01ba046c15b84bf0215046e32a835107f2388c640410b874e199400340dd8ad6010c1a582850ed21dbc372850b0a4614a4296878d16722ccc25a81cc81b70adc544404fa21a013c59f40c783622a2a036c1db1f1e15240f588a2809f4434543804f01660f7c40e8f75084e01b41e18b37194a2c12027d10d084e13f4036836907861c3c59b8f8f160a036c57a4013809a004c02783771559013e02783771549013e02782af06ee2832058c2af1449013e0c581b101622c2c5638b2b15321f440278b2901ba163429185b90a7e031a06ec18b165606c454c818f0eee0e0406e8b251e1a2bf41df8a7f02ea15bc8e58d9106720d1411e816101022bb416b87fa809f02c43e88b0b03622a642ba837115da29fc1348b2502162c8c294804f04b6078457e410b86e22bb48f28afd02162ac2063cbdb02ea29fa058c0b11586031c088cb1305e229ea063c18b162a06c454a85750f9629ec1348110816306c40c580b115a22a345398383018e2b3c3e8811b0b1a148c134809f0a7e2b245ed881d122a20fc0e182951c1605c208dcacf1596028c0d88a8d03162b447868ac11592481455f83452396245426982950dca056a063c0b114e606c454685750f960dc41348abf1596031c5648529009e096c0f08ac0818f15b40c58ad103622a342c5818f0eee128c8c4881d0f52112c2c791708183494c80a86d0816306c405880c7018215ac336922105e224545378f75124629c40e28147041229e2060c1b10181031e05881b10aea09a40638a6f153a2f5c40e8a8b1246042c01e922d1525031e2ba87d1018e04465eb81111039013e294804f0261031e0638a8282233dd43c780e30d6602ac0bf40c79e1a29e40858a7081830ea45438aa117ae03045ea811b103a0ce48e58b048163062c544856d17ae0304411880f100e248405886b302060c2c0c5858f0d66040c8b882190d9a1b3c151844b0cca10ec442846d013e12d2058c7cb22fe2cfa009c013247e05ac2a640a78f7e1aa41e840138222013405381b10162004c3e8856b018e2b0c5688a8d070a03c49108df10dca163c0518ac914e6056c565852304d214fc5ed881d107e070c230817189763d4a0adcac9240a2afc0c7858b0fa215ac3ba8f0d09462b041a2843f24e22b141f382510436116470587a9103a20fa063c7d10cda08fc1548a95162a063c1d8858b14f62f5c060838f103a450c5748f7512461b94556878f0caa0d44146873681632af41788a74802706c408887bf008602c455e8547151e29d456a866d103a03047ba9143194a1b9456f82f30a460a9c39580130d460d9c3b384ad05cd02c60588aad0d5e00f2058c0430ad60aa45468ac10162466456540b1870a32944158f79154a447c1e740a7809a06c402680b1018e0444053857504d20dc43e8815b0a8e2b7c40e8f75194a2b541168aa682b70dc40ad8ae905522afa0adc57504d21f440ad8ac314f62c3c2b68bd71042228405180ab01da2c34584850b029e14020adc57504d20dc43e8815b045a0aa40de8ad115961c6406d415b85522a92088cb0b158e0aa456d40b196262b3c1548ae2814f2a549258a8c809b013405380b1072a1f4c3468ab6820f20746ea40b78f9a08aa058c04d014e02c40d787d3034e2ada058cae1153e0ec459380b1167615ac02680a7072a02dc57981070fa60d3c12c83ed150a2cf41b383690b1635ec2438b03153e2cd46898ca5041a20aa083c39506820bdc5428b3d050e041a05bcae1153e0ec42b58775072a0e2c3e9843716062a1415d80b7167a056c0b88289165e46244078ab7124204447f841718dda0a24597415b953e162c58182bb0716063c3ba8b351a26329438c893710560c6c40f8f790f260b7423791f9047a43e205bc43716062b8454f83b1031e0e540738ff3166a344c19c81f7194902c602680a70f9a135a053c04d014e02c40d787d31bd20d8434e8ab6816301640dc40a7959a2b840538a9f009a))))) (q (q (q (ReplayFast.packedGroup 6 0xf243bd857700c20302009c1730581001e0bf80071bca150c2be83a50f8a1c0430888bb04aa0e0c2b185830d2e1afc5fc920f0a1611aa003c0071512001c0d3817f167e2aec1a8865500da04cc6404007834e05fc0038a87009200b4541804b0ac2106c2868511150229f453887070002004a025c70f007a0f0415f8001068a3fec6bd86f908f6081a024c0d3032204042ce906b0c5a059c345847f0a06412409a4007834e05fc024805b005a04042ce83830b060e641d2804b074a1684248811b026a23541ad86cb0a1619941458007123e0ce42d8806d113616bc0a487072535046e05981331032008c2ad405b82fe069c02483a500b502b62bb81fc80b70e0c2c1839902021674835804b8d2e11740c44049809210a4000811b15710126080839903224ab40e283c1057e012c1a28bef01ba016c05688a31c5e012409a41c581d60fe455c41c38a560e7a0dec5610a1614342888a81073e29f20d3c17f034e15f20d6c1e91589069e08082a90b3a158c0c683a5034e00b45658acf158e2b442c087750022248c0c4929914861a5c56084910782112c06e87a902f2139c350835a834f2d3c08082a90ac60e9480686970d4a10a45678ad1154a160c5fc818906a21954285892705261db43b88f791592008c1cf84b30669065e27387a8808f15ec1cd8dc723d2425c01182d5008e42420cac72723a506065218923002105fe1e6924c82fb034c3458235005505c66aa8db282cf426c12b84c28123249c4918252811b0244046802e82b7033c0f3404b8782040406e817902e609c413b8279026a012c83641098212000c0a3c0d31319042608480030af61a1c14b4145924e20ac10041418d661f7a068c6870f8a15ec16586f51036197c8f48edf059e03440ca86c6827b20ac16892148263165426880ca821304c45798b110212000c5428b030af61a1c3e2881b08ce0b2a098c6b70005042e3e2857b0d0e197c11482ca821303b455b40f985522e62078c59509c503b63e2822c81bb040433040db8a3611fa062c3c50322167451a844f018a0302030c3c902021984030817902e6032a063c0ff1206167451a844f092205e40b980cb210e04247e483f70461031627f8558818316740c8844f020219840a2855880c301847e440b58f8a0892053c33b05c5028e12280f880eb071c0e487fa809f0ed424d404d87160e4453b40158d2e191a009c09501d61312001c04d0026000c0d58015221a2b6c0d98a991fb206d450d8b2b198e10dc57e882b1ef2207c2c583b116520e543eb80a314fe2c8c2b7918915da0fb41a7813d06ce0da40198169093d005621b81b5036644343eb8fd90146013c00a8a6f14162a845498a9b031a15b47ca881d00ea04f42068a9102ba030454b814f092a135203ac9230eee163c0198587094643a43d486970896089c367806580ea124200ac7d7036a10dc7ec804f013e44342c5801500ca029c7ca83ef103a2b547ba878f2276329407181650066148c0768c6d098e1a941b240a780ca1f5c88681b5036610dc7ec804f0b1600541da80a3142a2874053813d081a057450984cf0182286415d86ed126e0f9c07582e5061a3b0a053c437142a0ed4019903b23ca1c641aa84f114262864285818080cb1f5c88681b5086e3f64027858b002a0ed40c78777014629d45048a791502331c415882f1256019409e840d14ee030453e838b057612541f380eb0f260a04792406594f20ed4019803d02d243a41aa8697044e29f2027d10d144a2a2459f8391018a2aea020cad50e322b7a01eca790e322a0a00aca23150e2b8c6a8882b103e075420a8af50292005455c4003802601340018041009e2b1c0da8a1b007a29fc5948c9d103a3dd43eb81b300ca18e454c404f8082000c01e81b50fae013c5398a0f01b62b3c0538f94809f1f5c01e826f000601040278bd7103a3dd40d980a300ca18e4284404f86ee29c2020c03d0fae0e5c2ba8fad008203b2001c03d04de062c59580030146013a001c18b151209bc3eb83970bc6000c43d8fad0dca0ce405a40a7903a3dd43c780e300cb163c3598453092100f60da803d158e037456d403d836a019401e81b3151a031c547403d817a1f5c01e80a7157a2b8c2a38a75142219b44119143100e1b940518add230211a45698ad9069e10fa053c3b50eee02f40538a73141e0fbc56740a7831e08fc1558a23141215ac1c8866d107e450c1c780a7103a1b9450983530ff60ae40cb403d8f020dc401e8aa7014e154c7e88a0e807b300400186f504f6191433a868106e20d4c83c9065007903761558a1a81b706cc54640c785560ee2053c2ab141901967ec8ad115ca0aac512404f95a22cfc57b8a8923022cca009c04d0026013c70781b70d66090c081919b05460efc1bb9156809f0134009804f00c9027e32686850da1019656d8b0b074a44345948a7f0fa20f940518b2b164648145768399027a2c942c380db06720a1c49387a522a6290c34b870f15fa019428b404f809a004c027809f155901a61c88068813f4434589856b0fa23fc434286650caa09b401e910d162629ec1c880a3059e2c3404f811b15d246243768f66813f0d2c14288b10ed2142c29186e50df22c3c0b38ae8809f0134009804f014e2a9c04f80a78fa2443432a80a715c628441ea8a74814f029c156910d14460e141d487d11fe2) (ReplayFast.packedGroup 6 0x284016808f022e0ec407a810d0a160d3c7bb87d308ee049e1678144821b00b435b8b652292038c1a787d302190286050808e821b3ddc8118153059d028601686b7022e16142d08fd90b2a085c06c80a1091a049c2d588c509d22892050cfd90b0a3544417892b005a02840868f770fa61a5c0a2410da316129a073c4510441001e047811700021f4c016800701ce0d3c1c9841306ce04ec0868aa30256142c09c84770e0e340432a8770825700b47bb81450d2e04ac22441458d9a1b3c322827280b70e4c02d413f828a2ce207ec7b902f61abc27e883d01fa1c8c350813e82cf0e440fa41538c9a33b427b8476827f09cc363413b86d20d74882824682732a5c2898a9a825715842b18b4281eb03641bc80f482470aa45654117822e2b4a08cc3430271045e0478001151e3f6457287d3022e2b7c786847915a9045e7ec8ae50fa60d3c1c9834315c6158453a841306ce298c163409f877a1ef4209408f80023c02046c40d0a7101e6046813480b70d347f940078af6023a000c001000e016c56940078002001c56b400180f206bc000800715d101e6000800700f23f645744079800e000457483bb0fa6048c1ca83dd00f2045c17586f50eb6122203cc00700022ba4091839507761f4c1ee831f02321a2c7c0809f03ba1b443a782cf0eb609d4164906d00f20af2091c00700022ba409185e30d6e00b45768b5f15e2284c55f8a7715de125c2c080b90a1a13ba091c00700022ba409183531551048e000800715d21f4c08c859d0322048c32a86d10d9e1994341869700da0fac2858b65089208dc5f68c1b10122d52052c233014a48da091c001155104665768af514262bdc1908a76821b149416f40bb918e022a05ac1e324b500067038000808f1c6420d40018002001c02d8a7a8053143454040018052001c2d080010092160c0d787c51bca0894183853315f22c3c58688990e32290c25188a8800300a40038047005a01240d78b1316162c3c0008b0d0b060a4c178808b14862b0c4638af907320992000c7070b060bc40088ac31246000403eca4315f1011e0148563000e01241d981af008d01260d78b14808f00c42d08f1d0d2e2fe420588988053001c014802d0ac6011c024807d143e285c2458a1d0a1a106c38c8a15086e02d203ec583005a01f41238b251596125c8d3407d8b0601f48d491a70a1a125c08c407d8766158c2d0810d0a1a046424b80bb060a31c448488c90e32201403e4119827e2c2a086c3b30b06158c2d08bf9083616ac38c88c9100a043424b80bb00fb04ac03e81d71bca0894560410d958e2c2c21b8afc8093012402d8a1680930434190805b1615011e01685630b4228945958b151672125c2c091a70b5a2b44463881f1f2a2cfc3e683e9157500a602380070052012408c805b1629011e2ce8191063a011a08cc3b30eee115c2b1818d006604341c88123144e2fe420d8035118e1a6434d87110231048e2d0850b0a1a144409d812300b62262091c68b0b3a064403681e907fe048c835413b835a2b22086cb1300b70eec1f640498b3a06441278047006616040248b3f021a016c099c50d166504361c685630aee030451388c7103e3de495c83590f150306285851103d22c82024c1910b3a093c0238033047e1ddc1d9810d0092030408dc3b30eee08fc1c68563031a289c5fc841b006a231446388cf0d321c6433587fb103e0ad40a9813b0331030612785a10a16226428680c1069e1f4c50e865320321dc2024c0330b0249ac024410d876606442ce824f008e046c2ce819100da41ac086824f008e00cc2c0838d0ac61a8438381330a16289c8d483cb0fa6285a099c59d032207a440b81238016017208dc2ab144500a6003802901422b440c880d9081a12dc5128b212356126422d405ba3522892014c1910b3a02840238457061e1034005816f00522b3c56083910766160c3bb8563031a016c5fc841b0b5600d434c869b0e26231c08ccf79056a1e242f9844681830e342b1850b04ce49dc1dd8393069e1f4c1be8d3523ea11dc15c86e51a0100a60c8859d0142011c2c1840d001605bc014838d0ac6016c13e85aa80b7099c1dd8393080500a601483bb072647d495e8049a352288a014ca6104ce46a2003c00715a6381c014800714ed00a6003817f005200b457b8aed15e20aa455f81010b3a01242aa8af48093160c3bb8563031a0e94008892315524a640c486550d2e0d6c020c49109ce451a014c00702fe00a41d281010b3a41ac34b803115ee158c5fc8aef0a1a2bc2018c59d020241ac0c8806c8053001c0bf8191081a002c0b782a9157e005e069868b24f200aa003c007002e29d40168adb0052381c572402995be158c01480c1144e110c4638041103e151c1cc8de504ca2b8a014c7070052046457140298b020bc40088abd124600045218ad4802f001c53a800702fe005c0148049079203740b280c115ba2b7c0188fbb144d00a60c881010b3a4034014869700da016a014c101201a1a9421483c1057e0d1406e802902e605e432980cb02361db43b4843d0045046e14e83f50509016e2b18b8100b6030656e850d15bd01b6355844f04ae0b3c13983fd205d005e003801702fd018632a81f2802f0f340c885a102460404806840d002e1a5c5c08563001605bc29c805b97f22b92025cbd71595001e70380068093)) (q (ReplayFast.packedGroup 6 0x17e0208fd9008201640098041004e00b40308adf15e2071c59c83b10eee017c58085e30aaa2cb454185691595018602f8041004e067c042855f0bc602d409f81690116231c2aa881f01bd017e43d8040808f055c8e58339013901067848027804e3f640208aa31532009c5378047154203dc17884371519011e0208027008e00b454e8397016e01dc40e8923148603bc5494047804e3f640208a6f151e2a640138aa30fa6011c55080f705e212ac546404780822a642af802d153a009c43d85e3152603140234041835e009e2d081bb002600b42d08041004e2ba453b8aed15e2383c55f82f117ae2bd440e881f21fe248c4638af725322224513870f01862bba013c0ff1c1e009c358820521fe11d417c807902ca07e409b8ac114f22bf41788b04804f383c07f83c508ca00b402f813b00f20504359859d0cc207e48b881650896221409b802700c22bf48cf8ab080c301841788b05233e2ae2030c18d0b022b4456787770752194c8fe80110f46065c0e2402794f2009c538405f805a1f14131404183c2381c020806100f2147402f81010b3a01c40f54079961604445614071805a04ec2c0857d0a860c641d282a9026a2b3a030c04123c6004c016806100e22c2c0e48ac314f62c545eb83b3103a207c49188c7031204743e286970fb62c22038c02d0a86048c096801305522b040768aa480c3079c0768aa68083381c2aa851d005a04042ce81eb00be01045878a83166e071c2038b3903fe160c03c40418b3a040428e84650b0201845858a7b162a2c4c0ff8011031a1ddc1d98927118e06243d185ab0d2e0102030c0a30202119400983a500e201845958b3f092607fc9028b2110f22ccc55d83d30a5602547d984bf07f60f0419b4061831a16042ce81010eee04b403091fd03a2093494c85ab0d2e139c248844b23621ea443c81dd07a50186051810116522c1424983c100c22c7a09ac1ff00f3075c79640718146040454481e3025a29e41e080618cc205e40b9827100f1017e232802d00be2c3c5418b37080e2ce40e8928080bf04042ce81eb0a3a11942c085ad118a231c491881f00c229ec58a8b1300fa066c1d98c7110020f04059807103da198402f813480c311942c085ad119e1fc44638f79103e231428e83a507a601840c6819903a20b440a88b3e80c32a245438a71251a01843c541eb88ca00b456d8adf15ae29d45728ae3028616041d4818d049a1ddc8fe80110b561a5c020929883cf2b7c56b8ae5025a2b520a1c8cf0fe2231c28e8ad714ea2b940a18ae283c729fc2498a7c83c3001c0008a9083af0e0c0c681d702a2077640e8915226a16ba0ebc2d105a635320aac9271056231c0aa8a2683a30e244638cb5119d073e345909b002d05461d9877702a1044e345802b0226034c81e41c9805a2c3a02ec59d00b9029e1bf80a6838f00b4592411382fa07c2072d19901c903260898002800f0b3400340a38192028a0e2c3a906b506a61d581f680bb064402e4185892e46947ca40458f7a01120c0c3890aba053c028c58500a216aa04ec583013904360868c4282f710e4045409d8752027207ed19901f9058e3dc86b10aae1c8c0a24153892e054a07dc7770a2202a203ac777076a01d407d41579eea248c0aac33f2275054e19285ac82872004101412d94861fbc25440a9806a19ac0544119889e45c207dd13b00121e3a07bc02d16f62a6454e8aa115462a4c0c08a6e81e72ca45678bd7150d037e57e8a7917ae2b02067ca9d0a222a5a062ca9b0a1a2a72009c5a100260b34003826f037502a60c785ab118a3dd446383b517f224ec3c7913b056a196c30e871109d611147d780a9089902d60bd83ad0351021601681531649012e0168b2500962a0a03bc5651531008e07d863e8027004c166800700460f140c88399048623d409681c901fe21c404280cf019201dc12183c5053e1c1c05a8c590416366205ac191025a45aa03bc351217d004e0098351068a050a009c2cd000e09bc00980ff2499004e1668007146a01dc15f82cd000e1f7401180130e0e0f1405a802f049237a205ac157038e0a7c152832b01e501de1668007146a0b3400381430a8a19540118707060604640e6802d078a32f406280b501be0a7c03b818502aa087c17f40f3a0260a3a05ac70706c202d417e91cf02c6212411c4051a2d2231a011c119005a0b3400383c5039a01440a08a3504c6466c011836f06c218d444280f301ee02540e2413b82762a0a04dc09b026907361668007039309bc92640f78e0a1be407b828f10dd071e1b78361227d071689f902c835b2b045218ad080fb01f458a417f8a1a144458c4051878a06441218c79073201444384143859a449c00340b586de02d407b4119859a367400340c794862852062c36f0285027e06380c4800f023c1c980070b0200042d0834f013e1f4c08c84790826069c1b3817f011616ac0bd850b0a221c1c3b88653035a2a5a0bfc8c5118e3dd40bf8ca505f6298c53c41ad96423c3457d41a78ac2158c543417f9542298c537417b827e2a6a0b7c0950cb208ea0a9cafd1e1a2caa09fcaff1e1a2cca095c0d3083d001e08b8001011e001c54e812b07263f640a9834f0fa6104c1b38b3714c604fa09dcb2502762b2a0a9c007150504ee1788b36825716843e68118821b3de416340a18c9a1a0c3684007800e) (q (ReplayFast.packedGroup 6 0x22658780d9161902060038001009201ac01383b30322282450b920503a2022450e850b01b20c02013c38b0ac20ecc2c180b9004e286c5048a17002206340eb815101020b5c0b0406b80920ecc003800100d6022c04c800d1e3a1a5c0c48927103e0aa4082803123122b2427a8b308133001c511831d02d5022e50b8b13001a01e4587406b8172009c0168a09142e288c50f82a9002a283c2768a1c80bb1a2c0368ca907fe4034005805c8093001c00081910172022c0358a89240a2ccc05080b9011601ac5448099009228940038001240a2ccc2c080bb15a203048d440bb817202640038b1507760c7c55d40498172012400340a181b22ce204cc06b0172001c000808b151248145998577074a074404c8b390182289a04cc00700020e2c16680b9094a01fc2908879237612fc1e9408d8172009c3c0802d006616042b08c35046e06145b3408b817201ac59f800701162c5415484f515a1022e05c885915a20aac0d78a2480d7001c0078000802b02ec8c4400f801e02e4013802d15122cac51280a102a5003e05c85630abe2d8a003cedb001e0054003806b0082003407a8a9c80d72a4454d806b154203fc0438a9d081a04e2035ca9b152201045379189103e231c045807915390056076800f801e3b6c53a8015008203d40068ade802b045c56e80c90302023456f400f9db60344007809907221584003804101e203d400683f115e2249c415887923161e3c27183090d2e038c58787d3002a377403540f18b0a001c020800d021a2bbc578829302ce03c2086c00d008215843ba83b1031e481459682c70b2a13a48f8840d242a005c5644099801e034404c8eda802b1f4c65487db0cca005204cc041001a043404c811181ea2a0a086c00714ed02662b08a81021a2a0a007c0d11db6001c00680e9008202e457b8b39240a2ccc007809881a33b6c068800d00820444089c0f5166d044600680410d6e051c03c8acb05522c3a068cedb0222044c003800d008203442b18b3716622bd490382c6822702e459f8edb001a010403c80b91671044676d8041001a041654380791505040e54c8327152103fe54d817b152103f606c802c81f7103425b40f78172158c2ae8b6681e7045c56d832714e903b605c8aa281d302e454440cf81722b92064c50d030102e605c80fd008102e670380b88177207c05d40c3818629ec0ea8b0a818b2b0c8d48a7a8187137452e40b99fb21eaa05ac243072a3ed4161845e8153073450940a18b02120a04dc5a1012b36740dc4091817246245f9408f903e11ba03dc1910aee121420b84a50a421414174807a80f315ec3bc91e9089e10640984077820603a2038c09f0375017e1d88775031a068c09e893680b322140a0404f994a05a40c7837f06760aec0d4404d81a61a4c1ce8f96808f1d94368400d8026003402780471fb22bda023c041001a1adc0d3804f002629dc57a804d0b02115c02382f5035e2afc54880fb00f22bac285850d03d22bba023c041001a004c35b804f15ea013453b81a70b02115c0f081171e1a2b9c1db8437069203bc55f835f023603ec6d9850d008d013e0068fd9001a0164020805f02f6013c0388a89166603041f98a2680e30104009800d0d6e05ec3e980950716069c22b807700f2055c40e89150f16183c0384077808229cc56483f102a9013e0208013001a017c0bd87d3012a01dc2c084e514de2a8c5478a9b151a013c04287a50d2e0fc43ed88c7019e289a042c18d0eea024203bc1af0019017e020800d0d6e069c0098b3f150e2b8c3bb818d07120ecc3e98095159e08fc0d78aa105f60edc1a48171103a23148c4846f023a2cc40598913163d003602f8013001a2bdc0208163011d011e575891503862bba006c01300be2ba40208a770ac60e0c04d810b15ea00345488f0d15ce02140238175157d003602f801300822ba453b809b02162bd42c080ff00ee2afc0ba892322a6290c3878ae7001a2aa204dc05f011d02563458ff102f90216710811280f315843ba85810151017e2d081bb0082367402f407781fe0f14438824301a600ac08982230d5a026c14f405f8082017c3dc80a101c1017e009804100ee017c03c8b1302f600c45864079802601dc02f807905520104567817b00622b2202fc04109ca1684343857b10361f1402f815d05961b447f8852f02fe42ec3ad8ed50b963cd203cc581008229d42b180d102862b8c04585ab023a2b7428581e915b101de009804109ca05f427a8655034e14747ef869700ee2b5c58a83b317f21444936812b161101de0d380410b0201841d2807715122cfc0bd81d1166603042d54077834e01042728bf9031214444938f7900e20934935812b163d01c602081bd150d01865728a75049a2b8a02fc6870f8a40a2020c0271fb20102013c05f0082009c0168061167201c456f8b370276472454140718082009c030805f005a2ce42c2802d00262bc459b838b076a071c09d8a8300223dd44918437034a462c1488b0080c3010402c805f0082009c2c2806116562a2459f801105e23dd45688ca5086e2c1a030c0410fa6004c02f80c9004e1614030808516520edc21b80ef06920134563835f01f636cc58b891502090186020805f004e161403083b7086e03bc1a4835f1b66207448a80f322fe00445394061804e3c3402f858505f629e456a83290021) (ReplayFast.packedGroup 6 0xfe0048005009200140178009007a00fc2c1804d075e2a1c0258a7a809b160c5ac8b570752012e2008526807f01042bd80010ef2027c537403d81d200fc002804101722cfc902800d007a2cca01fc005001201042bd8779000202e404f8aa2801300bc00281150012012c01f811500960ed42c2800114f2069c54385ab17f245241c588c509921a5c07181ef14f608f4875404b8b0a063c000827f0ac60e2402885ab029a052c46288c700c2023a01fc005001200bc53c806b1e1a2a0c0008041009a29cc1c385850992017401f8a80801300bc0028585022a000413f80b901d2158c1c480510b5605340a588c7130a0eb440f914910520024237402f800a0454000827f005e160c025818d0ac60e242d588c5118e207c23784a1231202cc0a6814b00c2009c03481af006b010454d8aa10aee32b401a4069800209fc08a818d0ac60e2446288c7103e11bc250814d02960184034800d0da62c3c0d08b3680d32a540d08aa0804f0004013800480c33dd403a404b800a01840248061009600bc00085830692472c46281a70b550186025802f034e01ca025c0050082012c540800d0221017607a8040809700bc2ae805d10f629ea024c1af14dd00be002802f008202e4006803c805f03a40178004807b03d459c402f8002005405c8b33167206043698aa2800b00f40368005005e160c02585630b5623144638923103e0184034808700f200cc024857700fd01e605c8a43035a46ac50a40698b06158c2d588c51246288c58291a91486091c56740618b06158c2d588c7119e1fc44628923017201e402b88010f2e031403e824680af2c4c582833b0f2d012e0178583007a01b45438561071616ac463881f1ef21e24372804b0066012425285770a4242545c5805702b2064c06c404b80da00140178a870ac2160c2d588c512460182017c03d00da49340748563010a021c0258033005a1294290857700d2231c2d5858500f603b2002c06d007a4934040856307120d2404485830b56231c40f8f7908de12840598149005e021c01a81cb052a02f433286e5011646a456391291932146c56284990009022e7bc82950dca207c2b1846f017a12840a480b3143644a428d87d3023d00be2b185830b56231c40f846f01660d2400083bf0b42288c19391a916522b3c0178243016a1a442ef8731042602bc2a58332811300f4036924d0102158c0428087009600cc01684a50a4215dc8dd8069208e03b2043c001048e0e541f08a26810b02e459f4081a49a020407484370b06282400085a114e6104404a8a7e810301b4543402f8c0a00ba03cca1709522852039c05d14f501b601e85e32499012e05c8581144a46a4568402f805e06e201ec03d16ca000402585830b56231c467881f0fe201b41c4846f094246240598089099e00d44008c9d0cca21845648fb5078d01b601e804b00da2a02017c191077e090c1ca8fb506f6035406682c505620844017406d96ca160c2d588c7103e021c044404b807a03a400a804b101e248405c84bd167d01ae0008a7b072e1f243468a7080c3290c53c405d87520dfc0008443013a2fe4387833914e21a5c18840158172005201ec03d0d6e4932025c24701ee02e40488a24802b0054599403d805a2d7c01e80330b0216ac463881f009600b4019808902f62a0450e83271645012e05c84fb02f6023201ecb5f0002003c2c185ab118a231c491881f0092290c01e837f0752110c04e8bf90e1e1a5c025832301bd012e19c8001062229c45588327141900f65af800f0b0616ac463881f007a0126123804a807b2d7c00785830b5623144918a43007a29e450a832715f900f6007887b16be160c2d588c7103e030a013c10b0081001e03c81c08003009c0038191000200f407e8ade807b0004003859d004e064402e8049007a03cc03682570fa6051202ec001000e16740138191009200f4039805d004e03ca024c00d009100060138007000202e40408061035e01245728a7515ba03cc90286b715c501860138061022a091c0394061804e001c024806b00c102060138007000229d400a8adc80e72af41578ad680c3000405c80411e3a2b5c34b806080d7009c024804100f22b7a024c027142100f606780278102001c01383bb009200040c8859d0fa601ac01e832700e602141558ac6810b0c7c558403d804e01ac2f181a7000e064404080fd0fa6167402483b3150e00f453f807384ae01b40a2403d8b06125c208890914e610dc01e406b8102045401380490b06001c000808b064e01ac12381c70d6e00cc2068073240a2b242028b1880e72b3c2028b1e80d70c9c2b187d30766160c00a8b230d6e2cc40358ac92352021469a850b02fe01cc3d1406b96461adc59889710b06093c1ed806b012e2c62045c081000e009c024858300022a040458a83005a103435b8a7d150e12640b6408b8aba13940bd850d150e106c43d803c81132a1c8c48b308103009c0248583000e00040c881af095e2824040808901b2178c51183f1118e0c542d540898b0600b450d8a1f0bc6288c1788011141e248c21b80c68103282450e9205002a288c50f86b70059009e2d08df9004d01ae1c583b3118a231c4918f790f4a1e8c3c4878b0d361a6438886eb0741009e02483b3000e00040c8806b004e02040068f1d0d2e06244938f791886022412680311501)))) (q (q (ReplayFast.packedGroup 6 0x13e3cd800f801e01140728002808b003c022807f030e3f6403e82a900e10116007804503ca000c2df80550eea4664030808100fa38041ae8369077a0f0c038805d009e01ac882808e808b381c00740338a5a05da007c033162a0084512800f1546000c6ce849c8043003c55181b100b1003e01980590006067c0108ad1001e06da010c033162a02c40198b1500420aa4572402180b2008400140338006016405080198b1e15cc01081ab221e1acc3eb8219085e043c00c80450d9e1a0c1768032814301640018ae50142289425380a78ae61f5c10c858f0d16480c6258edf0c06110406a8357081102860da8058813f00a49228aac8137221411c401da0c60072007c68b001d02363169176802710ac0094051884a004a024c4230025010e218801280770d4c0b74039811a01fa000c0010091004612780db002100ce31381210839008e0d880888043163c08c401580b20184035812d00b9004e04d8b0900a206cc0098aeb013e286453e801523122c6400180510fae1adc58f883f193a02cc562868b1b0e020a009c09f0042005402880130f9e29f40018b1914321fe451d8ac48027008458f8a7d002a20fc05980031632286451d8ac507da1a2c0094021952e00840118533163e008454b802306820afc1c9801514fa3a240a490ad033a04a4590402380a229f43e18023033a2c82011c03300a1008600a805114fa00840a48e89004600ce3e78b1e804729f400a802102923a242998b1e80432a5c02885710046008459080330e0e14a401d403395f601443e78f0d006500860118a9700a229f45a48709163e0084590402380a20d3c0114015903a3dd400a80a1014e014453e800316362c7c6528afb0072010a053c05103662a5a050c81d1eea01440d98a9700a2092c590878f01c601441cb87d500060b643168c50802b01443ea801500a1027e0da8050806706d4019409b81362c8404f8ad905520f94562409f80a2062c590809b813e2b14157809a813f014455787d10caa480c001409b943200dc04d8b1f14fa014401c8002813701440d88a968087010c02840378006026c3e286870d8e1914326809b0f8a00dc6e386f506c2039a04ec05700d6053c03d409b8f8a026c01b800281371bd437e82ce80ef46247d08432800b01dc02a800500061adc038805d00d60abc156807f00fa02fc0ec86e503a6029c42e84a880ef025c02a402d86921f4c1df851907b900262b9844f001100a66ce8002804f009c01683b30051009e1d483a5004d001e001800700ee064404c80d900f50266902805680ef01dc03540078006015435b8006812f02240174077811e01dc001840d039d01de047809700fa01dc0014097811e06bc038806d855201fa01ec069007a01e4902806c812701ac902807a812313dc21a86fa802b0054001404380862c82047c005005d01162b9847d1895008e29480448033064c01182b30036024c426837506c6006433288c0811b0aa403e408b8c0613ca000c00101f102260008108810f0004689408580022d02040c001153d01fe0008acc80fb0004570407b80022cba03cc001184d01d60008b7880e700045ba407180022c42036c001185101ae0008af280d30004609406180022cd202ec001160501660008b3c80af0004542405580022cea028c001163901360008ab6809700045e8404980022e22020c001176100fe0008bb8807b00045ad403580022f4a017c001144100b60008bfc8053000461540278002302a010c3b50b16035c493882b14ce068c3878054802b148c62640038002000a009c35d206100460af825f04c239ea007c0d318950036006800117b900360008a5f14920aa452740098b1e1562002c1bf0003004c004800d00820014000807715e10026004800f004200441908583002a00142d08abf15da46ac2028809103e2bac33288c7195210344448aee8043003c0048583002a4934002801115ea2afc35b91a7092e2bb200ad24d000a091c0078009002a021c285850d0a2202a45778aeb064207a45764015800a493400080b715e9004600280a8801f001453b400981722bdc002c005001e004400480150082000403b80410a1607a402c8000802b003c0008011001248140208077001a2cb2004c00f001200140208015001a044a00ad26b1662144c2654011801e0104000800d00ee2a0a007c00f01360002007c00f001200142858001005a00cc2888015004200441938b170ca6009c56382af10122c2c33286b30fa61b22013c001004e2c2c1ca84371f3e3c4457e402780020f8c70781028023002400780050a1600b40198511002a00842c1800114360bc40088a0f02ae383c505402196520c9c5114015805a00cc2c18a09150e29fc53e8411092e0c1453988c51246194c52182ef14f210dc53d400f80120014000800f01d2021400a8033004202e407d40158172030409940098012005435b8040802b00241cb800500021f242f1868d004e005435b802d156900562868015143a0c9c35b8b22804f00242f1800500521adc0168a8280134934020857b0ef200042d08070800b0004002802f001200f43bb8583007e06342b183890b562314463881f08de46240598027009601241d782bb17f21fec34b823d10de00d2025c5830ac616ac463881f23123de40208057100200343cb8b0d015a2c3a024c1af1525) (ReplayFast.packedGroup 5 0x560d88000801b16dc000400580063f3c000c04d00020f340064001801a00741a88019000a005432a805b072609bc3e9841300ae04bc367826d06ce1a5c214876905fa0d940a48e89103e249c4158001010e016489d807321d201d200ec019000a00543328655001a0d4c3e98057072215bc00e87690ede1b943c6891f0b623a2404e85210021007632a87d30d9e0054315801d04e6000a00ec72500210066010801900e20d2c00a8655086e0114001401980420d2c00a86650caa00b40178001012e17640ca8023004e0edc21b801d04ba006444892370075009e02b802d012e2c4c03c807700d1008e01680970fa600f2010c02100020e4c0dd402181de01c200acff10fa6003600081ba800f1d8c0234001805a00bc0d7802d005e013c010800d00020174521800700c1000600680050002015c1c8804f0052009c19c892d0fe20f4c0384001801a00a40758001004600b40178015035e08cc0ed8071005200e2000c001000e012a000c02d005e00340028057002a06bc0278029008200d452189270a9e0002011c6550099005600a802d005e06bc014807100fa000c015806c802b00b40178023035e00340188071000e0052018c7b901c2182c7f84023805a00bc011817d0005008e0148023000100b60168081004637e2016c19f1f15006629783ea801b0064283801100063674016803100190116139820f014900c601880188047001c00840198032015c04980228033006402280708047008c08a806a804700bc011805480d7023c035807b006e015203dc09900f5017e77580511dd100fe02480131cc10006000803e808b06ec022808f078203740bc8173000600a408080071e3a032c8438579000101160dd802d878200b404780a301ba0b840ad868b000500b600181c101a604040e7857902f9007632a80ef06be1f4c1db822f0e663fc4198832f0ede1da436785bd097100660d7808e802300640308045003a01740088f0d0101004600c804500c2007402e8a43124e3de440f80030022216402a81af00ae134c3328057072215bc001808f033606640598f190139007621b801180320184001807f003a02240d78057010a0154040838d0ade1624022805f076e00b41a4807d0fa603bc23c835f00d636cc083801080bf0064022801d035e02040308f0d00b90046166823f076a1dd42b7838d0106059489d805f126e20ac0088f790f26199416b878c810709741988127053a022c23f401d803201fc00c8003003a025403e401d855600ba00cc0030ae6163c3ea8083015606d405381b300320074628908700363aa410e40198032000a053c0a7000502860c8863f036d)) (q (ReplayFast.packedGroup 4 0x3e72a80491ca5003602180131d423c948678830800b001c00087650ec63d3401580010eca009c3b1800b000a00043b287631ead002e0378024800f000c010802b002200b401380072282007c00d924f210e00cc050842c800f001c000400580a2002a000c003004e00ac0008019089e00a40324001804e00ac0008885047200d400281b7013e2832002c027005600040018035005a026c0078037155a2acc55c8023002e1b443678b4f0ace005433286970c8e2a2a000c06f004e44ac0008004801701247364001801a00ac016802707ae00e400d91410016000201cc02b005a009c1eb8021083a421c2ef85d70066018c216400d805600b401383d7006a003484380a100650036013802d0072006c86c926f001a1da201cc02b005a009c1eb888503060244318801b081245042ec803900020494027873c80730dcc1b681de806b00ac008402f806a017c00980431dcd009684386ce800300bc0008053081217642eb8025096100d67248e470092392a004ce69007e396a000c009000100ce628800080633134000402f98960002016c529000100ae29180008053163c00040278a5a0002011c7d1000100862b98000803b00740108e63009239aa010c01300a23d5200ecf4b1cba010c7a240198002163c01983570ae61afc76f92831895) (q (ReplayFast.packedGroup 1 0x1d8c3b286cf000e00043b2802b004e1d8c005808d005e22143a8801d000a123c3ae800d0bde17b400480431e85003630c800d001e186431d905500cd) (ReplayFast.packedGroup 0 0x23000200c400140018002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35552 : (runProg 6 (evenMask 217) (s35552,get4 s35552 0) p35552).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h20 h24 h56 h64 h76 h78 h80 h88 h99 h103 h104 h120 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s35552 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3373,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z958 u20 20),Z4671,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1758,Z5542,Z1758,Z1758⟩,⟨(R u113 Z2550 113),(R Z6650 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),Z3620,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u24 Z1149 24),(R (R (R Z4914 u12 12) u76 76) u78 78),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R Z1974 u104 104),Z6030,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u120 Z2771 120),Z6987,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u103 Z335 103),Z3847,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1358,(R (R Z4996 u12 12) u76 76),Z1358,Z1358⟩,⟨(R u99 Z2232 99),Z6206,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R u124 Z2985 124),(R Z7514 u104 104),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4114 u12 12) u76 76),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1502 29),(R Z5316 u20 20),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2383 45),Z6432,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3158⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3454,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1019,(R (R Z4746 u12 12) u76 76),Z1019,Z1019⟩,⟨Z1829,Z5701,Z1829,Z1829⟩,⟨(R u49 Z2590 49),Z6681,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z193 u76 76),Z3710,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R Z1196 u88 88),(R (R Z4935 u12 12) u76 76),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2083,Z6078,Z2083,Z2083⟩,⟨(R (R Z2812 u39 39) u56 56),(R Z7129 u104 104),(R (R Z2812 u39 39) u56 56),(R (R Z2812 u39 39) u56 56)⟩⟩,⟨⟨(R u24 Z363 24),Z3879,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1394,(R (R Z5020 u12 12) u76 76),Z1394,Z1394⟩,⟨(R u124 Z2271 124),Z6252,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R Z3024 u60 60),Z7586,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z742,Z4206,Z742,Z742⟩,⟨Z1553,(R Z5341 u20 20),Z1553,Z1553⟩,⟨Z2435,Z6514,Z2435,Z2435⟩,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3500,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1065,Z4801,Z1065,Z1065⟩,⟨Z1858,(R Z5950 u64 64),Z1858,Z1858⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R Z6740 u104 104),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z267,Z3741,Z267,Z267⟩,⟨(R u93 Z1286 93),(R (R Z4954 u12 12) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2158,Z6118,Z2158,Z2158⟩,⟨(R u120 Z2868 120),Z7216,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u65 Z441 65),Z4030,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1440,(R Z5068 u78 78),Z1440,Z1440⟩,⟨(R u109 Z2315 109),Z6352,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3080 124),(R Z7741 u104 104),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u80 (R (R Z829 u76 76) u78 78) 80),(R Z4306 u20 20),(R u80 (R (R Z829 u76 76) u78 78) 80),(R u80 (R (R Z829 u76 76) u78 78) 80)⟩,⟨(R u93 Z1591 93),(R Z5375 u20 20),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2493 49),Z6552,(R u49 Z2493 49),(R u49 Z2493 49)⟩,(R u120 Z3299 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3572,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1111 24),Z4857,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1940,(R Z5998 u104 104),Z1940,Z1940⟩,⟨(R u113 Z2720 113),(R Z6860 u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3795,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1328,(R (R Z4974 u12 12) u76 76),Z1328,Z1328⟩,⟨Z2187,Z6160,Z2187,Z2187⟩,⟨(R u113 Z2939 113),(R Z7319 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4074 u12 12) u76 76),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1486 93),(R Z5163 u78 78),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2332 45),Z6390,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 Z3096 124),(R Z7829 u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z923,Z4430,Z923,Z923⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5430,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2514 113),(R Z6614 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3385,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z967,(R (R (R Z4733 u12 12) u76 76) u78 78),Z967,Z967⟩,⟨(R Z1762 u97 97),Z5576,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2554 113),Z6656,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z3637,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u24 Z1154 24),(R (R (R Z4920 u12 12) u76 76) u78 78),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u103 (R u99 Z2016 99) 103),Z6046,(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨(R u120 Z2775 120),Z7029,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u103 Z342 103),Z3855,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1364,(R (R Z5002 u12 12) u76 76),Z1364,Z1364⟩,⟨Z2238,Z6216,Z2238,Z2238⟩,⟨Z2991,(R Z7523 u104 104),Z2991,Z2991⟩⟩,⟨⟨Z564,(R (R Z4119 u12 12) u76 76),Z564,Z564⟩,⟨(R u29 Z1506 29),(R Z5322 u20 20),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2395 45),Z6440,(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R Z3181 u64 64)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3460,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1029,(R Z4757 u78 78),Z1029,Z1029⟩,⟨Z1833,Z5745,Z1833,Z1833⟩,⟨(R u113 Z2605 113),(R Z6688 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3719,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u24 Z1203 24),(R (R (R Z4939 u12 12) u20 20) u76 76),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u109 Z2116 109),Z6086,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u120 Z2818 120),Z7152,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u24 Z372 24),Z3883,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1404,(R (R Z5027 u12 12) u76 76),Z1404,Z1404⟩,⟨(R u124 Z2280 124),(R Z6264 u104 104),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u124 Z3030 124),Z7614,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u80 Z756 80),Z4246,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1557 29),(R Z5350 u20 20),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2457 u16 16),Z6524,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3242⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3506,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1082 93),Z4808,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1870 u104 104),Z5960,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u120 Z2661 120),(R Z6771 u104 104),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z276,Z3761,Z276,Z276⟩,⟨(R u93 Z1299 93),(R (R Z4959 u12 12) u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2173,Z6132,Z2173,Z2173⟩,⟨(R u120 (R Z2888 u88 88) 120),(R Z7226 u64 64),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z459,Z4047,Z459,Z459⟩,⟨(R u124 Z1446 124),(R (R Z5079 u20 20) u78 78),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2319 109),Z6364,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3084 124),(R Z7753 u64 64),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4322,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1595 93),(R Z5383 u20 20),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2497 49),Z6560,(R u49 Z2497 49),(R u49 Z2497 49)⟩,(R u124 Z3303 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3585,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1128,Z4887,Z1128,Z1128⟩,⟨Z1947,Z6006,Z1947,Z1947⟩,⟨Z2743,Z6871,Z2743,Z2743⟩⟩,⟨⟨Z321,Z3811,Z321,Z321⟩,⟨Z1341,(R (R Z4980 u12 12) u76 76),Z1341,Z1341⟩,⟨Z2199,(R Z6168 u64 64),Z2199,Z2199⟩,⟨Z2953,Z7356,Z2953,Z2953⟩⟩,⟨⟨Z531,(R (R Z4082 u12 12) u76 76),Z531,Z531⟩,⟨(R u93 Z1490 93),(R Z5182 u78 78),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2336 45),(R Z6400 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u124 Z3100 124),Z7846,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z927,Z4510,Z927,Z927⟩,⟨Z1733,Z5438,Z1733,Z1733⟩,⟨Z2522,(R Z6622 u104 104),Z2522,Z2522⟩,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3413,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z979,(R (R Z4737 u12 12) u76 76),Z979,Z979⟩,⟨(R u103 (R u99 Z1798 99) 103),Z5591,(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨(R u113 Z2558 113),Z6664,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z180,Z3672,Z180,Z180⟩,⟨Z1164,(R (R Z4924 u12 12) u76 76),Z1164,Z1164⟩,⟨(R (R u103 Z2027 103) u104 104),Z6058,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2779,(R Z7087 u104 104),Z2779,Z2779⟩⟩,⟨⟨(R u103 Z346 103),Z3866,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1370,(R (R Z5007 u12 12) u76 76),Z1370,Z1370⟩,⟨Z2247,Z6228,Z2247,Z2247⟩,⟨Z3011,(R Z7541 u104 104),Z3011,Z3011⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4155 u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1510 29),(R Z5329 u20 20),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2411 109),Z6494,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3205⟩⟩,⟨⟨⟨Z35,Z3467,Z35,Z35⟩,⟨(R Z1036 u88 88),(R Z4767 u78 78),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1837,Z5773,Z1837,Z1837⟩,⟨(R u113 (R u99 Z2615 99) 113),(R Z6700 u64 64),(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩⟩,⟨⟨Z244,Z3729,Z244,Z244⟩,⟨(R (R u24 (R Z1223 u20 20) 24) u56 56),(R (R (R Z4943 u12 12) u20 20) u76 76),(R (R u24 (R Z1223 u20 20) 24) u56 56),(R (R u24 (R Z1223 u20 20) 24) u56 56)⟩,⟨(R Z2133 u97 97),Z6094,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u120 Z2822 120),(R Z7169 u64 64),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u80 Z384 80),(R (R Z3975 u12 12) u76 76),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1409,(R (R Z5040 u12 12) u76 76),Z1409,Z1409⟩,⟨(R u45 Z2297 45),Z6274,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z3034 124),(R Z7696 u64 64),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u80 Z812 80),(R Z4253 u20 20),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u29 Z1567 29),(R Z5358 u20 20),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6532 u64 64),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3261⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3545,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1096 24),Z4824,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u109 Z1905 109),Z5974,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u124 Z2669 124),(R Z6805 u64 64),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z286,Z3765,Z286,Z286⟩,⟨Z1310,(R (R Z4965 u12 12) u76 76),Z1310,Z1310⟩,⟨Z2178,Z6144,Z2178,Z2178⟩,⟨(R u120 (R (R Z2892 u88 88) u104 104) 120),(R Z7256 u64 64),(R u120 (R (R Z2892 u88 88) u104 104) 120),(R u120 (R (R Z2892 u88 88) u104 104) 120)⟩⟩,⟨⟨(R Z481 u12 12),(R (R Z4055 u12 12) u76 76),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u124 Z1454 124),(R Z5104 u78 78),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u109 Z2323 109),Z6374,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3088 124),(R Z7767 u64 64),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4362,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u24 Z1617 24),(R Z5403 u20 20),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2503 49),(R Z6567 u64 64),(R u49 Z2503 49),(R u49 Z2503 49)⟩,(R u124 (R u120 Z3307 120) 124)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3595,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1141,(R (R (R (R Z4905 u12 12) u20 20) u76 76) u78 78),Z1141,Z1141⟩,⟨Z1956,Z6014,Z1956,Z1956⟩,⟨(R Z2756 u56 56),(R Z6877 u64 64),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R Z325 u39 39),Z3821,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1348,(R (R Z4985 u12 12) u76 76),Z1348,Z1348⟩,⟨Z2212,Z6182,Z2212,Z2212⟩,⟨(R Z2968 u60 60),Z7390,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R Z537 u12 12),(R (R Z4093 u12 12) u76 76),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1494 93),Z5225,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2356 109),Z6412,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u124 Z3104 124)⟩,⟨⟨Z931,Z4583,Z931,Z931⟩,⟨Z1737,Z5464,Z1737,Z1737⟩,⟨(R u49 Z2526 49),Z6630,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3427,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z986,(R (R Z4741 u12 12) u76 76),Z986,Z986⟩,⟨(R u103 (R u99 Z1809 99) 103),Z5616,(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨(R u49 Z2577 49),Z6674,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z189 u76 76),Z3694,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1191,(R (R Z4928 u12 12) u76 76),Z1191,Z1191⟩,⟨Z2048,(R Z6070 u104 104),Z2048,Z2048⟩,⟨Z2802,(R Z7106 u64 64),Z2802,Z2802⟩⟩,⟨⟨(R u24 Z356 24),Z3875,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1382,(R (R Z5014 u12 12) u76 76),Z1382,Z1382⟩,⟨(R (R Z2267 u12 12) u60 60),Z6240,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨Z3018,(R (R Z7545 u64 64) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R Z694 u16 16),(R Z4186 u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1531 93),(R Z5335 u20 20),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2421 109),Z6506,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3209⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3493,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1040 u88 88),(R Z4789 u20 20),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u99 Z1848 99),(R Z5922 u104 104),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z6712 u64 64),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z261,Z3735,Z261,Z261⟩,⟨Z1254,(R (R (R Z4950 u12 12) u20 20) u76 76),Z1254,Z1254⟩,⟨Z2151,Z6106,Z2151,Z2151⟩,⟨(R u103 Z2830 103),Z7185,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u1 Z408 1),Z3991,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1413,(R (R Z5046 u12 12) u76 76),Z1413,Z1413⟩,⟨(R u45 Z2305 45),Z6284,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3042,(R Z7726 u64 64),Z3042,Z3042⟩⟩,⟨⟨(R u80 (R (R Z825 u76 76) u78 78) 80),(R Z4266 u20 20),(R u80 (R (R Z825 u76 76) u78 78) 80),(R u80 (R (R Z825 u76 76) u78 78) 80)⟩,⟨(R u93 Z1581 93),(R Z5368 u20 20),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2482 u104 104),Z6544,(R Z2482 u104 104),(R Z2482 u104 104)⟩,(R u124 (R u120 Z3295 120) 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3555,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1105,Z4837,Z1105,Z1105⟩,⟨Z1927,Z5986,Z1927,Z1927⟩,⟨(R u124 Z2674 124),(R Z6838 u64 64),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R Z295 u78 78),Z3773,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1321,(R (R Z4969 u12 12) u76 76),Z1321,Z1321⟩,⟨Z2183,Z6152,Z2183,Z2183⟩,⟨(R u113 Z2927 113),Z7307,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z4066 u12 12) u76 76),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u29 Z1477 29),(R Z5136 u78 78),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2328 109),Z6382,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3092 124),(R Z7810 u104 104),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R Z907 u20 20),Z4395,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u80 Z1648 80),Z5421,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2508 113),(R Z6606 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3317⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3615,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R Z1145 u88 88),(R (R (R Z4909 u12 12) u76 76) u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1969,Z6022,Z1969,Z1969⟩,⟨(R u120 Z2764 120),(R Z6900 u64 64),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u103 Z330 103),Z3830,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1354,(R (R Z4991 u12 12) u76 76),Z1354,Z1354⟩,⟨(R u99 Z2224 99),Z6194,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R u124 Z2976 124),Z7497,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z555,(R (R Z4099 u12 12) u76 76),Z555,Z555⟩,⟨(R u93 Z1498 93),Z5298,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2361 109),Z6424,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z936,Z4615,Z936,Z936⟩,⟨Z1752,Z5531,Z1752,Z1752⟩,⟨(R u49 Z2530 49),Z6638,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3375,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z959 u20 20),Z4687,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1759 u97 97),Z5549,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2551 113),(R Z6651 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z163 u12 12),Z3632,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u24 Z1151 24),(R (R (R Z4915 u12 12) u76 76) u78 78),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1975,Z6034,Z1975,Z1975⟩,⟨(R u120 Z2772 120),(R Z6991 u64 64),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u103 Z336 103),Z3850,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1359,(R (R Z4997 u12 12) u76 76),Z1359,Z1359⟩,⟨(R u99 Z2233 99),Z6210,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R u124 Z2986 124),Z7517,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4115 u12 12) u76 76),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1503 29),(R Z5317 u20 20),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2385 45),Z6434,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3175⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3455,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1023,(R (R Z4749 u12 12) u76 76),Z1023,Z1023⟩,⟨Z1830,Z5710,Z1830,Z1830⟩,⟨(R u113 Z2602 113),Z6682,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z194,Z3715,Z194,Z194⟩,⟨(R Z1197 u88 88),(R (R Z4936 u12 12) u76 76),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u45 Z2084 45),Z6080,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 Z2815 120),Z7130,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u24 Z365 24),Z3880,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1395,(R (R Z5022 u12 12) u76 76),Z1395,Z1395⟩,⟨(R u124 Z2274 124),Z6254,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3026 124),(R Z7587 u64 64),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R Z747 u16 16),Z4215,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1554 29),(R Z5342 u20 20),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2440,Z6516,Z2440,Z2440⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3501,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1070 93),Z4802,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1859,Z5954,Z1859,Z1859⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z6741,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z270,Z3756,Z270,Z270⟩,⟨(R u93 Z1287 93),(R (R Z4955 u12 12) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2159,Z6120,Z2159,Z2159⟩,⟨(R u120 Z2871 120),Z7217,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u65 Z446 65),Z4042,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1441,(R Z5071 u78 78),Z1441,Z1441⟩,⟨(R u109 Z2316 109),Z6358,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3081 124),(R Z7745 u104 104),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4310 u20 20),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1592 93),(R Z5376 u20 20),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2494 49),Z6554,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3300⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3575,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1114,Z4859,Z1114,Z1114⟩,⟨Z1941,(R Z6000 u104 104),Z1941,Z1941⟩,⟨Z2731,(R Z6861 u104 104),Z2731,Z2731⟩⟩,⟨⟨Z300,Z3797,Z300,Z300⟩,⟨Z1329,(R (R Z4977 u12 12) u76 76),Z1329,Z1329⟩,⟨Z2188,Z6162,Z2188,Z2188⟩,⟨Z2942,Z7321,Z2942,Z2942⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (R Z4075 u12 12) u76 76),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u93 Z1487 93),(R Z5164 u78 78),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2333 45),Z6392,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u124 Z3097 124),(R Z7831 u64 64),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z924,Z4447,Z924,Z924⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5432,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2517 113),(R Z6616 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3388,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z968,(R (R Z4734 u12 12) u76 76),Z968,Z968⟩,⟨(R Z1763 u97 97),Z5580,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2555 113),Z6658,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z3639,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨(R u24 Z1155 24),(R (R (R Z4921 u12 12) u20 20) u76 76),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u103 (R u99 Z2020 99) 103),Z6048,(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,⟨(R u120 Z2776 120),Z7042,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z343,Z3856,Z343,Z343⟩,⟨Z1366,(R (R Z5003 u12 12) u76 76),Z1366,Z1366⟩,⟨Z2242,Z6218,Z2242,Z2242⟩,⟨Z2992,(R Z7530 u64 64),Z2992,Z2992⟩⟩,⟨⟨Z618,(R (R Z4126 u20 20) u78 78),Z618,Z618⟩,⟨(R u29 Z1507 29),(R Z5326 u20 20),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2398 45),Z6444,(R u45 Z2398 45),(R u45 Z2398 45)⟩,(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3462,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1030,(R Z4758 u78 78),Z1030,Z1030⟩,⟨Z1834,Z5746,Z1834,Z1834⟩,⟨(R u113 Z2612 113),Z6690,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3722,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1204 24),(R (R (R Z4940 u12 12) u20 20) u76 76),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u109 Z2121 109),Z6088,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 (R u103 Z2819 103) 120),Z7156,(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨(R Z375 u16 16),Z3885,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1406,(R (R Z5028 u12 12) u76 76),Z1406,Z1406⟩,⟨(R u124 Z2282 124),Z6268,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R u124 Z3031 124),(R Z7617 u64 64),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u80 Z757 80),Z4247,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1564 29),(R Z5351 u20 20),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6526,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3258⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3525,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1083 93),Z4814,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1871,Z5962,Z1871,Z1871⟩,⟨(R u124 Z2663 124),Z6773,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z277,Z3762,Z277,Z277⟩,⟨Z1304,(R (R Z4960 u12 12) u76 76),Z1304,Z1304⟩,⟨Z2175,(R Z6138 u104 104),Z2175,Z2175⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),Z7246,(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨Z465,(R (R (R Z4050 u12 12) u76 76) u78 78),Z465,Z465⟩,⟨(R u124 Z1448 124),(R (R Z5086 u20 20) u78 78),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u109 Z2320 109),(R Z6370 u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3085 124),Z7757,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4330,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1604,(R Z5388 u20 20),Z1604,Z1604⟩,⟨(R u49 Z2499 49),Z6564,(R u49 Z2499 49),(R u49 Z2499 49)⟩,(R u120 Z3304 120)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3586,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1131,Z4888,Z1131,Z1131⟩,⟨Z1948,Z6008,Z1948,Z1948⟩,⟨Z2752,Z6872,Z2752,Z2752⟩⟩,⟨⟨(R Z322 u39 39),Z3813,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1345,(R (R Z4981 u12 12) u76 76),Z1345,Z1345⟩,⟨Z2205,Z6170,Z2205,Z2205⟩,⟨Z2964,(R Z7371 u104 104),Z2964,Z2964⟩⟩,⟨⟨Z532,(R (R Z4083 u12 12) u76 76),Z532,Z532⟩,⟨(R u93 Z1491 93),(R Z5192 u78 78),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2337 45),Z6406,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u124 Z3101 124),(R Z7848 u64 64),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z928,Z4527,Z928,Z928⟩,⟨Z1734,Z5441,Z1734,Z1734⟩,⟨(R u49 Z2523 49),(R Z6624 u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3331⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3417,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z980,(R (R Z4738 u12 12) u76 76),Z980,Z980⟩,⟨(R u99 Z1799 99),Z5603,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2574,Z6666,Z2574,Z2574⟩⟩,⟨⟨Z183,Z3675,Z183,Z183⟩,⟨Z1167,(R (R Z4925 u12 12) u76 76),Z1167,Z1167⟩,⟨Z2041,Z6060,Z2041,Z2041⟩,⟨Z2780,Z7096,Z2780,Z2780⟩⟩,⟨⟨Z347,Z3868,Z347,Z347⟩,⟨Z1376,(R (R Z5010 u12 12) u76 76),Z1376,Z1376⟩,⟨Z2253,(R Z6230 u64 64),Z2253,Z2253⟩,⟨Z3012,(R Z7542 u104 104),Z3012,Z3012⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4163 u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1527 93),(R Z5330 u20 20),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2412 109),Z6496,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3206⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3488,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1037 u88 88),Z4774,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1838,Z5788,Z1838,Z1838⟩,⟨(R u113 Z2616 113),Z6704,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z247,Z3730,Z247,Z247⟩,⟨(R (R u24 (R Z1224 u20 20) 24) u56 56),(R (R (R Z4945 u12 12) u20 20) u76 76),(R (R u24 (R Z1224 u20 20) 24) u56 56),(R (R u24 (R Z1224 u20 20) 24) u56 56)⟩,⟨Z2136,Z6096,Z2136,Z2136⟩,⟨(R u120 (R u103 Z2823 103) 120),Z7174,(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨(R u80 Z390 80),(R Z3979 u78 78),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1410,(R (R Z5041 u12 12) u76 76),Z1410,Z1410⟩,⟨(R u45 Z2299 45),Z6276,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3035 124),(R (R Z7711 u64 64) u104 104),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u80 Z813 80),(R Z4254 u20 20),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1568 29),(R Z5361 u20 20),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u80 Z2471 80),(R Z6538 u104 104),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3546,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1098 24),Z4825,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5976,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u124 (R u120 Z2671 120) 124),Z6808,(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨Z289,Z3767,Z289,Z289⟩,⟨Z1311,(R (R Z4966 u12 12) u76 76),Z1311,Z1311⟩,⟨Z2179,Z6146,Z2179,Z2179⟩,⟨Z2893,(R (R Z7271 u64 64) u104 104),Z2893,Z2893⟩⟩,⟨⟨(R Z483 u12 12),(R (R (R Z4058 u12 12) u20 20) u76 76),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u124 Z1457 124),(R Z5105 u78 78),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u109 Z2324 109),Z6376,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3089 124),(R (R Z7802 u64 64) u104 104),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z883,Z4366,Z883,Z883⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5411 u20 20),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2504 49),(R Z6568 u64 64),(R u49 Z2504 49),(R u49 Z2504 49)⟩,(R u124 (R u120 Z3308 120) 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3596,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1142 u88 88),(R (R (R Z4906 u12 12) u76 76) u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1957,Z6016,Z1957,Z1957⟩,⟨(R Z2757 u56 56),(R Z6880 u64 64),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z326 u39 39),Z3823,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1349,(R (R Z4986 u12 12) u76 76),Z1349,Z1349⟩,⟨(R u99 Z2217 99),Z6184,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R Z2970 u60 60),(R Z7396 u64 64),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z550,(R (R Z4094 u12 12) u76 76),Z550,Z550⟩,⟨(R u93 Z1495 93),Z5237,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2357 109),(R Z6418 u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3105⟩,⟨⟨Z932,Z4587,Z932,Z932⟩,⟨Z1749,Z5493,Z1749,Z1749⟩,⟨(R u49 Z2527 49),Z6632,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3430,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z988,(R (R Z4742 u12 12) u76 76),Z988,Z988⟩,⟨(R u103 (R u99 Z1810 99) 103),Z5652,(R u103 (R u99 Z1810 99) 103),(R u103 (R u99 Z1810 99) 103)⟩,⟨(R u49 Z2579 49),Z6676,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z190,Z3696,Z190,Z190⟩,⟨Z1192,(R (R Z4930 u12 12) u76 76),Z1192,Z1192⟩,⟨(R (R Z2053 u39 39) u56 56),(R Z6072 u104 104),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨Z2805,(R Z7120 u104 104),Z2805,Z2805⟩⟩,⟨⟨Z357,Z3876,Z357,Z357⟩,⟨Z1383,(R (R Z5015 u12 12) u76 76),Z1383,Z1383⟩,⟨(R (R Z2268 u12 12) u60 60),Z6242,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨(R Z3021 u60 60),(R Z7551 u64 64),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4190 u20 20),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1533 93),(R Z5338 u20 20),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6508,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3211⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3495,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1041 u88 88),(R Z4790 u20 20),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u99 Z1852 99),Z5926,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6713,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z262,Z3737,Z262,Z262⟩,⟨(R u29 Z1255 29),(R (R (R Z4951 u12 12) u20 20) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2152,Z6108,Z2152,Z2152⟩,⟨Z2831,Z7186,Z2831,Z2831⟩⟩,⟨⟨(R u1 Z414 1),Z3994,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1414,(R (R Z5049 u12 12) u76 76),Z1414,Z1414⟩,⟨(R u45 Z2312 45),Z6288,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3043,(R Z7729 u64 64),Z3043,Z3043⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R Z4270 u20 20),(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u93 Z1582 93),(R Z5371 u20 20),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2490 49),Z6546,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u124 Z3296 124)⟩⟩,⟨⟨⟨Z88,Z3559,Z88,Z88⟩,⟨(R u24 Z1106 24),Z4839,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1930,Z5988,Z1930,Z1930⟩,⟨(R u49 Z2682 49),Z6845,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z296,Z3774,Z296,Z296⟩,⟨Z1322,(R (R Z4970 u12 12) u76 76),Z1322,Z1322⟩,⟨Z2184,Z6154,Z2184,Z2184⟩,⟨(R u113 Z2928 113),(R Z7312 u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z4067 u12 12) u76 76),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u29 Z1483 29),(R Z5143 u78 78),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2329,Z6384,Z2329,Z2329⟩,⟨(R u124 Z3093 124),(R (R Z7814 u64 64) u104 104),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z920,Z4402,Z920,Z920⟩,⟨(R u80 Z1651 80),Z5422,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 Z2510 113),(R Z6608 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3318⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3616,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1146,(R (R (R Z4910 u12 12) u76 76) u78 78),Z1146,Z1146⟩,⟨(R Z1971 u104 104),Z6024,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2768,Z6948,Z2768,Z2768⟩⟩,⟨⟨Z332,Z3842,Z332,Z332⟩,⟨Z1355,(R (R Z4992 u12 12) u76 76),Z1355,Z1355⟩,⟨Z2225,Z6196,Z2225,Z2225⟩,⟨Z2978,Z7498,Z2978,Z2978⟩⟩,⟨⟨Z556,(R (R Z4101 u12 12) u76 76),Z556,Z556⟩,⟨(R u93 Z1499 93),Z5302,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2363 109),Z6426,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z953,Z4618,Z953,Z953⟩,⟨Z1753,Z5532,Z1753,Z1753⟩,⟨(R u49 Z2531 49),Z6640,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3382,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z960 u20 20),Z4691,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1760 u97 97),Z5550,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u113 Z2552 113),(R Z6652 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3633,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u24 Z1152 24),(R (R (R Z4916 u12 12) u76 76) u78 78),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R Z1976 u104 104),Z6036,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u120 Z2773 120),(R (R Z7015 u64 64) u104 104),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z340,Z3852,Z340,Z340⟩,⟨Z1360,(R (R Z5000 u12 12) u76 76),Z1360,Z1360⟩,⟨Z2234,Z6212,Z2234,Z2234⟩,⟨(R u124 Z2987 124),Z7520,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4117 u12 12) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1504 29),(R Z5318 u20 20),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2386 45),Z6436,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3176⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3456,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1024,(R (R Z4750 u12 12) u76 76),Z1024,Z1024⟩,⟨Z1831,Z5723,Z1831,Z1831⟩,⟨(R u113 Z2603 113),Z6683,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3716,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1198 u88 88),(R (R (R Z4937 u12 12) u20 20) u76 76),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2110 109),Z6082,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 (R u103 Z2816 103) 120),(R Z7145 u104 104),(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨Z366,Z3881,Z366,Z366⟩,⟨Z1400,(R (R Z5023 u12 12) u76 76),Z1400,Z1400⟩,⟨(R u124 Z2276 124),Z6256,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3028 124),(R Z7589 u104 104),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R Z748 u16 16),Z4218,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1555 29),(R Z5345 u20 20),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2446,Z6520,Z2446,Z2446⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3503,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1076 93),Z4803,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1860,Z5956,Z1860,Z1860⟩,⟨(R u124 (R u120 Z2659 120) 124),(R Z6747 u64 64),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨Z272,Z3758,Z272,Z272⟩,⟨(R u93 Z1292 93),(R (R Z4956 u12 12) u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2170,Z6128,Z2170,Z2170⟩,⟨(R u120 Z2877 120),Z7224,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u65 Z447 65),Z4043,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u124 Z1443 124),(R (R Z5073 u20 20) u78 78),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2317 109),Z6360,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3082 124),(R Z7746 u104 104),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4314,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1593 93),(R Z5380 u20 20),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2495 49),Z6556,(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R u124 (R u120 Z3301 120) 124)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3581,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1120,Z4866,Z1120,Z1120⟩,⟨Z1943,Z6002,Z1943,Z1943⟩,⟨Z2734,(R (R Z6862 u64 64) u104 104),Z2734,Z2734⟩⟩,⟨⟨Z308,Z3799,Z308,Z308⟩,⟨Z1330,(R (R Z4978 u12 12) u76 76),Z1330,Z1330⟩,⟨Z2189,Z6164,Z2189,Z2189⟩,⟨Z2946,(R Z7352 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z512,(R (R Z4078 u12 12) u76 76),Z512,Z512⟩,⟨(R u93 Z1488 93),(R Z5176 u78 78),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2334 45),Z6396,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 Z3098 124),Z7835,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z925,Z4474,Z925,Z925⟩,⟨Z1712,Z5433,Z1712,Z1712⟩,⟨(R u113 Z2519 113),(R Z6618 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3324⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3390,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z969,(R (R (R Z4735 u12 12) u20 20) u76 76),Z969,Z969⟩,⟨(R u103 (R u99 Z1796 99) 103),Z5586,(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨(R u113 Z2556 113),Z6660,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z174,Z3641,Z174,Z174⟩,⟨(R u24 Z1158 24),(R (R Z4922 u12 12) u76 76),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u103 (R u99 Z2021 99) 103),Z6050,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨Z2777,Z7057,Z2777,Z2777⟩⟩,⟨⟨(R u103 Z344 103),Z3857,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1368,(R (R Z5005 u12 12) u76 76),Z1368,Z1368⟩,⟨Z2243,Z6220,Z2243,Z2243⟩,⟨Z2997,(R Z7539 u104 104),Z2997,Z2997⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4134 u78 78),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1508 29),(R Z5327 u20 20),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2409 109),(R Z6446 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3183⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3463,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1031,(R Z4759 u78 78),Z1031,Z1031⟩,⟨Z1835,Z5754,Z1835,Z1835⟩,⟨(R u113 (R u99 Z2613 99) 113),Z6692,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3724,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1209 24),(R (R (R Z4941 u12 12) u20 20) u76 76),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u109 Z2122 109),Z6090,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 Z2820 120),(R Z7157 u64 64),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z380,Z3886,Z380,Z380⟩,⟨Z1407,(R (R Z5036 u12 12) u76 76),Z1407,Z1407⟩,⟨(R u124 Z2285 124),Z6270,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 Z3032 124),Z7625,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z776,Z4250,Z776,Z776⟩,⟨(R u29 Z1565 29),(R Z5353 u20 20),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6528,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3259⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3528,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1091,Z4817,Z1091,Z1091⟩,⟨(R Z1894 u39 39),Z5966,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u124 (R u120 Z2665 120) 124),(R Z6778 u64 64),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨Z283,Z3763,Z283,Z283⟩,⟨Z1307,(R (R Z4961 u12 12) u76 76),Z1307,Z1307⟩,⟨Z2176,(R Z6140 u104 104),Z2176,Z2176⟩,⟨(R u120 (R (R Z2890 u88 88) u104 104) 120),(R Z7247 u64 64),(R u120 (R (R Z2890 u88 88) u104 104) 120),(R u120 (R (R Z2890 u88 88) u104 104) 120)⟩⟩,⟨⟨Z476,(R (R (R Z4051 u12 12) u76 76) u78 78),Z476,Z476⟩,⟨Z1450,(R Z5093 u78 78),Z1450,Z1450⟩,⟨(R u109 Z2321 109),(R Z6371 u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3086 124),(R Z7758 u64 64),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4334,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1606,(R Z5397 u20 20),Z1606,Z1606⟩,⟨(R u49 Z2500 49),(R Z6565 u64 64),(R u49 Z2500 49),(R u49 Z2500 49)⟩,(R u120 Z3305 120)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3589,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1139,Z4903,Z1139,Z1139⟩,⟨Z1949,Z6010,Z1949,Z1949⟩,⟨Z2754,(R Z6873 u64 64),Z2754,Z2754⟩⟩,⟨⟨(R Z323 u39 39),Z3816,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1346,(R (R Z4982 u12 12) u76 76),Z1346,Z1346⟩,⟨(R Z2210 u35 35),Z6178,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z2965,(R (R Z7376 u64 64) u104 104),Z2965,Z2965⟩⟩,⟨⟨(R Z533 u12 12),(R (R Z4086 u12 12) u76 76),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1492 93),(R Z5194 u20 20),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2338 45),Z6408,(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u124 Z3102 124)⟩,⟨⟨Z929,Z4554,Z929,Z929⟩,⟨Z1735,Z5442,Z1735,Z1735⟩,⟨(R u49 Z2524 49),(R (R Z6626 u64 64) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3422,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z983,(R (R Z4739 u12 12) u76 76),Z983,Z983⟩,⟨(R u99 Z1800 99),Z5608,(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨Z2575,Z6668,Z2575,Z2575⟩⟩,⟨⟨Z186,Z3679,Z186,Z186⟩,⟨Z1186,(R (R Z4926 u12 12) u76 76),Z1186,Z1186⟩,⟨Z2043,Z6062,Z2043,Z2043⟩,⟨Z2785,(R Z7099 u104 104),Z2785,Z2785⟩⟩,⟨⟨Z353,Z3873,Z353,Z353⟩,⟨Z1380,(R (R Z5011 u12 12) u76 76),Z1380,Z1380⟩,⟨(R (R Z2265 u12 12) u60 60),(R Z6232 u64 64),(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,⟨Z3016,(R Z7543 u104 104),Z3016,Z3016⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4170 u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1528 93),(R Z5331 u20 20),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6502 u104 104),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3207⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3489,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1038 u88 88),(R Z4784 u20 20),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u99 Z1846 99),Z5801,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u113 (R u99 Z2617 99) 113),(R Z6708 u64 64),(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩⟩,⟨⟨Z255,Z3732,Z255,Z255⟩,⟨(R (R u24 (R Z1226 u20 20) 24) u56 56),(R (R (R Z4946 u12 12) u20 20) u76 76),(R (R u24 (R Z1226 u20 20) 24) u56 56),(R (R u24 (R Z1226 u20 20) 24) u56 56)⟩,⟨Z2146,(R Z6098 u64 64),Z2146,Z2146⟩,⟨(R u103 Z2827 103),Z7175,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3983,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1411,(R (R Z5042 u12 12) u76 76),Z1411,Z1411⟩,⟨(R u45 Z2302 45),Z6278,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3037,(R Z7717 u64 64),Z3037,Z3037⟩⟩,⟨⟨(R u80 Z823 80),(R Z4258 u20 20),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u29 Z1569 29),(R Z5363 u20 20),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u80 Z2477 80),(R Z6540 u104 104),(R u80 Z2477 80),(R u80 Z2477 80)⟩,(R u124 Z3291 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3547,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1099 24),Z4827,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5978,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u124 (R u120 Z2672 120) 124),(R Z6810 u104 104),(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩⟩,⟨⟨Z292,Z3769,Z292,Z292⟩,⟨Z1316,(R (R Z4967 u12 12) u76 76),Z1316,Z1316⟩,⟨Z2180,Z6148,Z2180,Z2180⟩,⟨(R u49 Z2895 49),(R Z7277 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z495,(R (R Z4062 u12 12) u76 76),Z495,Z495⟩,⟨(R u29 Z1471 29),(R Z5126 u78 78),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2325 109),Z6378,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3090 124),(R Z7806 u104 104),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R Z904 u20 20),Z4374,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u80 Z1642 80),Z5418,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2505 49),(R Z6602 u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R u124 Z3309 124)⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3613,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R Z1143 u88 88),(R (R (R Z4907 u12 12) u76 76) u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1967,Z6018,Z1967,Z1967⟩,⟨(R u120 Z2762 120),(R Z6882 u64 64),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z328,Z3824,Z328,Z328⟩,⟨Z1350,(R (R Z4989 u12 12) u76 76),Z1350,Z1350⟩,⟨(R u99 Z2220 99),Z6190,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨(R u124 Z2973 124),Z7490,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z551,(R (R Z4095 u12 12) u76 76),Z551,Z551⟩,⟨(R u93 Z1496 93),Z5253,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2358 109),(R Z6420 u104 104),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z933,Z4594,Z933,Z933⟩,⟨Z1750,Z5522,Z1750,Z1750⟩,⟨(R u49 Z2528 49),Z6634,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3451,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1017,(R (R Z4744 u12 12) u76 76),Z1017,Z1017⟩,⟨(R u99 (R Z1815 u97 97) 99),Z5665,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R u49 Z2586 49),Z6678,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z191 u76 76),Z3707,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1193,(R (R Z4931 u12 12) u76 76),Z1193,Z1193⟩,⟨(R (R Z2055 u39 39) u56 56),Z6074,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R (R Z2810 u39 39) u56 56),Z7121,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R u24 Z359 24),Z3877,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1388,(R (R Z5016 u12 12) u76 76),Z1388,Z1388⟩,⟨Z2269,Z6244,Z2269,Z2269⟩,⟨(R Z3022 u60 60),Z7559,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z696,Z4195,Z696,Z696⟩,⟨(R u93 Z1535 93),(R Z5339 u20 20),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6510,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3228⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3496,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1042,Z4799,Z1042,Z1042⟩,⟨(R u99 Z1853 99),Z5930,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z6723 u104 104),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z263,Z3738,Z263,Z263⟩,⟨Z1278,(R (R Z4952 u12 12) u76 76),Z1278,Z1278⟩,⟨Z2156,Z6114,Z2156,Z2156⟩,⟨(R u103 Z2833 103),Z7202,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u65 Z434 65),Z4002,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R Z5050 u12 12) u76 76),(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨(R u109 Z2313 109),(R Z6292 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3051,Z7730,Z3051,Z3051⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),(R Z4277 u20 20),(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R u93 Z1583 93),(R Z5372 u20 20),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2491 49),Z6548,(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R u124 Z3297 124)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3564,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1107 24),Z4852,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1936,Z5990,Z1936,Z1936⟩,⟨(R u113 Z2708 113),Z6846,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3793,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1323,(R (R Z4972 u12 12) u76 76),Z1323,Z1323⟩,⟨Z2185,Z6156,Z2185,Z2185⟩,⟨(R u113 Z2933 113),Z7317,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (R Z4070 u12 12) u76 76),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u93 Z1484 93),(R Z5146 u78 78),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2330 45),Z6386,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 Z3094 124),(R (R Z7816 u64 64) u104 104),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z921,Z4414,Z921,Z921⟩,⟨(R Z1654 u88 88),Z5426,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2511 113),(R Z6610 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3319⟩⟩,⟨⟨⟨Z141,Z3618,Z141,Z141⟩,⟨(R Z1147 u88 88),(R (R (R Z4911 u12 12) u76 76) u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1972 u104 104),(R Z6026 u64 64),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2769,(R Z6951 u104 104),Z2769,Z2769⟩⟩,⟨⟨(R u103 Z333 103),Z3843,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1356,(R (R Z4993 u12 12) u76 76),Z1356,Z1356⟩,⟨(R u99 Z2229 99),(R Z6202 u104 104),(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨(R u124 Z2983 124),Z7499,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z557,(R (R Z4102 u12 12) u76 76),Z557,Z557⟩,⟨Z1500,(R Z5313 u20 20),Z1500,Z1500⟩,⟨(R Z2381 u78 78),Z6428,(R Z2381 u78 78),(R Z2381 u78 78)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z954,Z4619,Z954,Z954⟩,⟨Z1755,Z5537,Z1755,Z1755⟩,⟨(R u49 Z2532 49),Z6644,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3384,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z962,Z4731,Z962,Z962⟩,⟨(R Z1761 u97 97),Z5557,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2553 113),Z6654,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3635,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u24 Z1153 24),(R (R (R Z4919 u12 12) u76 76) u78 78),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨(R u103 (R u99 Z2015 99) 103),Z6038,(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨(R u120 Z2774 120),(R Z7021 u64 64),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u103 Z341 103),Z3854,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1363,(R (R Z5001 u12 12) u76 76),Z1363,Z1363⟩,⟨(R u99 Z2235 99),Z6214,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R u124 Z2988 124),(R Z7521 u64 64),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4118 u12 12) u76 76),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1505 29),(R Z5320 u20 20),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2394 45),Z6438,(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R Z3180 u64 64)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3458,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1025,(R (R Z4752 u20 20) u78 78),Z1025,Z1025⟩,⟨Z1832,Z5733,Z1832,Z1832⟩,⟨(R u113 (R u99 Z2604 99) 113),Z6684,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3718,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1199 u88 88),(R (R (R Z4938 u12 12) u20 20) u76 76),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2115 109),Z6084,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u120 Z2817 120),(R (R Z7151 u64 64) u104 104),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u24 Z369 24),Z3882,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1403,(R (R Z5024 u12 12) u76 76),Z1403,Z1403⟩,⟨Z2279,(R Z6262 u104 104),Z2279,Z2279⟩,⟨(R u124 Z3029 124),(R (R Z7611 u64 64) u104 104),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u80 Z755 80),Z4231,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1556 29),(R Z5347 u20 20),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2456 u64 64),Z6522,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3237⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3505,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1077 93),Z4804,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1864,Z5958,Z1864,Z1864⟩,⟨(R u120 Z2660 120),Z6769,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z273,Z3759,Z273,Z273⟩,⟨(R u93 Z1293 93),(R (R Z4957 u12 12) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2171,Z6130,Z2171,Z2171⟩,⟨(R u120 (R Z2887 u104 104) 120),Z7225,(R u120 (R Z2887 u104 104) 120),(R u120 (R Z2887 u104 104) 120)⟩⟩,⟨⟨Z455,Z4046,Z455,Z455⟩,⟨Z1444,(R (R Z5078 u20 20) u78 78),Z1444,Z1444⟩,⟨(R u109 Z2318 109),Z6362,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3083 124),(R (R Z7747 u64 64) u104 104),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4319,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1594 93),(R Z5381 u20 20),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2496 49),Z6558,(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R u124 Z3302 124)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3582,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1127,Z4867,Z1127,Z1127⟩,⟨Z1946,Z6004,Z1946,Z1946⟩,⟨Z2742,(R Z6868 u64 64),Z2742,Z2742⟩⟩,⟨⟨Z314,Z3800,Z314,Z314⟩,⟨Z1335,(R (R Z4979 u12 12) u76 76),Z1335,Z1335⟩,⟨Z2192,(R Z6166 u64 64),Z2192,Z2192⟩,⟨Z2952,(R Z7354 u104 104),Z2952,Z2952⟩⟩,⟨⟨Z524,(R (R Z4079 u12 12) u76 76),Z524,Z524⟩,⟨(R u93 Z1489 93),(R Z5177 u78 78),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2335 45),(R Z6398 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u124 Z3099 124),Z7844,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z926,Z4487,Z926,Z926⟩,⟨Z1723,Z5434,Z1723,Z1723⟩,⟨(R u113 (R Z2521 u97 97) 113),(R Z6620 u104 104),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3395,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z971,(R (R Z4736 u12 12) u76 76),Z971,Z971⟩,⟨(R u103 (R u99 Z1797 99) 103),Z5588,(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨(R u113 Z2557 113),Z6662,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z179,Z3665,Z179,Z179⟩,⟨Z1161,(R (R Z4923 u12 12) u76 76),Z1161,Z1161⟩,⟨(R u103 (R u99 Z2022 99) 103),Z6052,(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨Z2778,Z7082,Z2778,Z2778⟩⟩,⟨⟨(R u103 Z345 103),Z3861,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1369,(R (R Z5006 u12 12) u76 76),Z1369,Z1369⟩,⟨Z2244,Z6224,Z2244,Z2244⟩,⟨Z2999,(R Z7540 u104 104),Z2999,Z2999⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4151 u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1509 29),(R Z5328 u20 20),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6448 u64 64),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3195⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3465,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1035,(R Z4766 u78 78),Z1035,Z1035⟩,⟨Z1836,Z5772,Z1836,Z1836⟩,⟨(R u113 Z2614 113),Z6694,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3726,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1215 24),(R (R (R Z4942 u12 12) u20 20) u76 76),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u109 Z2128 109),Z6092,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u120 (R u103 Z2821 103) 120),Z7165,(R u120 (R u103 Z2821 103) 120),(R u120 (R u103 Z2821 103) 120)⟩⟩,⟨⟨(R u80 Z381 80),(R (R Z3974 u12 12) u76 76),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1408,(R (R Z5037 u12 12) u76 76),Z1408,Z1408⟩,⟨(R Z2290 u76 76),Z6272,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R u124 Z3033 124),(R Z7629 u64 64),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u80 Z811 80),Z4251,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u29 Z1566 29),(R Z5357 u20 20),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6530 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3260⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3531,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1095,Z4821,Z1095,Z1095⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5968,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u120 Z2667 120),(R Z6798 u104 104),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z285,Z3764,Z285,Z285⟩,⟨Z1309,(R (R Z4964 u12 12) u76 76),Z1309,Z1309⟩,⟨Z2177,Z6142,Z2177,Z2177⟩,⟨(R u120 (R (R Z2891 u88 88) u104 104) 120),(R Z7249 u104 104),(R u120 (R (R Z2891 u88 88) u104 104) 120),(R u120 (R (R Z2891 u88 88) u104 104) 120)⟩⟩,⟨⟨Z478,(R (R Z4054 u12 12) u76 76),Z478,Z478⟩,⟨(R u124 Z1452 124),(R Z5100 u78 78),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2322 109),(R Z6372 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3087 124),Z7761,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4342,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u24 Z1611 24),(R Z5401 u20 20),(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u49 Z2502 49),(R Z6566 u64 64),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3306⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3591,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1140,(R (R (R Z4904 u12 12) u76 76) u78 78),Z1140,Z1140⟩,⟨Z1950,Z6012,Z1950,Z1950⟩,⟨(R Z2755 u56 56),Z6876,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R Z324 u39 39),Z3818,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1347,(R (R Z4984 u12 12) u76 76),Z1347,Z1347⟩,⟨(R Z2211 u35 35),Z6180,(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨(R Z2967 u60 60),(R Z7382 u64 64),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4087 u12 12) u76 76),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1493 93),(R Z5198 u20 20),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2339 45),Z6410,(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u124 Z3103 124)⟩,⟨⟨Z930,Z4567,Z930,Z930⟩,⟨Z1736,Z5459,Z1736,Z1736⟩,⟨(R u49 Z2525 49),(R (R Z6628 u64 64) u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3424,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z985,(R (R Z4740 u12 12) u76 76),Z985,Z985⟩,⟨(R u103 (R u99 Z1808 99) 103),Z5615,(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨(R u49 Z2576 49),(R Z6672 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z188 u76 76),Z3691,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1187,(R (R Z4927 u12 12) u76 76),Z1187,Z1187⟩,⟨Z2045,Z6064,Z2045,Z2045⟩,⟨Z2787,Z7100,Z2787,Z2787⟩⟩,⟨⟨Z354,Z3874,Z354,Z354⟩,⟨Z1381,(R (R Z5012 u12 12) u76 76),Z1381,Z1381⟩,⟨(R (R Z2266 u12 12) u60 60),Z6238,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z3017,(R Z7544 u104 104),Z3017,Z3017⟩⟩,⟨⟨(R Z693 u16 16),(R Z4183 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1530 93),(R Z5334 u20 20),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2420 109),(R Z6504 u104 104),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3208⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3491,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1039,(R Z4786 u20 20),Z1039,Z1039⟩,⟨(R u99 Z1847 99),Z5852,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2628,(R Z6710 u64 64),Z2628,Z2628⟩⟩,⟨⟨Z256,Z3733,Z256,Z256⟩,⟨(R (R u24 (R Z1227 u20 20) 24) u56 56),(R (R (R Z4947 u12 12) u20 20) u76 76),(R (R u24 (R Z1227 u20 20) 24) u56 56),(R (R u24 (R Z1227 u20 20) 24) u56 56)⟩,⟨Z2150,(R Z6100 u64 64),Z2150,Z2150⟩,⟨(R u103 Z2829 103),Z7177,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z406,Z3990,Z406,Z406⟩,⟨Z1412,(R (R Z5045 u12 12) u76 76),Z1412,Z1412⟩,⟨(R u45 Z2303 45),Z6280,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3038,Z7725,Z3038,Z3038⟩⟩,⟨⟨(R u80 (R (R Z824 u76 76) u78 78) 80),(R Z4262 u20 20),(R u80 (R (R Z824 u76 76) u78 78) 80),(R u80 (R (R Z824 u76 76) u78 78) 80)⟩,⟨(R u93 Z1580 93),(R Z5364 u20 20),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u80 Z2480 80),Z6542,(R u80 Z2480 80),(R u80 Z2480 80)⟩,(R u120 Z3292 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3550,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1102,Z4828,Z1102,Z1102⟩,⟨Z1924,Z5980,Z1924,Z1924⟩,⟨(R u120 Z2673 120),(R Z6817 u64 64),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R Z294 u78 78),Z3771,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1317,(R (R Z4968 u12 12) u76 76),Z1317,Z1317⟩,⟨Z2182,Z6150,Z2182,Z2182⟩,⟨(R u113 Z2921 113),Z7285,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z505,(R (R Z4063 u12 12) u76 76),Z505,Z505⟩,⟨(R u29 Z1472 29),(R Z5127 u78 78),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2326 109),Z6380,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3091 124),(R (R Z7807 u64 64) u104 104),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R Z906 u20 20),Z4382,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u80 Z1644 80),Z5419,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2506 113),(R Z6604 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R u120 Z3310 120)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3614,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1144 u88 88),(R (R (R Z4908 u12 12) u76 76) u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1968,Z6020,Z1968,Z1968⟩,⟨(R u120 Z2763 120),(R Z6893 u104 104),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z329,Z3825,Z329,Z329⟩,⟨Z1353,(R (R Z4990 u12 12) u76 76),Z1353,Z1353⟩,⟨(R u99 Z2223 99),Z6192,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R u124 Z2975 124),(R Z7493 u104 104),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z554,(R (R Z4098 u12 12) u76 76),Z554,Z554⟩,⟨(R u93 Z1497 93),Z5284,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2360 109),Z6422,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z934,Z4602,Z934,Z934⟩,⟨Z1751,Z5523,Z1751,Z1751⟩,⟨(R u49 Z2529 49),Z6636,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3452,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1018,(R (R Z4745 u12 12) u76 76),Z1018,Z1018⟩,⟨Z1818,Z5666,Z1818,Z1818⟩,⟨(R u49 Z2588 49),Z6680,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z192 u76 76),Z3708,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R Z1195 u88 88),(R (R Z4932 u12 12) u76 76),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2056 u56 56),Z6076,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R (R Z2811 u39 39) u56 56),(R Z7127 u64 64),(R (R Z2811 u39 39) u56 56),(R (R Z2811 u39 39) u56 56)⟩⟩,⟨⟨Z360,Z3878,Z360,Z360⟩,⟨Z1391,(R (R Z5019 u12 12) u76 76),Z1391,Z1391⟩,⟨Z2270,Z6250,Z2270,Z2270⟩,⟨(R Z3023 u60 60),Z7585,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z724,Z4199,Z724,Z724⟩,⟨(R Z1552 u78 78),(R Z5340 u20 20),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u109 Z2424 109),Z6512,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3229⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3498,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u29 Z1044 29),Z4800,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u99 Z1854 99),Z5935,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z6730 u64 64),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z266,Z3739,Z266,Z266⟩,⟨(R u93 Z1281 93),(R (R Z4953 u12 12) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2157,Z6116,Z2157,Z2157⟩,⟨(R u120 Z2867 120),(R Z7207 u104 104),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u65 Z440 65),Z4027,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R Z5056 u12 12) u76 76),(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,⟨(R u109 Z2314 109),Z6350,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3079 124),(R Z7731 u64 64),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u80 (R Z828 u76 76) 80),(R Z4294 u20 20),(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨(R u93 Z1590 93),(R Z5373 u20 20),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2492 49),Z6550,(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R u120 Z3298 120)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3566,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 Z1108 24),Z4854,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1937,Z5992,Z1937,Z1937⟩,⟨(R u113 Z2714 113),(R Z6847 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3794,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1327,(R (R Z4973 u12 12) u76 76),Z1327,Z1327⟩,⟨Z2186,Z6158,Z2186,Z2186⟩,⟨(R u113 Z2934 113),Z7318,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4071 u12 12) u76 76),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1485 93),(R Z5158 u78 78),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2331 45),Z6388,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3095 124),Z7825,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z922,Z4422,Z922,Z922⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5429,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2512 113),(R Z6612 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3320⟩⟩,⟨⟨⟨Z148,Z3619,Z148,Z148⟩,⟨Z1148,(R (R (R Z4912 u12 12) u76 76) u78 78),Z1148,Z1148⟩,⟨(R Z1973 u104 104),(R Z6028 u64 64),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2770,(R Z6958 u64 64),Z2770,Z2770⟩⟩,⟨⟨Z334,Z3845,Z334,Z334⟩,⟨Z1357,(R (R Z4995 u12 12) u76 76),Z1357,Z1357⟩,⟨(R u99 Z2230 99),(R Z6204 u104 104),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u124 Z2984 124),(R Z7500 u64 64),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4103 u12 12) u76 76),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1501 29),(R Z5314 u20 20),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2382,Z6430,Z2382,Z2382⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R Z957 u20 20),Z4651,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1756,Z5540,Z1756,Z1756⟩,⟨(R u113 Z2549 113),Z6648,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3359⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35552 ok35552)
