import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s22578 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9371864823832450269238) (lf 57349) (lf 57349)) (node (lf 134702322573461) (lf 7231862344203410636812) (lf 134702322573461) (lf 134702322573461)) (node (lf 1108003719927611542) (lf 8560226106682844512324) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 66528440393833)) (node (node (lf 5167751181) (lf 1130494775867523092) (lf 5167751181) (lf 5167751181)) (node (lf 1564843) (lf 114358739402766) (lf 1564843) (lf 1564843)) (lf 1876069) (lf 3227941)) (node (node (lf 12751913102) (lf 1130533261996294212) (lf 12751913102) (lf 12751913102)) (node (lf 15503794375) (lf 7231952421693516349462) (lf 15503794375) (lf 15503794375)) (lf 7449976939) (lf 3309941)) (node (node (lf 97318390292621) (lf 91268592222216) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306960629957) (lf 8560118003799113007142) (lf 130306960629957) (lf 130306960629957)) (lf 132507057856721) (lf 138551887888456))) (node (node (node (lf 2483200005) (lf 136352327729216) (lf 2483200005) (lf 2483200005)) (node (lf 65424633159703) (lf 7231952416195958210572) (lf 65424633159703) (lf 65424633159703)) (node (lf 136354006221000) (lf 8560226107782356140102) (lf 136354006221000) (lf 136354006221000)) (lf 136905641238745)) (node (node (lf 5435940877) (lf 1130517865746268182) (lf 5435940877) (lf 5435940877)) (node (lf 12685058221) (lf 8560036929110215540756) (lf 12685058221) (lf 12685058221)) (lf 15906676933) (lf 3375425)) (node (node (lf 1026919682631049348) (lf 1130537660848177232) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 57729796874309) (lf 8707908120375079010326) (lf 57729796874309) (lf 57729796874309)) (lf 139104396091627) (lf 3473791)) (node (node (lf 8707655931444491223180) (lf 8560172030501967134728) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040648847) (lf 12349472824) (lf 16040648847) (lf 16040648847)) (lf 9224480056519836713138) (lf 138555109113976))) (node (node (node (lf 2617319431) (lf 9372026965513663807564) (lf 2617319431) (lf 2617319431)) (node (lf 9076626847213796245654) (lf 114358605185036) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8389402717) (lf 127557308317776) (lf 8389402717) (lf 8389402717)) (lf 14020088513050138345532)) (node (node (lf 98966046916740) (lf 1130512369261789222) (lf 98966046916740) (lf 98966046916740)) (node (lf 17114325175) (lf 107762072190996) (lf 17114325175) (lf 17114325175)) (lf 16040927463) (lf 3342663)) (node (node (lf 11879637129) (lf 1130538762775740532) (lf 11879637129) (lf 11879637129)) (node (lf 128106595147913) (lf 1098975077108449316) (lf 128106595147913) (lf 128106595147913)) (lf 9298240007368016167116) (lf 1425454)) (node (node (lf 8781505959783715651726) (lf 8707908112678497615880) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15101206733) (lf 16510222454) (lf 15101206733) (lf 15101206733)) (lf 1135043461982748852) (lf 9372080991117006307372))) (node (node (node (lf 13355901063) (lf 1130522262853320712) (lf 13355901063) (lf 13355901063)) (node (lf 16711622839) (lf 792723703900438542) (lf 16711622839) (lf 16711622839)) (node (lf 123709890961617) (lf 134156257230956) (lf 123709890961617) (lf 123709890961617)) (lf 3318163)) (node (node (lf 963870385950048390) (lf 138005219508342) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1459221259950293061) (lf 134150351650836) (lf 1459221259950293061) (lf 1459221259950293061)) (lf 13282196226605860044872) (lf 3195235)) (node (node (lf 1044936280432230564) (lf 7231790284410349322248) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1663051) (lf 8560181053094384680996) (lf 1663051) (lf 1663051)) (lf 17114718439) (lf 112162400469046)) (node (node (lf 12282405043) (lf 6789068428839538032652) (lf 12282405043) (lf 12282405043)) (node (lf 65426915254295) (lf 9002947957855609290808) (lf 65426915254295) (lf 65426915254295)) (lf 136905775440055) (lf 9150404814656219037748)))) (node (node (node (node (lf 1204357) (lf 9371909859828724056118) (lf 1204357) (lf 1204357)) (node (lf 134702859460757) (lf 9076536751577721241612) (lf 134702859460757) (lf 134702859460757)) (node (lf 5973401673) (lf 114362363281476) (lf 5973401673) (lf 5973401673)) (lf 66528440295481)) (node (node (lf 112159649513604) (lf 1130512368053829652) (lf 112159649513604) (lf 112159649513604)) (node (lf 2056363) (lf 129751902421006) (lf 2056363) (lf 2056363)) (lf 7047258149) (lf 3211559)) (node (node (lf 1315106070263595045) (lf 16845930564) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 1646665) (lf 101165136543766) (lf 1646665) (lf 1646665)) (lf 16040943819) (lf 3539321)) (node (node (lf 130303739125901) (lf 936845488643768328) (lf 130303739125901) (lf 130303739125901)) (node (lf 8117504253868195217548) (lf 107763280150566) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1085498367919587536) (lf 139651667968076))) (node (node (node (lf 10000343173) (lf 9298077857433082495048) (lf 10000343173) (lf 10000343173)) (node (lf 93696104730989123407757334) (lf 8707691942095406694412) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 761939) (lf 8781623065464292442182) (lf 761939) (lf 761939)) (lf 1121531563521933496)) (node (node (lf 149538950201356) (lf 1130534358420930582) (lf 149538950201356) (lf 149538950201356)) (node (lf 4362592311) (lf 891809493175287828) (lf 4362592311) (lf 4362592311)) (lf 15369543845) (lf 3506497)) (node (node (lf 1324114369164140550) (lf 1130534362850115672) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 57729259970569) (lf 134150485868566) (lf 57729259970569) (lf 57729259970569)) (lf 139104127639725) (lf 98967589650476)) (node (node (lf 1433647) (lf 107761266884616) (lf 1433647) (lf 1433647)) (node (lf 130855843971214) (lf 972886382975057990) (lf 130855843971214) (lf 130855843971214)) (lf 139104933028083) (lf 8855220876281263800364))) (node (node (node (lf 4764852231) (lf 136355548954736) (lf 4764852231) (lf 4764852231)) (node (lf 35737953558581) (lf 118756651761676) (lf 35737953558581) (lf 35737953558581)) (node (lf 16980353229) (lf 135253889826896) (lf 16980353229) (lf 16980353229)) (lf 1139548161054572732)) (node (node (lf 12080816260) (lf 1130534359494672422) (lf 12080816260) (lf 12080816260)) (node (lf 1581121) (lf 8560226080294565445652) (lf 1581121) (lf 1581121)) (lf 16577847527) (lf 3211601)) (node (node (lf 15637733513) (lf 5460866824533992112136) (lf 15637733513) (lf 15637733513)) (node (lf 128107668906181) (lf 7969822192339821985828) (lf 128107668906181) (lf 128107668906181)) (lf 9298226494919463764140) (lf 139649654702126)) (node (node (lf 106114751783085) (lf 129751499767816) (lf 106114751783085) (lf 106114751783085)) (node (lf 16175079633) (lf 8560172056890246201400) (lf 16175079633) (lf 16175079633)) (lf 69827109511255) (lf 9297978763947629002798))) (node (node (node (lf 598025) (lf 1130537656016338952) (lf 598025) (lf 598025)) (node (lf 1116998273120780468) (lf 7969732108252646506510) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 123709823844560) (lf 3449251)) (node (node (lf 3825393673) (lf 1130517868027969592) (lf 3825393673) (lf 3825393673)) (node (lf 112713432342661) (lf 7305649325995941199894) (lf 112713432342661) (lf 112713432342661)) (lf 16712016103) (lf 3211625)) (node (node (lf 1044936280432214152) (lf 81372987424776) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1925323) (lf 8707836070477622345764) (lf 1925323) (lf 1925323)) (lf 1974385) (lf 138550679928886)) (node (node (lf 16308953267) (lf 7969660049559096819724) (lf 16308953267) (lf 16308953267)) (node (lf 135804250415315) (lf 118759604551736) (lf 135804250415315) (lf 135804250415315)) (lf 135805995245751) (lf 112162266251316)))) (node (node (node (node (lf 80273610948740) (lf 7527172407557188288576) (lf 80273610948740) (lf 80273610948740)) (node (lf 9002857885867424759956) (lf 91268860657676) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8120967257) (lf 8707908145663846449220) (lf 8120967257) (lf 8120967257)) (lf 66527500640313)) (node (node (lf 1171471) (lf 1130537656821645332) (lf 1171471) (lf 1171471)) (node (lf 4362575917) (lf 8559964871516177481748) (lf 4362575917) (lf 4362575917)) (lf 7852564549) (lf 3391789)) (node (node (lf 11611185285) (lf 1130533262130511942) (lf 11611185285) (lf 11611185285)) (node (lf 40136939708425) (lf 7674737329858134196246) (lf 40136939708425) (lf 40136939708425)) (lf 68727060930667) (lf 3416479)) (node (node (lf 103915728511117) (lf 7231952413996934955016) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040730827) (lf 8781623047872106397734) (lf 16040730827) (lf 16040730827)) (lf 1085497268139327664) (lf 2031736))) (node (node (node (lf 11074117765) (lf 138551887888456) (lf 11074117765) (lf 11074117765)) (node (lf 101717107859607) (lf 7969876222341210996748) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810635) (lf 134153707094086) (lf 1810635) (lf 1810635)) (lf 1024123)) (node (node (lf 1543675923) (lf 1130504672546062372) (lf 1543675923) (lf 1543675923)) (node (lf 8523341879) (lf 11812372500) (lf 8523341879) (lf 8523341879)) (lf 7986815079) (lf 3195205)) (node (node (lf 100617059360903) (lf 1130538761970434152) (lf 100617059360903) (lf 100617059360903)) (node (lf 57730333745161) (lf 7969741127546529169444) (lf 57730333745161) (lf 57730333745161)) (lf 132507057823917) (lf 117659287601196)) (node (node (lf 97318524510351) (lf 108860778528776) (lf 97318524510351) (lf 97318524510351)) (node (lf 62128917192781) (lf 13960085584) (lf 62128917192781) (lf 62128917192781)) (lf 139104933028021) (lf 9298023798844391161900))) (node (node (node (lf 9597689991) (lf 1130484879457419272) (lf 9597689991) (lf 9597689991)) (node (lf 4362543157) (lf 130851279847436) (lf 4362543157) (lf 4362543157)) (node (lf 8523604055) (lf 130856380121176) (lf 8523604055) (lf 8523604055)) (lf 14093884496544902529086)) (node (node (lf 10256777044238822162438) (lf 138001864065092) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 175926223028284) (lf 8560262109091584475156) (lf 175926223028284) (lf 175926223028284)) (lf 16577781927) (lf 3318163)) (node (node (lf 12416491657) (lf 6789032397843495747592) (lf 12416491657) (lf 12416491657)) (node (lf 119311039013001) (lf 9002839860469435924516) (lf 119311039013001) (lf 119311039013001)) (lf 69826438324271) (lf 112162266251316)) (node (node (lf 132504104607919) (lf 5460875833932270125068) (lf 132504104607919) (lf 132504104607919)) (node (lf 1080987069898653896) (lf 7674737348549831868472) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 69826975031351) (lf 9298059828740921819182))) (node (node (node (lf 9597722763) (lf 1130537656284774412) (lf 9597722763) (lf 9597722763)) (node (lf 516147) (lf 9076536752677232869390) (lf 516147) (lf 516147)) (lf 1594336947366314084) (lf 3408145)) (node (node (lf 5972860937) (lf 1130534360702631992) (lf 5972860937) (lf 5972860937)) (node (lf 125357748953220) (lf 90170020102166) (lf 125357748953220) (lf 125357748953220)) (lf 136904835899593) (lf 3244399)) (node (node (lf 11611234443) (lf 7305586267904576503816) (lf 11611234443) (lf 11611234443)) (node (lf 44535388872717) (lf 9076843009546522525732) (lf 44535388872717) (lf 44535388872717)) (lf 62129722695761) (lf 131954281152576)) (node (node (lf 31339638464533) (lf 6789077436038792790028) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804250415255) (lf 130854232637496) (lf 135804250415255) (lf 135804250415255)) (lf 135805189939383) (lf 9150449851752004452406)))) (node (node (node (node (lf 4630585349) (lf 9298059838636526469184) (lf 4630585349) (lf 4630585349)) (node (lf 1499191) (lf 972874285931233292) (lf 1499191) (lf 1499191)) (node (lf 136903762043081) (lf 130855037943876) (lf 136903762043081) (lf 136903762043081)) (lf 136905775554745)) (node (node (lf 11745222791) (lf 138000521674774) (lf 11745222791) (lf 11745222791)) (node (lf 8389107757) (lf 6789140490831622602772) (lf 8389107757) (lf 8389107757)) (lf 16443580645) (lf 3359031)) (node (node (lf 15369281669) (lf 16845946950) (lf 15369281669) (lf 15369281669)) (node (lf 57730333745223) (lf 8560226081394077073430) (lf 57730333745223) (lf 57730333745223)) (lf 62129722466349) (lf 3539325)) (node (node (lf 130303739076749) (lf 101164197019656) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040730767) (lf 882806693846089784) (lf 16040730767) (lf 16040730767)) (lf 16443662515) (lf 139652339056726))) (node (node (node (lf 13221798021) (lf 9372081006510169096264) (lf 13221798021) (lf 13221798021)) (node (lf 135801968320663) (lf 9076689873965052117004) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056395) (lf 8781623070961850581072) (lf 2056395) (lf 2056395)) (lf 2056435)) (node (node (lf 12013723795) (lf 16845668388) (lf 12013723795) (lf 12013723795)) (node (lf 1581247) (lf 101165002326036) (lf 1581247) (lf 1581247)) (lf 7449927719) (lf 3162439)) (node (node (lf 12416508069) (lf 16846258284) (lf 12416508069) (lf 12416508069)) (node (lf 119311039013063) (lf 882802294994272292) (lf 119311039013063) (lf 119311039013063)) (lf 139104127590605) (lf 139649520484396)) (node (node (lf 131403384938639) (lf 9076734907762302648328) (lf 131403384938639) (lf 131403384938639)) (node (lf 7583965257) (lf 15570698344) (lf 7583965257) (lf 7583965257)) (lf 9298276040563618513076) (lf 112161729380396))) (node (node (node (lf 10134610055) (lf 1130504670667014152) (lf 10134610055) (lf 10134610055)) (node (lf 12416639157) (lf 8559955861018387841038) (lf 12416639157) (lf 12416639157)) (node (lf 1585320401457348696) (lf 130857453863016) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 140204511772910)) (node (node (lf 12282159239) (lf 138004279984232) (lf 12282159239) (lf 12282159239)) (node (lf 12953559225) (lf 9003056024455457079316) (lf 12953559225) (lf 12953559225)) (lf 108807751488355205487820872) (lf 3473761)) (node (node (lf 15637881009) (lf 76974940848136) (lf 15637881009) (lf 15637881009)) (node (lf 7969930299079227113608) (lf 7969876235535350530084) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 17114734831) (lf 138550545711156)) (node (node (lf 16174817457) (lf 7231763265011608305676) (lf 16174817457) (lf 16174817457)) (node (lf 133055269986450) (lf 108863999754296) (lf 133055269986450) (lf 133055269986450)) (lf 140204444672231) (lf 9372062977818008420398))) (node (node (node (lf 13624500363) (lf 1130522263255973902) (lf 13624500363) (lf 13624500363)) (node (lf 1548467) (lf 8560117990604973473806) (lf 1548467) (lf 1548467)) (lf 1925351) (lf 3277079)) (node (node (lf 1261056277933637640) (lf 1130512371275055172) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 1468229558448218118) (lf 828759098526203926) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 16712081641) (lf 3408241)) (node (node (lf 1417261) (lf 6789140484234552836104) (lf 1417261) (lf 1417261)) (node (lf 130305886871749) (lf 11812519974) (lf 130305886871749) (lf 130305886871749)) (lf 132507192107185) (lf 112163608428616)) (node (node (lf 101716973740197) (lf 82472767504396) (lf 101716973740197) (lf 101716973740197)) (node (lf 1108004270019068102) (lf 7969885260326791331908) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 9150697582724241866934) (lf 8855337975369133785142))))) (node (node (node (node (node (lf 1161938600137375748) (lf 131953610063926) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 103916265447589) (lf 7305649320498383061004) (lf 103916265447589) (lf 103916265447589)) (node (lf 1777753) (lf 8707800059272789360708) (lf 1777753) (lf 1777753)) (lf 66528440393817)) (node (node (lf 112711552835723) (lf 138000521658388) (lf 112711552835723) (lf 112711552835723)) (node (lf 2056383) (lf 8560262105793049591822) (lf 2056383) (lf 2056383)) (lf 7315726437) (lf 3309861)) (node (node (lf 1843393) (lf 1130534361507938372) (lf 1843393) (lf 1843393)) (node (lf 13490512007) (lf 7305739397988488773654) (lf 13490512007) (lf 13490512007)) (lf 16040960235) (lf 3252619)) (node (node (lf 130304007577771) (lf 828759097586679816) (lf 130304007577771) (lf 130304007577771)) (node (lf 121509793800333) (lf 8781478932684030279718) (lf 121509793800333) (lf 121509793800333)) (lf 132507057856689) (lf 1671244))) (node (node (node (lf 4630683653) (lf 112163608428616) (lf 4630683653) (lf 4630683653)) (node (lf 93694038668630720082395158) (lf 7305739392490930634764) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1117015867454570696) (lf 8707800060372300988486) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 136905641107641)) (node (node (lf 5435940873) (lf 1130522263792844822) (lf 5435940873) (lf 5435940873)) (node (lf 16980091061) (lf 91269397528596) (lf 16980091061) (lf 16980091061)) (lf 15906676901) (lf 3408193)) (node (node (lf 1368103) (lf 16846028880) (lf 1368103) (lf 1368103)) (node (lf 44535120437257) (lf 127553416003606) (lf 44535120437257) (lf 44535120437257)) (lf 132507057873101) (lf 3506559)) (node (node (lf 8707709976289488486540) (lf 8707745983091911983112) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130855844004038) (lf 891820490170613828) (lf 130855844004038) (lf 130855844004038)) (lf 2007157) (lf 139654620758136))) (node (node (node (lf 4764803079) (lf 9372081008709192351820) (lf 4764803079) (lf 4764803079)) (node (lf 9076653869361651826838) (lf 8560262104693537964044) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389369933) (lf 129756331606096) (lf 8389369933) (lf 8389369933)) (lf 139104664527037)) (node (node (lf 10000416900) (lf 1130517866820010022) (lf 10000416900) (lf 10000416900)) (node (lf 1564847) (lf 7674737328758622568468) (lf 1564847) (lf 1564847)) (lf 16577798375) (lf 3391821)) (node (node (lf 15637815463) (lf 16846323828) (lf 15637815463) (lf 15637815463)) (node (lf 119311039013061) (lf 11812503588) (lf 119311039013061) (lf 119311039013061)) (lf 9298240007368016167084) (lf 131953073193006)) (node (node (lf 8781505959783715618958) (lf 9003056017858387312648) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16174948557) (lf 7305793459875714990136) (lf 16174948557) (lf 16174948557)) (lf 2023543) (lf 7379517380278345973806))) (node (node (node (lf 13356032135) (lf 1130531058946473992) (lf 13356032135) (lf 13356032135)) (node (lf 12953526453) (lf 6789140487533087719438) (lf 12953526453) (lf 12953526453)) (node (lf 15101305049) (lf 135255768875116) (lf 15101305049) (lf 15101305049)) (lf 3326211)) (node (node (lf 1543675913) (lf 2056368) (lf 1543675913) (lf 1543675913)) (node (lf 11953940561512800755716) (lf 6125057705276382412822) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 13282196226605860028488) (lf 3260771)) (node (node (lf 1044931881714614408) (lf 7305577260705321746440) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1679563) (lf 108862657576996) (lf 1679563) (lf 1679563)) (lf 16040911023) (lf 1490998)) (node (node (lf 12148170899) (lf 7231790286609372577804) (lf 12148170899) (lf 12148170899)) (node (lf 65426780905495) (lf 9076734934150581715000) (lf 65426780905495) (lf 65426780905495)) (lf 136905775308983) (lf 9150449850652492824628)))) (node (node (node (node (lf 1138823) (lf 9150666024534118629430) (lf 1138823) (lf 1138823)) (node (lf 134702322458773) (lf 90169349013516) (lf 134702322458773) (lf 134702322458773)) (node (lf 8120901719) (lf 8560262135479863541828) (lf 8120901719) (lf 8120901719)) (lf 66528440164409)) (node (node (lf 918828891447050372) (lf 1130522263658627092) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1126004373065187498) (lf 135249460641806) (lf 1126004373065187498) (lf 1126004373065187498)) (lf 7852630117) (lf 3227943)) (node (node (lf 1315106069726666756) (lf 1130517868967493702) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 44535120453701) (lf 7674728322658879438870) (lf 44535120453701) (lf 44535120453701)) (lf 16040943787) (lf 3187075)) (node (node (lf 103915728511141) (lf 972874285662797832) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707854109071898132620) (lf 7969885243834116915238) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1085498367919587504) (lf 1753174))) (node (node (node (lf 11074084997) (lf 9371864833728054919240) (lf 11074084997) (lf 11074084997)) (node (lf 101717107957911) (lf 101164465455116) (lf 101717107957911) (lf 101717107957911)) (node (lf 761883) (lf 118760544075846) (lf 761883) (lf 761883)) (lf 9187586568371679461560)) (node (node (lf 149538950201352) (lf 1130537656955863062) (lf 149538950201352) (lf 149538950201352)) (node (lf 4362592303) (lf 936845489449074708) (lf 4362592303) (lf 4362592303)) (lf 9003074085041038983332) (lf 3522881)) (node (node (lf 12282355879) (lf 1130537661385048152) (lf 12282355879) (lf 12282355879)) (node (lf 57730333810761) (lf 135249997512726) (lf 57730333810761) (lf 57730333810761)) (lf 130307900154029) (lf 100067101294636)) (node (node (lf 61026049777679) (lf 7674737322161552801800) (lf 61026049777679) (lf 61026049777679)) (node (lf 130855441318030) (lf 1044943977013116998) (lf 130855441318030) (lf 130855441318030)) (lf 136905641320629) (lf 9150368781461153497132))) (node (node (node (lf 2617434119) (lf 138555109113976) (lf 2617434119) (lf 2617434119)) (node (lf 3825655861) (lf 8707908114877520871436) (lf 3825655861) (lf 3825655861)) (node (lf 138553499295948) (lf 8707908156658962727000) (lf 138553499295948) (lf 138553499295948)) (lf 1139548160517701820)) (node (node (lf 1237015) (lf 1130537658029604902) (lf 1237015) (lf 1237015)) (node (lf 1441187619047702584) (lf 8707800032884510294036) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 16040911047) (lf 3244369)) (node (node (lf 12416589989) (lf 5534653800828964536328) (lf 12416589989) (lf 12416589989)) (node (lf 119310502109321) (lf 8560118002699601379364) (lf 119310502109321) (lf 119310502109321)) (lf 9298240007367613317292) (lf 100067638165556)) (node (node (lf 132503030849709) (lf 130851011411976) (lf 132503030849709) (lf 132503030849709)) (node (lf 123709085556937) (lf 8707746009480191049784) (lf 123709085556937) (lf 123709085556937)) (lf 69827109511223) (lf 9371765740242601426990))) (node (node (node (lf 13490004103) (lf 1130538755527983112) (lf 13490004103) (lf 13490004103)) (node (lf 516157) (lf 8560027918612425900046) (lf 516157) (lf 516157)) (lf 843877) (lf 3482023)) (node (node (lf 5972877321) (lf 1130522266074546232) (lf 5972877321) (lf 5972877321)) (node (lf 125358017413317) (lf 7969732112650693017622) (lf 125358017413317) (lf 125358017413317)) (lf 15638257865) (lf 3309929)) (node (node (lf 1400875) (lf 6051207670890045292552) (lf 1400875) (lf 1400875)) (node (lf 1663115) (lf 8781623046772594769956) (lf 1663115) (lf 1663115)) (lf 62129856946281) (lf 139650191573046)) (node (node (lf 16308920467) (lf 8559955859918876213260) (lf 16308920467) (lf 16308920467)) (node (lf 119311441748119) (lf 8781695115361749106744) (lf 119311441748119) (lf 119311441748119)) (lf 140204310323415) (lf 131953475846196)))) (node (node (node (node (lf 1089541) (lf 109964048269376) (lf 1089541) (lf 1089541)) (node (lf 9002839869819446395028) (lf 828759097855115276) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8120901705) (lf 9076843027138708570180) (lf 8120901705) (lf 8120901705)) (lf 13872496543863466033208)) (node (node (lf 11745222795) (lf 1130538756333289492) (lf 11745222795) (lf 11745222795)) (node (lf 8389140541) (lf 82473304375316) (lf 8389140541) (lf 8389140541)) (lf 7852564517) (lf 3457325)) (node (node (lf 15369347237) (lf 1130534361642156102) (lf 15369347237) (lf 15369347237)) (node (lf 48933703852103) (lf 7969885235038023893014) (lf 48933703852103) (lf 48933703852103)) (lf 68726792478765) (lf 3441021)) (node (node (lf 130304812916909) (lf 7305739390291907379208) (lf 130304812916909) (lf 130304812916909)) (node (lf 14027415695) (lf 118758396592166) (lf 14027415695) (lf 14027415695)) (lf 7986913395) (lf 2064508))) (node (node (node (lf 13221601413) (lf 139651399532616) (lf 13221601413) (lf 13221601413)) (node (lf 135802102669479) (lf 8560172032700990390284) (lf 135802102669479) (lf 135802102669479)) (node (lf 2056413) (lf 135253218738246) (lf 2056413) (lf 2056413)) (lf 1040507)) (node (node (lf 10134659219) (lf 1130512369127571492) (lf 10134659219) (lf 10134659219)) (node (lf 8523341871) (lf 7231952420594004721684) (lf 8523341871) (lf 8523341871)) (lf 7047274567) (lf 3227973)) (node (node (lf 127005875364007) (lf 16846225512) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912455614661) (lf 8560036937906308562980) (lf 114912455614661) (lf 114912455614661)) (lf 139104396091597) (lf 131952938975276)) (node (node (lf 131403519221927) (lf 7969930263337716285448) (lf 131403519221927) (lf 131403519221927)) (node (lf 6510223437) (lf 1044953872617767000) (lf 6510223437) (lf 6510223437)) (lf 136905641205941) (lf 7527172396562072010796))) (node (node (node (lf 10134560903) (lf 1130485978969063432) (lf 10134560903) (lf 10134560903)) (node (lf 8120639541) (lf 134149814779916) (lf 8120639541) (lf 8120639541)) (node (lf 1843297) (lf 134154915053656) (lf 1843297) (lf 1843297)) (lf 14093884496544902398014)) (node (node (lf 12282159251) (lf 138001998282822) (lf 12282159251) (lf 12282159251)) (node (lf 175926223028280) (lf 118757188632596) (lf 175926223028280) (lf 175926223028280)) (lf 15503777959) (lf 3375457)) (node (node (lf 15637880997) (lf 7231754255613330292744) (lf 15637880997) (lf 15637880997)) (node (lf 128107132035209) (lf 9076626836764408348708) (lf 128107132035209) (lf 128107132035209)) (lf 13503521126143666995246) (lf 1474612)) (node (node (lf 12953460909) (lf 6051171644292049518604) (lf 12953460909) (lf 12953460909)) (node (lf 16309215443) (lf 7969885253729721565240) (lf 16309215443) (lf 16309215443)) (lf 140204444672243) (lf 136351119769646))) (node (node (node (lf 11476770955) (lf 16845471756) (lf 11476770955) (lf 11476770955)) (node (lf 516139) (lf 90169483231246) (lf 516139) (lf 516139)) (lf 1892581) (lf 3457297)) (node (node (lf 5973155861) (lf 1130537659237564472) (lf 5973155861) (lf 5973155861)) (node (lf 125358017388676) (lf 7305658333195195957270) (lf 125358017388676) (lf 125358017388676)) (lf 16712016101) (lf 3285391)) (node (node (lf 15772000427) (lf 7674521149379438624776) (lf 15772000427) (lf 15772000427)) (node (lf 59928820162573) (lf 9076861023945032040484) (lf 59928820162573) (lf 59928820162573)) (lf 1657386792662171728) (lf 136352327729216)) (node (node (lf 64325255864357) (lf 7305586270103599759372) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804116164807) (lf 134152767569976) (lf 135804116164807) (lf 135804116164807)) (lf 9372063017957968363734) (lf 7527172402059630149686)))) (node (node (node (node (lf 1409392645) (lf 9371846814931498893376) (lf 1409392645) (lf 1409392645)) (node (lf 31339772698647) (lf 1044931879969292300) (lf 31339772698647) (lf 31339772698647)) (node (lf 136904298930377) (lf 134153572876356) (lf 136904298930377) (lf 136904298930377)) (lf 136905775456473)) (node (node (lf 1171591) (lf 1130504671606538262) (lf 1171591) (lf 1171591)) (node (lf 12953559221) (lf 7305649324896429572116) (lf 12953559221) (lf 12953559221)) (lf 15638241477) (lf 3424567)) (node (node (lf 99517413499013) (lf 1130531063778312272) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933166964745) (lf 8707800033984021921814) (lf 48933166964745) (lf 48933166964745)) (lf 68726792233005) (lf 3359103)) (node (node (lf 130304812884109) (lf 7305793433487435923464) (lf 130304812884109) (lf 130304812884109)) (node (lf 16040681671) (lf 891813893100847160) (lf 16040681671) (lf 16040681671)) (lf 16577880275) (lf 136355548954736))) (node (node (node (lf 7231862348606289805445) (lf 131955086458956) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7010591510958326464662) (lf 108861046964236) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 137453719142602) (lf 118761215164496) (lf 137453719142602) (lf 137453719142602)) (lf 2056427)) (node (node (lf 14161207443) (lf 138000521805862) (lf 14161207443) (lf 14161207443)) (node (lf 17114341567) (lf 7305793440084505690132) (lf 17114341567) (lf 17114341567)) (lf 7986798663) (lf 3211591)) (node (node (lf 11208532105) (lf 1130537662861443182) (lf 11208532105) (lf 11208532105)) (node (lf 114912455614601) (lf 891809494249029668) (lf 114912455614601) (lf 114912455614601)) (lf 139104127590573) (lf 98967723868206)) (node (node (lf 7010555477762724118670) (lf 114358336749576) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 7584096337) (lf 15839133804) (lf 7584096337) (lf 7584096337)) (lf 1135043461982863540) (lf 9371864818334892130348))) (node (node (node (lf 11208351879) (lf 1130511267736879112) (lf 11208351879) (lf 11208351879)) (node (lf 136901614297269) (lf 6051207674188580175886) (lf 136901614297269) (lf 136901614297269)) (node (lf 1585320401457348688) (lf 134155988795496) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 140204511772862)) (node (node (lf 14429642887) (lf 138004548419692) (lf 14429642887) (lf 14429642887)) (node (lf 12953526449) (lf 127553281785876) (lf 12953526449) (lf 12953526449)) (lf 13282196226605860044900) (lf 3490145)) (node (node (lf 15637815433) (lf 792711608869699592) (lf 15637815433) (lf 15637815433)) (node (lf 8560226109437932765320) (lf 8560172045895129923620) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16175194287) (lf 139650057355316)) (node (node (lf 1080969475564880044) (lf 78074720927756) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1761367) (lf 7969930289725995352120) (lf 1761367) (lf 1761367)) (lf 140204444672215) (lf 9372080992216517935150))) (node (node (node (lf 909820592747806859) (lf 16845488142) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 1548459) (lf 101164599672846) (lf 1548459) (lf 1548459)) (lf 1990887) (lf 3424537)) (node (node (lf 1237135) (lf 1130517868833275972) (lf 1237135) (lf 1237135)) (node (lf 12027736550504451858438) (lf 891809493309505558) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 16175145161) (lf 3457393)) (node (node (lf 59926403915789) (lf 7969732104954111623176) (lf 59926403915789) (lf 59926403915789)) (node (lf 112713566560397) (lf 7231952430489609371686) (lf 112713566560397) (lf 112713566560397)) (lf 132507192074449) (lf 1638472)) (node (node (lf 101716973740181) (lf 6125057699778824273932) (lf 101716973740181) (lf 101716973740181)) (node (lf 972895731106496662) (lf 8560181070686570725444) (lf 972895731106496662) (lf 972895731106496662)) (lf 9372063017957162926262) (lf 9150485880549023481910))))) (node (node (node (node (node (lf 1106053) (lf 136351656640566) (lf 1106053) (lf 1106053)) (node (lf 103916265447573) (lf 8560027917512914272268) (lf 103916265447573) (lf 103916265447573)) (node (lf 66526963769431) (lf 9002947964452679057476) (lf 66526963769431) (lf 66526963769431)) (lf 66528440393785)) (node (node (lf 112711552835717) (lf 1130504671472320532) (lf 112711552835717) (lf 112711552835717)) (node (lf 1466539) (lf 118756785979406) (lf 1466539) (lf 1466539)) (lf 7852597349) (lf 3326245)) (node (node (lf 1835200) (lf 1130537660042870852) (lf 1835200) (lf 1835200)) (node (lf 15503909063) (lf 7674674279463350894614) (lf 15503909063) (lf 15503909063)) (lf 15906726091) (lf 3424633)) (node (node (lf 95119232770189) (lf 882802293115224072) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886822541) (lf 101166210285606) (lf 130305886822541) (lf 130305886822541)) (lf 132507057660081) (lf 117661435084876))) (node (node (node (lf 4630814725) (lf 8855355999663247949896) (lf 4630814725) (lf 4630814725)) (node (lf 93696104730989123407855638) (lf 7674674273965792755724) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 136354476007624) (lf 114362497499206) (lf 136354476007624) (lf 136354476007624)) (lf 136904835801273)) (node (node (lf 5435924489) (lf 1130531059885998102) (lf 5435924489) (lf 5435924489)) (node (lf 16980091053) (lf 828759098391986196) (lf 16980091053) (lf 16980091053)) (lf 16443547845) (lf 3440961)) (node (node (lf 1324114369164197927) (lf 1130531064315183192) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 57730333745221) (lf 129752439291926) (lf 57730333745221) (lf 57730333745221)) (lf 132507057873069) (lf 3539327)) (node (node (lf 8707709974640019669132) (lf 9002893888271801679880) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114362766901390) (lf 972885283463430212) (lf 114362766901390) (lf 114362766901390)) (lf 68727597867061) (lf 139654889193596))) (node (node (node (lf 1543626759) (lf 136353804124246) (lf 1543626759) (lf 1543626759)) (node (lf 9076653868811560468630) (lf 8707836057283482812428) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305037) (lf 130855843250256) (lf 15101305037) (lf 15101305037)) (lf 1139548161054703836)) (node (node (lf 12080816274) (lf 1130522264866586662) (lf 12080816274) (lf 12080816274)) (node (lf 17114325167) (lf 8560181044298291658772) (lf 17114325167) (lf 17114325167)) (lf 15638257863) (lf 3457357)) (node (node (lf 12416508041) (lf 16846340214) (lf 12416508041) (lf 12416508041)) (node (lf 128107132035269) (lf 7231952429390097743908) (lf 128107132035269) (lf 128107132035269)) (lf 8855504637150434525356) (lf 136351119769646)) (node (node (lf 8781505959233624260750) (lf 9076842994153359736840) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15101206729) (lf 7674728341350577111096) (lf 15101206729) (lf 15101206729)) (lf 66528440377431) (lf 7896026214343152943150))) (node (node (node (lf 1122313) (lf 1130533257969762312) (lf 1122313) (lf 1122313)) (node (lf 16711622837) (lf 7231862345302922264590) (lf 16711622837) (lf 16711622837)) (node (lf 15101305041) (lf 135255903092846) (lf 15101305041) (lf 15101305041)) (lf 3350935)) (node (node (lf 3825393685) (lf 1130511270958104632) (lf 3825393685) (lf 3825393685)) (node (lf 1459221259681832964) (lf 792723704437309462) (lf 1459221259681832964) (lf 1459221259681832964)) (lf 136905372803303) (lf 3342691)) (node (node (lf 1044936279761125512) (lf 7674512142180183867400) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 15772262603) (lf 114360215797796) (lf 15772262603) (lf 15772262603)) (lf 17114718383) (lf 117659958689846)) (node (node (lf 16308936883) (lf 7305577262904345001996) (lf 16308936883) (lf 16308936883)) (node (lf 103367511432038939215151126) (lf 114361557975096) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 140204310421719) (lf 109963242962996)))) (node (node (node (node (lf 1204359) (lf 9372026953419035902006) (lf 1204359) (lf 1204359)) (node (lf 6936804533563976614036) (lf 6789149493632830849036) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 66526963769417) (lf 8707836088069808390212) (lf 66526963769417) (lf 66526963769417)) (lf 66528306077785)) (node (node (lf 112161729912970) (lf 1130533258775068692) (lf 112161729912970) (lf 112161729912970)) (node (lf 1548349) (lf 792716007721582612) (lf 1548349) (lf 1548349)) (lf 7315693637) (lf 3309863)) (node (node (lf 1315106070263537668) (lf 1130522267014070342) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 48933166964805) (lf 8560172038198548529174) (lf 48933166964805) (lf 48933166964805)) (lf 9224444023324234301610) (lf 3219847)) (node (node (lf 97318390243469) (lf 1044931879700856840) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854107422429315212) (lf 108862791794726) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1085498367919390896) (lf 1835104))) (node (node (node (lf 13221568645) (lf 131954818023496) (lf 13221568645) (lf 13221568645)) (node (lf 135802102669491) (lf 7305793435686459179020) (lf 135802102669491) (lf 135802102669491)) (node (lf 778315) (lf 127556637229126) (lf 778315) (lf 778315)) (lf 1121531562716496056)) (node (node (lf 149538950184968) (lf 1130538756467507222) (lf 149538950184968) (lf 149538950184968)) (node (lf 8523358271) (lf 972874286468104212) (lf 8523358271) (lf 8523358271)) (lf 1892455) (lf 3547567)) (node (node (lf 11745419399) (lf 16846094424) (lf 11745419399) (lf 11745419399)) (node (lf 48933703852041) (lf 792724804888477732) (lf 48933703852041) (lf 48933703852041)) (lf 139104396091621) (lf 109962706092076)) (node (node (lf 11142328850567594852366) (lf 7969885227341442498568) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1712209) (lf 13288996934) (lf 1712209) (lf 1712209)) (lf 139104664576181) (lf 9371729710346070769708))) (node (node (node (lf 4764917767) (lf 139654620758136) (lf 4764917767) (lf 4764917767)) (node (lf 4362543159) (lf 127552744914956) (lf 4362543159) (lf 4362543159)) (node (lf 6510338135) (lf 127557845188696) (lf 6510338135) (lf 6510338135)) (lf 9335178535360133824700)) (node (node (lf 5838659591) (lf 16845684774) (lf 5838659591) (lf 5838659591)) (node (lf 1441187619047702584) (lf 9002947938064399990804) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 16040911015) (lf 3293521)) (node (node (lf 11879620745) (lf 6124949611188743929864) (lf 11879620745) (lf 11879620745)) (node (lf 128106595131529) (lf 8707691955289546227748) (lf 128106595131529) (lf 128106595131529)) (lf 1957999) (lf 105565196386356)) (node (node (lf 12953460911) (lf 134149546344456) (lf 12953460911) (lf 12953460911)) (node (lf 132506252353741) (lf 8781532985775163473976) (lf 132506252353741) (lf 132506252353741)) (lf 66528440148023) (lf 7379562416274619760686))) (node (node (node (lf 13490004101) (lf 16845438984) (lf 13490004101) (lf 13490004101)) (node (lf 499763) (lf 8781388847497343172622) (lf 499763) (lf 499763)) (lf 876645) (lf 3514795)) (node (node (lf 5973155863) (lf 1130531062167699512) (lf 5973155863) (lf 5973155863)) (node (lf 112163609419908) (lf 8560027923010472411158) (lf 112163609419908) (lf 112163609419908)) (lf 136905372803301) (lf 3342697)) (node (node (lf 3154485291) (lf 6124994647185017716744) (lf 3154485291) (lf 3154485291)) (node (lf 1679437) (lf 118758262374436) (lf 1679437) (lf 1679437)) (lf 62129856946257) (lf 112163071557696)) (node (node (lf 1089971177462849682) (lf 81373255860236) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 135804250415303) (lf 127555697705016) (lf 135804250415303) (lf 135804250415303)) (lf 140204310323383) (lf 138550545711156)))) (node (node (node (node (lf 872488965) (lf 8855337980866691924032) (lf 872488965) (lf 872488965)) (node (lf 9002857884217955877012) (lf 882802293383659532) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709622509769) (lf 127556503011396) (lf 123709622509769) (lf 123709622509769)) (lf 136905775554793)) (node (node (lf 1171595) (lf 16845537300) (lf 1171595) (lf 1171595)) (node (lf 4094074925) (lf 6125057704176870785044) (lf 4094074925) (lf 4094074925)) (lf 6778560549) (lf 3359023)) (node (node (lf 12148056197) (lf 1130537660177088582) (lf 12148056197) (lf 12148056197)) (node (lf 57729796874311) (lf 8781541974282720559126) (lf 57729796874311) (lf 57729796874311)) (lf 68727060930637) (lf 3473789)) (node (node (lf 130304007577741) (lf 7674674271766769500168) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040730823) (lf 129753513033766) (lf 16040730823) (lf 16040730823)) (lf 16577896691) (lf 2080894))) (node (node (node (lf 11074183301) (lf 9150666034429723279432) (lf 11074183301) (lf 11074183301)) (node (lf 135802102669463) (lf 107761535320076) (lf 135802102669463) (lf 135802102669463)) (node (lf 1728715) (lf 8560262142076933308496) (lf 1728715) (lf 1728715)) (lf 2072827)) (node (node (lf 12013707411) (lf 1130531060825522212) (lf 12013707411) (lf 12013707411)) (node (lf 12953575607) (lf 7674674278363839266836) (lf 12953575607) (lf 12953575607)) (lf 7047274535) (lf 3293509)) (node (node (lf 1035927981531652230) (lf 1130534364192292972) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 119310502125765) (lf 91270471270436) (lf 119310502125765) (lf 119310502125765)) (lf 139104396091565) (lf 136350985551916)) (node (node (lf 131403519221903) (lf 8560226073697495678984) (lf 131403519221903) (lf 131403519221903)) (node (lf 7583965261) (lf 1062968271127281752) (lf 7583965261) (lf 7583965261)) (lf 139104664461493) (lf 9150485875051465343020))) (node (node (node (lf 11208302727) (lf 1130494775062216712) (lf 11208302727) (lf 11208302727)) (node (lf 8120705081) (lf 135249326424076) (lf 8120705081) (lf 8120705081)) (node (lf 12986944728738600517712) (lf 135254426697816) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 14093884496544365527102)) (node (node (lf 14429642899) (lf 138002669371472) (lf 14429642899) (lf 14429642899)) (node (lf 175926223011896) (lf 8707908119275567382548) (lf 175926223011896) (lf 175926223011896)) (lf 9076870068535266164902) (lf 3408225)) (node (node (lf 15637717129) (lf 7305541231908302716936) (lf 15637717129) (lf 15637717129)) (node (lf 128107668906121) (lf 101166076067876) (lf 128107668906121) (lf 128107668906121)) (lf 16175194347) (lf 131953475846196)) (node (node (lf 16174686381) (lf 792711609138135052) (lf 16174686381) (lf 16174686381)) (node (lf 14430134419) (lf 8560181064089500958776) (lf 14430134419) (lf 14430134419)) (lf 136905775538391) (lf 9298239972726016966702))) (node (node (node (lf 11476787339) (lf 138000521609230) (lf 11476787339) (lf 11476787339)) (node (lf 94905178124558540946620442) (lf 936845489046421518) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 1925349) (lf 3490065)) (node (node (lf 5973155849) (lf 1130538758749208632) (lf 5973155849) (lf 5973155849)) (node (lf 1630279) (lf 8781397859094644441110) (lf 1630279) (lf 1630279)) (lf 15638241481) (lf 3342703)) (node (node (lf 11745452171) (lf 8559964864919107715080) (lf 11745452171) (lf 11745452171)) (node (lf 59928551661581) (lf 129753378816036) (lf 59928551661581) (lf 59928551661581)) (lf 132507192107241) (lf 138551351017536)) (node (node (lf 64325255864341) (lf 7969669056758351577100) (lf 64325255864341) (lf 64325255864341)) (node (lf 118211661586583) (lf 135252279214136) (lf 118211661586583) (lf 118211661586583)) (lf 9372063017957968363702) (lf 109963377180726)))) (node (node (node (node (lf 2483134469) (lf 112163071557696) (lf 2483134469) (lf 2483134469)) (node (lf 65424767508519) (lf 1107982274752593932) (lf 65424767508519) (lf 65424767508519)) (node (lf 123159866687688) (lf 135253084520516) (lf 123159866687688) (lf 123159866687688)) (lf 136905775456441)) (node (node (lf 1433743) (lf 1130511268676403222) (lf 1433743) (lf 1433743)) (node (lf 12953559213) (lf 8560027921910960783380) (lf 12953559213) (lf 12953559213)) (lf 15638241445) (lf 3359035)) (node (node (lf 125906229502117) (lf 1130533262801600592) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259986953) (lf 114359276273686) (lf 57729259986953) (lf 57729259986953)) (lf 110016824881924623630630988) (lf 3383707)) (node (node (lf 6936768500368374268044) (lf 7674728314962298044424) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13624729743) (lf 936849889374634040) (lf 13624729743) (lf 13624729743)) (lf 16577880243) (lf 138554572243056))) (node (node (node (lf 1105927) (lf 138552156323916) (lf 1105927) (lf 1105927)) (node (lf 9076653869361651925158) (lf 7969930265536739541004) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810525) (lf 8707908152260916215888) (lf 1810525) (lf 1810525)) (lf 14020088513050675347548)) (node (node (lf 14161436819) (lf 1130504672680280102) (lf 14161436819) (lf 14161436819)) (node (lf 12819292335) (lf 7674728321559367811092) (lf 12819292335) (lf 12819292335)) (lf 7986798631) (lf 3260743)) (node (node (lf 15637733541) (lf 1130538762373087342) (lf 15637733541) (lf 15637733541)) (node (lf 128107668906183) (lf 972874287541846052) (lf 128107668906183) (lf 128107668906183)) (lf 130307497500845) (lf 100067235512366)) (node (node (lf 8781505959783715651750) (lf 8560262102494514708488) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12396716473473078755400) (lf 15973351534) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 1117027414004498612) (lf 131952938975276))) (node (node (node (lf 13355835527) (lf 1130512367248523272) (lf 13355835527) (lf 13355835527)) (node (lf 12953526455) (lf 82472901722126) (lf 12953526455) (lf 12953526455)) (node (lf 1585320401457315920) (lf 135255500439656) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 140204511707326)) (node (node (lf 14429905047) (lf 138004682637422) (lf 14429905047) (lf 14429905047)) (node (lf 869299194305118384) (lf 129752305074196) (lf 869299194305118384) (lf 869299194305118384)) (lf 13282160193960349040712) (lf 3514795)) (node (node (lf 15637880969) (lf 78074452492296) (lf 15637880969) (lf 15637880969)) (node (lf 8560262142083443769480) (lf 107763145932836) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 17114718443) (lf 105565330604086)) (node (node (lf 1466419) (lf 5534689831825006821388) (lf 1466419) (lf 1466419)) (node (lf 65426915254343) (lf 8560226100085774745656) (lf 65426915254343) (lf 65426915254343)) (lf 140204444672183) (lf 7084369478396991160372))) (node (node (node (lf 1155085) (lf 1130485979774369812) (lf 1155085) (lf 1155085)) (node (lf 2056381) (lf 7969876223440722624526) (lf 2056381) (lf 2056381)) (lf 1990891) (lf 3178789)) (node (node (lf 1564823) (lf 1130522266879852612) (lf 1564823) (lf 1564823)) (node (lf 1468229559387742214) (lf 1044931880640380950) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 16712016073) (lf 3482023)) (node (node (lf 11068532865973856059404) (lf 90169080578056) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 130306155323589) (lf 7305739406784581795878) (lf 130306155323589) (lf 130306155323589)) (lf 132507192074417) (lf 131954818023496)) (node (node (lf 134702591025331) (lf 792723703766220812) (lf 134702591025331) (lf 134702591025331)) (node (lf 1108004270019068054) (lf 108864805060676) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 9372058511608756486326) (lf 9298059833138968330294))))) (node (node (node (node (node (lf 1138821) (lf 8855401025763917086774) (lf 1138821) (lf 1138821)) (node (lf 134702591025301) (lf 8781388846397831544844) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510288983) (lf 9076734940747651481668) (lf 6510288983) (lf 6510288983)) (lf 66528440295513)) (node (node (lf 94567463469188) (lf 1130511268542185492) (lf 94567463469188) (lf 94567463469188)) (node (lf 2056371) (lf 127552879132686) (lf 2056371) (lf 2056371)) (lf 7047258181) (lf 3162407)) (node (node (lf 1315079681447600132) (lf 1130538759554515012) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1035945575462789254) (lf 8560117995003019984918) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 15906726059) (lf 3449251)) (node (node (lf 130303739125925) (lf 891809492369981448) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854109071898132676) (lf 7674728331454972461094) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 132506789224625) (lf 136353133035596))) (node (node (node (lf 9463472261) (lf 9150503904843137646664) (lf 9463472261) (lf 9463472261)) (node (lf 93696104703966975552176150) (lf 8560117989505461846028) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 778333) (lf 8560262136579375169606) (lf 778333) (lf 778333)) (lf 1121531563521933528)) (node (node (lf 149534520999944) (lf 1130533258909286422) (lf 149534520999944) (lf 149534520999944)) (node (lf 1135012671898681516) (lf 882802293920530452) (lf 1135012671898681516) (lf 1135012671898681516)) (lf 16443547813) (lf 3473729)) (node (node (lf 1324114368627269638) (lf 1130533263338471512) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 48933166948361) (lf 130851950936086) (lf 48933166948361) (lf 48933166948361)) (lf 139104127639757) (lf 95669054717996)) (node (node (lf 8707709976289488437388) (lf 9076680864566774104072) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130855844003982) (lf 13154779204) (lf 130855844003982) (lf 130855844003982)) (lf 13724918087124272316468) (lf 95669054717996))) (node (node (node (lf 2617368583) (lf 131956428636256) (lf 2617368583) (lf 2617368583)) (node (lf 1515577) (lf 9076770938758344933388) (lf 1515577) (lf 1515577)) (node (lf 16980386013) (lf 134154378182736) (lf 16980386013) (lf 16980386013)) (lf 1139548161054703804)) (node (node (lf 98966046916740) (lf 1130533259983028262) (lf 98966046916740) (lf 98966046916740)) (node (lf 2089151) (lf 108861583835156) (lf 2089151) (lf 2089151)) (lf 15638257831) (lf 3178833)) (node (node (lf 15637880999) (lf 5239505895649074839560) (lf 15637880999) (lf 15637880999)) (node (lf 114912455598217) (lf 7305739405685070168100) (lf 114912455598217) (lf 114912455598217)) (lf 9298240007368015970476) (lf 138550143057966)) (node (node (lf 11879702701) (lf 127552476479496) (lf 11879702701) (lf 11879702701)) (node (lf 16174948553) (lf 7969876246530466807864) (lf 16174948553) (lf 16174948553)) (lf 66528440377399) (lf 9150404811357684154414))) (node (node (node (lf 73735) (lf 1130534357481406472) (lf 73735) (lf 73735)) (node (lf 16711688377) (lf 7305649321597894688782) (lf 16711688377) (lf 16711688377)) (node (lf 15101272273) (lf 135256305746036) (lf 15101272273) (lf 15101272273)) (lf 3416479)) (node (node (lf 5972877333) (lf 1130512370469748792) (lf 5972877333) (lf 5972877333)) (node (lf 125907840344261) (lf 6789140491931134230550) (lf 125907840344261) (lf 125907840344261)) (lf 16175145191) (lf 3178857)) (node (node (lf 1044936280432230536) (lf 8559955857719852957704) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 13758980235) (lf 8560262117887677497380) (lf 13758980235) (lf 13758980235)) (lf 9372026984762366017710) (lf 136351656640566)) (node (node (lf 12282388627) (lf 7674512144379207122956) (lf 12282388627) (lf 12282388627)) (node (lf 119311441748167) (lf 8560262128882793775160) (lf 119311441748167) (lf 119311441748167)) (lf 140204310421687) (lf 9150485879449511854132)))) (node (node (node (node (lf 1204363) (lf 9372062982216054931510) (lf 1204363) (lf 1204363)) (node (lf 9002857885867424759972) (lf 8707610877302113878028) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510288969) (lf 118760409858116) (lf 6510288969) (lf 6510288969)) (lf 66528306077753)) (node (node (lf 112161729912964) (lf 1130534358286712852) (lf 112161729912964) (lf 112161729912964)) (node (lf 4362575925) (lf 7674521155976508391444) (lf 4362575925) (lf 4362575925)) (lf 7315693605) (lf 3326247)) (node (node (lf 12148121765) (lf 1130531063107223622) (lf 12148121765) (lf 12148121765)) (node (lf 57729259987013) (lf 107762206408726) (lf 57729259987013) (lf 57729259987013)) (lf 1941613) (lf 3391869)) (node (node (lf 130304007577765) (lf 11812274184) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027415751) (lf 114360350015526) (lf 14027415751) (lf 14027415751)) (lf 1085498367650955440) (lf 1966192))) (node (node (node (lf 10000375941) (lf 136352864600136) (lf 10000375941) (lf 10000375941)) (node (lf 135802505339063) (lf 7674728317161321299980) (lf 135802505339063) (lf 135802505339063)) (node (lf 1810643) (lf 129755660517446) (lf 1810643) (lf 1810643)) (lf 1121530463204868280)) (node (node (lf 1204243) (lf 16845553686) (lf 1204243) (lf 1204243)) (node (lf 4228309039) (lf 1044931880506163220) (lf 4228309039) (lf 4228309039)) (lf 7449944167) (lf 3178821)) (node (node (lf 15503646887) (lf 1130533264412213352) (lf 15503646887) (lf 15503646887)) (node (lf 57729796874249) (lf 6789149506826970382372) (lf 57729796874249) (lf 57729796874249)) (lf 132507057823949) (lf 1409068)) (node (node (lf 97318524510375) (lf 8560181037701221892104) (lf 97318524510375) (lf 97318524510375)) (node (lf 5436448841) (lf 1062963873080770640) (lf 5436448841) (lf 5436448841)) (lf 139104933028069) (lf 7527136367765052981292))) (node (node (node (lf 4765048839) (lf 9372081028500401651824) (lf 4765048839) (lf 4765048839)) (node (lf 8120639543) (lf 129751768203276) (lf 8120639543) (lf 8120639543)) (node (lf 8523620447) (lf 129756868477016) (lf 8523620447) (lf 8523620447)) (lf 14093884496544902529118)) (node (node (lf 5838921751) (lf 138001058758712) (lf 5838921751) (lf 5838921751)) (node (lf 1441187619047702584) (lf 114359142055956) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 16577781959) (lf 3490135)) (node (node (lf 15637815461) (lf 792710509358055432) (lf 15637815461) (lf 15637815461)) (node (lf 128107668971721) (lf 8781478931584518651940) (lf 128107668971721) (lf 128107668971721)) (lf 69826572574767) (lf 109963242962996)) (node (node (lf 16174686383) (lf 135249057988616) (lf 16174686383) (lf 16174686383)) (node (lf 132506252353737) (lf 107764488110136) (lf 132506252353737) (lf 132506252353737)) (lf 69826975260759) (lf 109962840309806))) (node (node (node (lf 109960357789828) (lf 1130504670935449612) (lf 109960357789828) (lf 109960357789828)) (node (lf 499755) (lf 9002749776382260445198) (lf 499755) (lf 499755)) (lf 876647) (lf 3547567)) (node (node (lf 3825377289) (lf 1130533261190987832) (lf 3825377289) (lf 3825377289)) (node (lf 1026932878649892996) (lf 8781388851895389683734) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 16175145189) (lf 3244397)) (node (node (lf 11745468587) (lf 7231799291609604079624) (lf 11745468587) (lf 11745468587)) (node (lf 59928820162629) (lf 8781695104366632828964) (lf 59928820162629) (lf 59928820162629)) (lf 62129856913489) (lf 1572928)) (node (node (lf 1482805) (lf 792716007184711692) (lf 1482805) (lf 1482805)) (node (lf 119311441649815) (lf 129754720993336) (lf 119311441649815) (lf 119311441649815)) (lf 140204310192311) (lf 7379562420672666271798)))) (node (node (node (node (lf 2483101701) (lf 9150485886046581620800) (lf 2483101701) (lf 2483101701)) (node (lf 9002857885867424645268) (lf 936845488912203788) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 136904298930391) (lf 129755526299716) (lf 136904298930391) (lf 136904298930391)) (lf 136905775554777)) (node (node (lf 11745222795) (lf 1130494776001740822) (lf 11745222795) (lf 11745222795)) (node (lf 8389107765) (lf 792723704303091732) (lf 8389107765) (lf 8389107765)) (lf 15906709733) (lf 3457327)) (node (node (lf 15369412773) (lf 1130538759688732742) (lf 15369412773) (lf 15369412773)) (node (lf 44535120453641) (lf 108861718052886) (lf 44535120453641) (lf 44535120453641)) (lf 68727060930605) (lf 3506557)) (node (node (lf 130304812884133) (lf 8560117987306438590472) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027382927) (lf 135251071254566) (lf 14027382927) (lf 14027382927)) (lf 16443662547) (lf 136353804124246))) (node (node (node (lf 13221666949) (lf 9372062992111659581512) (lf 13221666949) (lf 13221666949)) (node (lf 135801968418967) (lf 7969885229540465754124) (lf 135801968418967) (lf 135801968418967)) (node (lf 2056403) (lf 8707836094666878156880) (lf 2056403) (lf 2056403)) (lf 2089211)) (node (node (lf 14161191059) (lf 1130537657895387172) (lf 14161191059) (lf 14161191059)) (node (lf 12953575599) (lf 8560117993903508357140) (lf 12953575599) (lf 12953575599)) (lf 7449927751) (lf 3342661)) (node (node (lf 11879637157) (lf 1130537662727225452) (lf 11879637157) (lf 11879637157)) (node (lf 110514274869385) (lf 828759099465728036) (lf 110514274869385) (lf 110514274869385)) (lf 132507057627309) (lf 138550008840236)) (node (node (lf 131403384971407) (lf 9002947931467330224136) (lf 131403384971407) (lf 131403384971407)) (node (lf 6510223433) (lf 14496956504) (lf 6510223433) (lf 6510223433)) (lf 1135043461982863588) (lf 9371846803936382615596))) (node (node (node (lf 13355786375) (lf 138000521560072) (lf 13355786375) (lf 13355786375)) (node (lf 106115288719541) (lf 6051198666989325418510) (lf 106115288719541) (lf 106115288719541)) (node (lf 12986944728738600517712) (lf 129757942218856) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 115457101795695841518534718)) (node (node (lf 118209782145171) (lf 138003206242392) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953575609) (lf 8781695095570539806740) (lf 12953575609) (lf 12953575609)) (lf 1908841) (lf 3440993)) (node (node (lf 12416589961) (lf 7674476113383164837896) (lf 12416589961) (lf 12416589961)) (node (lf 8560262142083443769540) (lf 7305793448880598712356) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16175194343) (lf 136351522422836)) (node (node (lf 132504104607917) (lf 6789041407241773760524) (lf 132504104607917) (lf 132504104607917)) (node (lf 16309182611) (lf 8781541992974418231352) (lf 16309182611) (lf 16309182611)) (lf 136905775538359) (lf 9298276001523035996206))) (node (node (node (lf 13624270987) (lf 1130517865209397262) (lf 13624270987) (lf 13624270987)) (node (lf 1564861) (lf 11812323342) (lf 1564861) (lf 1564861)) (lf 1990885) (lf 3522833)) (node (node (lf 1261056277933637652) (lf 16845832248) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 1468229559387750471) (lf 91269531746326) (lf 1468229559387750471) (lf 1468229559387750471)) (lf 136905372803273) (lf 3375473)) (node (node (lf 1053937981860438154) (lf 82472499068936) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 100344827939109294114947084) (lf 135250937036836) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 132507192107217) (lf 139650862661696)) (node (node (lf 64324987297813) (lf 9076473701182937939980) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116066455) (lf 7674737355146901635140) (lf 135804116066455) (lf 135804116066455)) (lf 9372063017957968232630) (lf 7896107283534492270646)))) (node (node (node (node (lf 4630618117) (lf 9371864829330008408128) (lf 4630618117) (lf 4630618117)) (node (lf 65424767508503) (lf 11812306956) (lf 65424767508503) (lf 65424767508503)) (node (lf 136354476007638) (lf 7969930297422576746566) (lf 136354476007638) (lf 136354476007638)) (lf 136905775325369)) (node (node (lf 1006739465) (lf 1130512368188047382) (lf 1006739465) (lf 1006739465)) (node (lf 16980123837) (lf 90169885884436) (lf 16980123837) (lf 16980123837)) (lf 16443613413) (lf 3350935)) (node (node (lf 125906229436549) (lf 1130534362313244752) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933703852101) (lf 118757322850326) (lf 48933703852101) (lf 48933703852101)) (lf 110016382146554406048989228) (lf 3441023)) (node (node (lf 8707709976289488486564) (lf 7969876220142187741192) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040681615) (lf 972878686393663544) (lf 16040681615) (lf 16040681615)) (lf 16309182643) (lf 139654083887216))) (node (node (node (lf 1543577607) (lf 139651667968076) (lf 1543577607) (lf 1543577607)) (node (lf 9076653869361651925142) (lf 8560226075896518934540) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321741) (lf 9076843033735778336848) (lf 6510321741) (lf 6510321741)) (lf 14020088513050675216444)) (node (node (lf 945853788350218387) (lf 1130511269750145062) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1564855) (lf 8560172037099036901396) (lf 1564855) (lf 1564855)) (lf 6912794663) (lf 3293511)) (node (node (lf 12416589991) (lf 16846274670) (lf 12416589991) (lf 12416589991)) (node (lf 119310502125705) (lf 1044931881579905060) (lf 119310502125705) (lf 119310502125705)) (lf 139104127393965) (lf 112161863598126)) (node (node (lf 8781442908838841073806) (lf 118756383326216) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027432137) (lf 16376004724) (lf 14027432137) (lf 14027432137)) (lf 1135041812513980596) (lf 9372026947921477763116))) (node (node (node (lf 11208417415) (lf 1130517864806744072) (lf 11208417415) (lf 11208417415)) (node (lf 136902151184567) (lf 6125057700878335901710) (lf 136902151184567) (lf 136902151184567)) (node (lf 1585320401323098192) (lf 130857722298476) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 1148555360443678910)) (node (node (lf 118209782145159) (lf 138005085290612) (lf 118209782145159) (lf 118209782145159)) (node (lf 1613893) (lf 130851816718356) (lf 1613893) (lf 1613893)) (lf 13282196222757368004680) (lf 3539297)) (node (node (lf 828759099600830600) (lf 792714907404632072) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8560262142083443753096) (lf 7969885242734605287460) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16040943791) (lf 109963377180726)) (node (node (lf 3691421747) (lf 6124985642184786214924) (lf 3691421747) (lf 3691421747)) (node (lf 48934106488855) (lf 8707800052675719594040) (lf 48934106488855) (lf 48934106488855)) (lf 136905775440087) (lf 7527091336166825705524))) (node (node (node (lf 5167489035) (lf 1130493676355878932) (lf 5167489035) (lf 5167489035)) (node (lf 1564851) (lf 108861181181966) (lf 1564851) (lf 1564851)) (lf 133056612319460) (lf 3195173)) (node (node (lf 1564815) (lf 1130531062973005892) (lf 1564815) (lf 1564815)) (node (lf 14430052551) (lf 11812388886) (lf 14430052551) (lf 14430052551)) (lf 9150666052579048063176) (lf 3277173)) (node (node (lf 97318390292645) (lf 7305658325498614562824) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724033677) (lf 7674674288259443916838) (lf 114912724033677) (lf 114912724033677)) (lf 132507191877809) (lf 136352864600136)) (node (node (lf 134702322573477) (lf 6789140486433576091660) (lf 134702322573477) (lf 134702322573477)) (node (lf 1108004270018969750) (lf 7969930296323065118788) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 2039929) (lf 9371846809433940754486))))))
set_option maxRecDepth 524288 in
private def p22578 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18dc0474c9780c6325a6e1c37f05dd37061428281047935262598d4905ed36fe10485fa9b5f0c946d74dab896a36ac09441a784020a2a0d0c1a104f6069a6dec431074d368e0118da28183030400780869b7712c46d58d349ad70cfc1f68d30997b140c2a0468789661a1c65e8d2698ef0af463b46b983de031a347c69f0d1d1a1e34386b9025235ac17d4db987b603826dbc02919d536d61b1838a9b6701440374db18a0631a26d7c02319c2320c6d14dad8c1234146d5ccf909bd36a66a184dc995f185c6574da7886a10026d2c3630745368e24382e49b4306440434d9f99ca10ec05d83d89b3b06ac0934d9b8c461082102c2050189366625a8d7c8363141c0d84d5f9aea06ac6af4d9780be08e46894d9589660be2236c46d09b9364e242860d1a4d364604b80109b1f0f7c17d4d8d89663512694c0611a51362e03083f7060d362601b82f0999b113c6664d8786c610ea6c2c4910b4d1bc638186f08deb154c347869f0de91a76016806e84eb1c7434e82749b0716542f94d81843635926bcc02900dd35c60278d789abb013c6ae8d048e1b178c1ff46b18d621c340278d709aff009c0374d7d843604a26bdc43507f107ee10281fb051535e66ac83831a0935de1b183a69aa3081c0624d29898a0cf46944d33844234cc6b283839aa21afa1bdc38306f610ea1f9c3f3087535766ae868e998b130c19e8cc49aeb12dc17c4d73805e02220d8c1b1030601d603a817699cf174c23f46e18b320a2a35ac70d0dc211c2321c5410a8a190c67346618cc21ad26b8c6bb1a0535be01780730302021a6b1c49b1ac535b60208d05897a34126b5c3db043203826b4c0191a7d359e25e82210251358e01b8d629acb12fc0944d6386920bc26b0c21907b617e26afc6bf1aa2049a6aec69f0d82340a6adc02f19bd356625d83dd05f51bb6376868e9aaf00143924191832206041454d5599161aea6a9c005001a030a6a8c6d10d19353e23e85669a9b06541c2808a9a97120c26f4d499a86137a6a3c4df1a8b0be46a1c70b0dcd350623e85b69a7f12441724cf1866e33c269ec595094a11fa69dc42505fe107a69cc4a519e534de0178d089a6b088437946ed8d3e1bb426d4d3389760f8c17d4d31899e090e02b83068483090413f82429a5f0384004806e9a5b08740948cf909c134ae23d8d2987de0c1a379c4b5009604a233cc5950c3217e210bc6f30cf1084e10b82790425326617f83f88b830b1464c45bb86c60e922a5c5c108ee16ea2a3c54b08ea151a349c6310886020466d851b02fa1c5437e86929a4f12cc26f4d2589520482691c071010d34862ca85b89a3f12942dc4d1d845e08b41454d1b857a08ea68cc47308ea159a61ccc39186a15ac61b4d17894231fa68ac01d02f6042a2fdc0b3018d17de2fb847b0bf5344e268813499af0adc66b4d11888a0bca383c2250e3e1a6e383869a9a1f12a41794d0d833e069c0b880889a1717d42f9823907f5342603880889a0f05c40084d05843a04a2681c4bf05f1340602782fa8dff1bcc37f4cff83c20a2a67ec037018533ee266847e87d702ec1f583d899f31aac37346cd8da21b32363c70b0d8d33de0b781ba99eb23cc0f8889099e70d2c678c02d05e11fbe23f86390b3610ea389c34909fd1c3e12782550fdd199e38786670daa1162382c7130c2619a6334870499df007401289e299db19f4385c70b0d7133ae029806e8c7b18c431e4ce58c723392674c48706420b8a673c183051533962cb843a99c707c4244802102193386243832509bd337e05980c2811f0b1c32e408d811a001c04745ef8c6e17bc32d4cdd8c6617243274cdb8532146c3204cd98db61b743544cd782de07240e046f98886145437c4cd58c6e0aec32e464b8892192a669c3690c76157432e82810a19032631a86490c96165424f847e818b031400480c899a300dc1764ccf87aa0e5c1fd4ccd88b61954665c45d0da519ee383867a9993126c1754cc78912042a662c3ed060d330e0f4828a998313141834cbf83c208f265ec70b0dcd32ee3c380810e6932e605980e08e0312841c082f28cc319843804cb7871e0fd421d4cb58cfe1ba2659c4a900720bba658c6d10d6919fe386867e995f16542fc4cad87de0ce41834cab816a0a2a342c0b3006a082c06346658cca1a12654c0810e65329e222836307820e22652c397072a070232fc637026a1334268865e994705bc0e381c0994302740e04c9f88fa16e264ec09d02de070264dcc8908b5326631b85650cb9325e2698134992b11141e583888ddf1c0c3774c938b2a16da648c447191f0a8c646c6350c95322e38686b08d231c443484c8988be1b52367c6dd0d9d321e0e682dc990b1ad4368868298df0a746374c838d621c343744c818b4a0a5c31f4c7f8a06150a37bc6f70ae531f626184fe98f705bc29e8113033d31e623985f48e3713242fa46f78e361c7437b46fb8ae619ae33586fa98df05bc0d14675855231ba336c66d0ce931de0f08c7298eb0a4c3c04c7382de0a841454c7188be1a8a637c1df04491c9625282f08e4319f4355c70b0d0d1a5e39282cd0cdf19bc35541ad835a1c8437e86968d2b06b437b871d0d2931b608a81648df315cc32086f908bf1c44387445d8e3a1c6a16ac71b0e3a1a82169c2d504d60b4a213c45f084e1172635c24d05520b4a634c3690745) (ReplayFast.packedGroup 6 0x49c00780b9017613240d446af966a2d9469686af168e2d1468184871b8a1aec385821919161b9c0708dd3001e02cc2b88a99169a008c0ca8a008d5f011c35780e104321bc2357c047001e02e405986af0252341410c89ff1166340c38586e709be121c5ae48b391662d5c54d84870046137c37480fd19160644500c2e306da022a4ffcb631a061c2c37389ff1ba62d724ffc5ff16ca15c44ff85f70c6e0b1c6d049ff96e6065404346ad8c16154c0ab846d00d601b4184834b0d5a22d45b08b3316962d9c0248d711a061c746968dc516e21b045b7821909921a3c0708127001e02e405d81a9835233742dd843b011614240ea8191058e159a356c15700d601b41848b650d5a2d1c59784b31a06371438582190dce03840078d4d13a62d32356cb35069601ac036830916ca34b43568b5f1a06371438582190dce03840078d4d16d2274e241857109b91ab6035830913a6086435680e093a7011c378c1290d5f1a3435f8d0316c51ab6308806d0612003c05c8d4d0d5a340c38586e71a962dd2356c8b30de1182e2a9815708da01ac0368309067e0cdc4e98b2f169622c45a28b49008e121c35680b301c2086415f8dab0c16183411b8b511b7e35bc14546ad969612d45a48b45153237c43568daf099e1abc2ff860d0d562d440948595043217e24e9c9d316ce03cc6ad8a9c93a7274c59880f31ab62a524e9cb6d008e03cc5ae89d309c527f6222838693a70864070800f017202cc43f86f181fa36822a9cb650142282a271c4870c2236aa236c46d1bbe11b40a48b6513a6138c2368553008a0154685814502822cec59b80ed167e2cdc59e84b31afe0be44fe86bb0e16322c373801f167234e45a086ed890a183c26f401f803e36b22a9c14115c911b623684e313a6154c0ae86ed15ca2cd46f98b368ddb37a459d455382b611b6236855314c11a2e06782fa8aa711b453589d309c62d9452d8a5f0aa6299c0ab8df314c5154e02580571a6237445388a6d0ade1be40ab8a6288db2d0c23689d315e2055c2718b650aa6009c037800b0b7602222a9c0a11bc2280c6f989fe88db138c4e98b650aa6015c6e88307095a11b40228d311afe01bc01680a11bc228145008a0916b227fa2a9c15700ae01bc0138a0688db2bb45718aef008e06ac2b781270d161aac37886e708da154a271cb6515d2138c52f80551a1605246e644e393a62ba452d8b6509c61bb46f48ddb1ac6295c0ae80e514c51bb66e68a6b1b8e015c6988dd1096a34e45388a6d14de0884300856f090a1bb43794dc9805a343e24d82ee95d32ba40ad8b4295d3343c5b28ae902ae3722696c4b5097e2d82574cb651a1e364c01689d300de2ba46a98dcf01ca34b26ecc1e1041d343e5b28057198235fc037802d1bb1138e5b284e31a1e056c6f744e389c637de016805700dd37d60118d3e9be7086c6e24df1968a2a645a58b490c1636ba6f7cb3d06262cea6f6c4c30c2a360a6f5c1e7017d34be6aa82fa96b70d8c1c446cb8d961aca5acc48718f5138e697805719822d6c5ac832116cd1386271846b09c12d4e2508db48c17182c5a9860716951be630486f89bd3015c6604de783d602fa6f2c2bf0201378e1b3807a95d32bb418a8ae893a7274c0a4815b19d6014c00480e10432378c660802716ca2cec6e28de114bd378e02989d3198233ac0168b6516c60c2c5ae4ddb94ce0c2c5324a07814227f24e9cceb004e00b4009800900a62d940708219140e376c5358a6713a629946d686af0d56359452f8ddf828229826edca0716ca014c675802d004e002407082191bb6377c6e28de1814227f40a089fa9bbf02845014a0796ca014c675802d004e00240708ddb00260c1c6858dd1095a281c53589d314da29942b78dad1bbb320c6e94a078432376c0508a0513f6281c5008047025215bc67c8dd29bb7371c6ecc0a11bb1364e6c98b6106422d5a6ecca05064228025adc32b063e2d6a6ebcdd3090e008c6eac6e919160b926e9c48709b9374626583069b9f2d2c18a8b469b9b29ac18a8a669b97180426d4dc996760c5459f4dc794d60c845324dc59a060e0e1c18d649b5b0dc46744da38c5e16543164d93862a0c2c5ad460b8c1618445b84a9781e62a5a6c0c4f30c3618842d0847e9abf10d41d24d3389360bc2687cd0f16be0c545b34d2f9a5e2d7c1858b589a5f0c7c1898b569a5b2a7418a8a9a9a1f0cac1898b609a17134c1834cdd88620e92321c49f0c85336e2688d0a9903016469746f9896a34b2318c6310df1030601780c098f712d46d6471d896e357a349c2990d251c4e01c8d0e8e230c646c94703809e34ca37ec04f1b011b963188cda8dc7114466e46dd89361c4a33ac2490ce9194631986508caf18cc32b46538c66194a327c6330c9d1b6e0e38c7a8da318c4640463f8c6218fa320c6310c81195631986548d5b0c946d146778d5a19da34fc6dd0db5000e34f80028d7f1b4435f46c58dfa1b12339c6fd0ce51b0e38886c28d331c7434c46cb8e061b2a238c6e508e1198e37184708007198c0014d75809235d2695c0611a5535960278d649a2b123c68a4d03809e340a677c02119dd192e31a864a995b018465645a18c72168232cc6370cb1196e31b865a8cbb18dc32e450d8c761432324c6350c91191e31a86468c8b18d4322464d8c6a19326c5c4cf1b1517be16085ee811f)) (q (ReplayFast.packedGroup 6 0x93416546f785661bda5b8c3b916e1397e1858d8c999b18cc6664229861e08a226cc33109b1395618a8e549c8b12d472246ad862a1ab2577c49515dd29ce1908a7289c70c942714a09861e28226f4c2b31bd10e261b183889cb3121472c4e578926395a17cc04305f137361508dcc94b700bc52d4a9b804a2a6a115c0b9045536661588d989c130a8c7324d69888a397a59fc025167d351e0278d4696c70c9c6b44a6787e2299a100c03716c502d610080b49b930a7c7044d0b869a3722031c0631a15349601c8d249a3704ac68d4d9988a23662706c451055a17247068e729cef0d8c1e083a6879b11141e684689ceb0a441654b5385860274080438996a60e22739c25505a539c606e8de49cdf11141e084689cdb1164735cccb0ca525fe15e897e9cd30ab437b4e67858e196a732c5b10c8d398e2ac808e9cc30a1413c810f033d17662b085d90cb1397e1b183c1071539761e484689bab016c689453f8a7e192a697c55d08fd339e2ec8ce687030b1c080427186f20e0421d42298966006424382291a4e102c69782e4845300646ea4227845209c411340b5816a166226cc4871ad2183426c46b98cfe1ae272dc49b19e13966258860109bd395e0fb810c9cab013c3564d8599163612729c3bf0b75394610d8daa9c9f0df42a04c85892a3212576c495004a2bb2726c23f192d32160128c848e3b013c38e4aed9a7e07dc5764e4b804a12540854c8585c632140854e3b8a8202142a14a61894200cc5304d85890e0b8a199c3331c75326e64d86408cc319846c24e498052030a723c60909bd390e2528e429c8b120c26e4347897e0bf2177c4a1005a0d1c1774e4386860baa64fcc9f0a853906062803a9c4700d47114e3f88fa152271ec04305f538ee25082ee9c7312c430384de9c6f12841a182ef86fa0bba71ac34d05e138ce23c85489c631a3435f82fc9c5f0dd419482e28deb1bd40934e2d8a4614bc23f4e2b8bc603741fe42238552088c714c2cf0d361a92284c63b0a1210ea713c0d501b60042712c42507fd388e10585da9c4314b4290847e9c3f16b42da847e9c3b113c3918ccb08b1386e23d84730b791c8e15887229c33109c05486778cee1b7a708c1cf1c21385e04883aa9c2b0f0c6bb4e13980226d41888c209c2304ac0df4dbf88fa16fa2edc4a70241070e2ed865a837f070c14081be8dcb10fc6df86e49c1f04ac12042cd859a383616a86529c17070409f81c49c13111c6464e0788821b420b6c16d0d2502fe1ea80be9c0b0a7c6464e039b16342c11e4e0186d601ea5b9c649191a127c5b985449a9f11ec6a74dff888619026fec0b7035137ee1bb842d08a937e62a786508e47113c3914df188861b926e7c5b10c911496298852508fd1b3e2288dce87cb1b3c1f24dc3854a370a6f7c10f041937a62a7865482bf043c0af4de189420bc26efcc710c81377615284470c91370e2238dc29bb7117432a47098cde1c226e7c5c90ca53736087820e8e9f1b443a746f78a9e1bda6e3c3b50c61370e29a8c8c9b7f1c5c34f84549b77081c2a546f78dee19526d6c4c90be536a610a8285033d368628d879c9b3317443294d8f819e08926bec2b10e47172c32946cf8d9e1c8a6b7c7150d8a0dda6adc1730a8125fe09581ba92db356c4bf804f009a25b24bfcd5b12fe012c4b84d5b807e01040218af29a9b0d046f44d47897e049a0dcc05b03712dc61da8b709a5b07bc0864caf896a18446704b7388fa16f25b8c6b105c51ae624a86b896df0a2c2ccc59903d92da601982ec96c70cd41784b61866a0bb25afc4a505e52d662548b5896af12a45ab4b5986862d5e01c82f096a30f9c21d46ad895e1ab220ec46708390d1624d834516991c9601b8724969b00cc6e14b47873a10ea5a0c62508ce109259dc1f316752cfe24a82e29677124c08642f986220be259cc3650a192cde0f0823e966b00cc699442387b6119c2114b3385c6320c26e4b2d809635f2577c025061e043465a8d2695332a643744aed8d6e19940864ae980a235fa572c02b00dd2b8e01581a0953712540858c8505c92a6633f810c8d73009435c810c952f08c404e8c96837306e454ac4cd026929ce6ee801e94e30f5c2ce80be94df07bc0624a6d809a363a533c4d114cd29ae2d4847e94cf08e465740738312141c0394a65856a0b72530c38505e501160228b4294bf10d41d34a5b86c60dac0444a5799061382022c1410089282625984871a8d281e23c854080e701cc0bb44d999061362502c36f19d1280e1b1838694030b0414549ff8d4a0b4a45ac4470c8922ce25085408de3337423446af85aa1952115c22b01c111b60258d988177121c6dd404588da0c24035804506aa0d040ad815d165a2cec59e8b371be63714572821901c202cc54b4045968611b41848157017601145998b4b1be62d840ab8b4b067e03b45b340458176055c2368309008a297c531804b096a366410d868d0d7e1abc6e28dab14ce184419f8a688d5f0c24242848714de299469c833714d2363c5334045817611b40228b348d5b0be42b78da8808b055c5aa80450612366434686bf1a0603b45b6833f16c502ee05d8a728c171b9c2a9c70b1a0502ee05d8af08353166c1ec40bb82ae11b4035806d0612154c30586ad0d5e22d45b08b3316960124681871d1a5a37143608b6f0432087434780e116e2) (q (ReplayFast.packedGroup 6 0x260c0788aa48cdb19b416946979e2a3aaa2ecc00b1d1514e615686970d9d149e2ec85390a4e334a29cc64b0a7209de13b865a9f533ea40804dbf893e36fc2a04c7f892e31fa7d9c2bb0cb516e625385b89f632f9451580a513313ebe1b183bf070d2a1e5428a870c2229ea7d6c261025637044bf4121894604827d5c4e90c593ea611b828a9f4f027c5204ea584ca3a927d2c57117613e8e16385dd038603827ccc23504d108de11b8f989d7f3afc53d4675855219d27d0c0271a113e7e1d0839906ad3e761ca8cd49f3714ec2d786469f3302e47cbc59d03d93e5624f85be9f2703945924f919c3619227c7c29f1eab0ad47aa4f8d83562de27bdc1e71ef53e2e06e8b529b8f0a4c6e34f89851e0b427c3c3d308753e162ea83d307f126364c5898d0632261a045c08b1afd3e0e26787ee9f030ebc0564f7f88e6128c02a4f7d9b7e15227bdc2611a353cde79b83a69ef317245e04f7780520d6a29fc2a50a7d3dae0888f6a9eeb0a942d486489ee70a941454675849219d27b8c4a50b793be677c8c8c9edf092c1124f6d87e23d5a77cc5291df13dae042819c9ed30aec5354f678b3e0f540f641e983d208f2796c2ad1e593d9619d806e8e0f0f5c2d046578562195c2e880cf0e0d088e0ef82229ec7263c50f80a51761088e12482229ec316fc3144f5f8c7207ac1454f5d801e0024044464f8a9a193a7adc1c702de02744bf465788a2195a2c5c5910732162a7acc2971bfd3d5e1cc81009eab097c16e4f49878e3d227a9c111010a06827a8c29d03a63d0a7a7c02701113d3623985669c53033c7144f4b83ce08fa673c5330c8914e667384490a713d2627d85908bb705842ed81669e8f073450f4f45856e0734535c26705b914e629c85af0c89192e224864b0c92149c29c8a6a9e870ad412e82dc9e83131423f4f0b889214cc1b18f0a8df714641da86fa9e7f165470d85f48a1725fc1428d1a836b06d40ed41b7836e142a2edc02b0bb538a615885d10e0e366264fc49f193d328613d8ca0835f06bc6e04e03893a068206cc0d91c0519d671486749e7b12642dc4f3b806200bc1064f398912043279bc3ab05fe0f4279ac50507553cce1088035041d022e005800501152cfe1848b3e9e630efc17f809d0b7504ce17f81329e5f11f423c85f89e5b1a5c32a4f2b82ea3802794c4a311b53c9e25185428caf174432b4f258abe158c23f4f2381b2034c0084f21806a337a749c6391d253c7e01780310425256e1518dce929f253c4ad809f0146285a78ec4fb1ce53c6e2ca8c790b6d363e2e68d8e9e330f5421d4f1785220b42763c2bf1d8d3c5610684a704213bee25385b68aab0d8c1e183a70aaa3bea789c1e11cfd01560b0816900aa04d21b2c3650515030e05b80c29e23003c0614f0f86020e8a786c2ad05a13c2e6da83871a4700cc6914f0989ee18ba0d6c54f056606b46f44f0786de2cfa782c4cf0be93bc67788cd49e0713442fa4f0185760b7277fc4f90b21156615d85589d7b0f1c75e4efd893e12642c44efb87860e9c2ab847f1c5a12941c34e178d8619cc1bb80a906c2385a778c55d1de13be6733808f0992032277bc2a11deb074c1318ece9bf30abc6fc4ef3856e072416e4ed18542046c76845e78cba196c2ae85e69de3158470f4eef854216d429d86469ddb13dc7394eeb8a6e0f0c2c64ee987a617542d581e49dcf0c3c4d54ee583c208ea771c0e311293b864c78ab101c62bfa76fc0e715fd3b06073896894eb3b044c749d59d4e04024adc95b13aa029453a4ea388620eaa02dc05b1d45253e4ad894f0142262276ec36307553b6e17f83a29d7f3afc5154ed9898617d276bc5d91a5e197276ac2b30d9d3b4e5f48b1f01d226fa34dc05301c1089e34d82269da3009c0ce4ec580a63b12767c2b905b93b3618484de9d9705a40b080551a252a5602a8a949d9300a41094e818b86153432847199d021c620e5c1cb02de32861618ca09d8f178c06e823e9d8b01440804c7785821562099cd5f07f504760f0811d18ee18e40994e658552399232fc2c70cbd3b0e149863e9943156c6504ec1943e027c53b4df98b9637e2099c1e118ee0af431d81329d7f027c4cc4ebd89ee0d72752c5b3022e084a1b3c36707f5142e28580748cbf197c75286588ab3156432e4ebb8a66192a75cc4fd0c5d3ade17f83a89d6b2d5c217843507193ace27c858a8acb0dd45e242c58aca0b12758c63b02e60a2a08ec2a1023a16cc107466d8cda02aa757c11d0b66084a753c09b1d4d364604c8d909d5b2e3c58e821b17c93aae2db82109d53140c0cf4ea7812a004232fcd970cbe016c1c04ea58372197c751c05f02013a86142827b041d07960f285a08cc319846fa42c5858a3a7e04e8ca29d3b0da42864c7383c600422f6cc7303ca11fa2f3c5ed0bcd19b633686a886cf10d41d1436586ca0d9c0bb4e9b80660d7a74cc0311a453a5e08781629d2b13dc2c74e9383ca0a2a748c47708e617e273dce7b04293a3e37786809d0f0a847434e8d80be197a745c00f01c13a260508a1e9d0f067c742c1f90515179e2f3847e8bbb17747334e83810202a2349c2931be21a4c38c82731d0319bc1684e7f857e0a2a6d4c2a1021e07546d44dff8a2a37fa73ec11702d104ce23f85e1026608f273dc285034917862eb85e108fd39e62aa855708fd39ce1e3858e9ccb) (ReplayFast.packedGroup 6 0x2294456889f113a406c2fe85f507b617fc17d8d432031135609d84d510aa1f0e074889689ab04ec26a84c910d61a3607488ac89ab04ec4b682e1029e0a1c141823b09aa1a3410d88ae8d1b12b40a7813b02521a3435f87c307b6202444f80e910b9202609d82fb06121fe418e8b57121d1fe6184813b10c60c3c3e5cb5710b51f0e25681290d561b9c239814f027618ec31a86370bee17fc48c88af0f86071c0e7854301d2218c43388650f8b120c2b584da8f8718dc2fb85ff095a04a435586e7029e04ec45787c30ad21f14074886320320c6418a84db10b61f2c42f8483007238dc43247c58276138407488628f871f0c1848df28f871f0c3e280e910cd1f1631b87f90f8a1ffa3fcc54f0f8a1fe23e1c7c50f851f2e492831d10c11f16499831d10d90b8609d843702ce12741708c81095a13a427384c1098a10044a2896d05060a1c11d88cf11a60a2414181bd0c6e1f2c44b88c9043e0f8c3e288090a9e201a3e5cd050d1a1afc80788988f8b1f1c3e285c90f9533c6484831110d9320609d816711af127445dc63b0c7211fa43ac8bd1136239c38188f485c318ec31c84c308fd04ee0a6813b10ea0b8445d8c81099e122c46b832511a1320645d88d30632235a45dc3091ad62d5c469830f11a10b8645d887502760c2421b82e1080232045ab8cf106121072640c30916ae320280fc4a90401407647b90118c1225126b8c39511f522ee45d813a99e333c418a832111f133c6485830f11f532be1848b5699033204187831911f93206486832511f122ee184802b19d521d60aa814d11b10b8602b813b06122b9209dc14d02aa236480e8151029a04ec3558283050e22ec46784b508da226465786e919160b8411e88e1043a34146b2804711a621d4678833f07de3202678c8cf11c2182446b8d7111a212a46784d71800200ac6d78d3f1106237c10585fa85c31aac4678caf0dd2322c23688990e1618ec21c84331a06234c2678d8b1f06122c19d84a3094e234446a88db05c2237a657c46d113212d431b8d710dda238446f8caf11ae35ac30b83f111a640442fb501d82a2053409d81550c6a1b9c46c88bb119e12d437688df094e35c44708caf11ae185c6494caf896a1bb446f863b195e184446884e11a9634f446d84c905de23742b788d49ae312d437688df0c12138426f8d4b090e236c468848b1a720bbc46b88d51ae215bc46984cb11b9122e31d8639095211fa170c48b06de0b8280dc4b3096a2302487c90f11fe0c444314c9b853e1922230c46116a10ec61d8851519354066243830f1a4d405e26084cd02c5405625a84dea01f01341f182fc8cc307d43304e358ada14040bd851e9b9f153c6664bf38532145c64d49878546111c6e746b78d6e2fcc4d846658c36199480789871c6a0c2480a86b713522ff46c580e9161d405607680f3161e36dc5604e358c361994807898706120c9c18690151b1626c40ad8e34a02b186c332900f130e0c9c07689772027056c57f49878612303c4c3815b176d403e807815b005a0c24332861b176e03b46758afea01f186c27986650612403a808c2191ac9403e6c48ebf9d7e26fc07989689d7f03d40778ad29c6b2edc5d6830d174d2fce5fe8327185529ee07689768d6f1adc4df8311181d1ade186831b13511996332861d09e61adc4cc802d1c691ade30d861d17d21adc332861d01f629ec5f980a317c92fce1a2809f1455199630e866517412a6e0788ab88d6f03ac58446658c3a2f3c30d8be90c2a2fcc807899916c61adc3328019202212440a78b5515361c1c0868179157207bc0758b09018203ec75f500f8c3a403a680c4bf1a01404630e8bcf0c362fa41938999201f056c5d0500d804a2cea805c70b05f940265b28be1200f07dc55a4987a00e26fa4c2c985061a261a412c3b707662092735c44f1cd5401e18880e91856362c58f5005853e191a801c411084d40062b9866b0db13ffe14f8eba9f37113420284589e570acc7364e9f85863a7a114c0430451395e1528f9a8e0f008472b4097812e3caa0f5c1eb0e0d1a1e02786869b0313a46c04c9b8882326a6edc44f1bb611627fec3ef1fe53fee15682ab05521f2a7fcc99f064226f27fbc4cf0bf93fd621c83a69fe701841834ff1801600140434fef89a611fa3dbc40f0f6d3fb6208840f106d39ee73d82ec9fbf3f744cf8fdf13793fae23983069cd739ac22d4ddb9bb61b4a7f4cd7b07553f9e21c83a29fcb01a407c4fe386522ffa7f0c03305e13f767ee8c0b0622309a7efc30f13593f7618e832917f13f6e1498f0c9fb30ecc1db8411104d350624f8d410a913f5e08a803704251c6615687189fab10fc3c14e7b807239ea7e9c5cb0ec939b62278e6c9c7f11dc71f4fd18a5a14cc1794fcf9b2e0fe27e6c115007538ce2398e329e773cec0444fcb88821e4a2b2c56517bd3f2608785489f8f307c61a831d13653f1625082ea9f8700a410a47b386ea1eca742c2031d09280631b81e114013f0625285b69cf70a8401980371cf53efe25a8a729f7b0c1c23d83d8905f1044207882e9f77114c0824fb998e60a2a7dbcc7105a53b0e23d84730b6d2ed621883a28e330a4c38c8ec2967b2ed450c817b16793ed6220843f10793aae1b78c849d1710d41d546979306262c0778aac842308442ca869699a71a7c2134845880e10444224983973e)))) (q (q (ReplayFast.packedGroup 6 0x133c1f685f289d718346704015802a052c471418f8c7218dc2f985f507b608640c64015802a24cc47b813b04fa0a0c143814f11ae13a426184eb047a063c16e85538e1e0e0e3fd824d102d063e24e803916ae33c448c418d8706340201cc63b0c723d0200ac2e1007204ec26b81670b7200540218a09063a12cc020855309c1010618e80431b1900562dc80390276135c0b388f7002a063445f88f9008212d40c78d6d0d561b9c2bf832f11f60e5448187c5120216143fc457f896a1be42a9cd4b0ad21fe4480418f91f218e431b8907031e0fdc2678d8b090217f418482191b5506362dc813b09ae059c2438329031a322c37484e109be40542b484af20361fe446488c7072a15c4461418d802a23dc2dc818d0aa60ca42e7857f0c16232c6fa88808c170ca424386390c6e01046d5821901de154444483f11fed173e79080148aa70ca42438283050e170c258823d09be1ba43738c8b0d5635b446088cb00c22d8c6fa88c511020fbc65c418d8652121c31c8635094e154c25884df0dce1aac6b685bf041606322a9c4a70c7610e431c84330c6a154c7c1857f041616fa2a9c6390c6a245c07a8553121916e647b86390c6a17fc3078efb128515fe0778892831f18ec21c8433120e3e0c47c418d81de220201cc8f705c200e42dc818d0c22183c495418d91ee063c17080390b7200542a880b30afe06342e7848501ea24aa2e7c31d01ea1a1c04f805910f1063609d84d702ce173c2458635090612144388937031a0e1471945cf91ee063c17080390afe0c7430590148b7312a431c86350b7e082c2a8c0f501de222a01cc8cd05c2063c24584a911ee005431c86350aa2132401c85538c2e16da01cc48b095a00e418e85b901de224201cc31d091612b4254803901660bcc5ab83430aa6247c490871d090a183c43b80590d0d154e18e85530dce1bb449d856f014a39144388385126d15460c782e111ee15444a245b98c161bb22a8c31d1ab90b8609d886c831f122c25684a90276135c0b388f70c7610e414184330c6e0a1c170885510ba3e0c265823d10d6219c304821d1132063c43085510b721fe44068865090614043e286e90d6a173c18288068b7304ec0ea8e2301e621422a8c86b09ae18dc434862b090a164c405880f09b6073c37487c70aa21ad2170c91911ee04ec26b816705c212a431d843908663e0c4668945008201a437c457f81ea231226ac0f512190b8624585690ff20b8446089110082120c2b589130992245c6578c7a85c3122c254863b087210cc7c184cb05c224f42b58c6285c3122c26582df05c224d44648483008231ec1988703203e03bc44742e18ad603d4493901f01de22320c7c33516ad005609d8639050618dc143823b05c2053c26a8859117a23b444d84b5002a23d4346818f11ca15fc2dc88e7099e03ac2fe83ed11d515fe24386390c6e374c26f85690bfe1fe438d857f11dd16e625a80410dce0846355870b0d1635920c7c13b10b2053c476868d008218ec21c843309523e0c4738d8d0916132447884330c7610e42548f8311ce00e409d8859029e23b434684b50c7218d43e188f30422043c0c785b911de17fc6a547c3896a12143888e5509ba23ac474856b1c6e23ba108cd2504fa18d41438e2301d623ac30b82108d1b0ca418e88e511ce133c24540158276135442c88bd11360b840a788ed1a6a1aac37380150d1a0c241948b5711c91a3672c88f31c46038c442401585c2053c26a88ed117a226c69a86ab0dce12d409d8859031e0054477832f13a50056170814f09aa23b445e889b1a6a1a24645813b10b2063c0c688ef10de00544728caf090622f444d8d350d561b9c2e184b510ea13743e5857f8ad623c200ac015090638ba26ac2e1029e135434688a505c21354346857f0f86214c3fc860909621a346b686ab0dce1f1445148538c121a342b4885309c20c241948b571211214e37386ab1ada1f0a2bfc4d505c21a34466889710a6010437c832f01d222a42bf88a0912f214c3fc88970906228e07488a6912f182425884db0dce1aac451832f1ada225c46448a38f86010463d485390a61f0a44bc329063a1f2c46048538ad21fe430484b10082341435586e701d222a44538d4b0ae20ca418e87cb113d1fe631d8635112d1f2e265848b1ae11c0e48688fd1252132c245468d829e04ec431885510a6182434687cb1132219c265885d0ff21c0a3e5cd350d561b9c0258609096a04ec37c84db0612121c3e548998c7618d42b4856b10ca225e0c78f268d1b34d435586e7096a04ec31d86390916216c24380bb2032136c190885d10be11fc25188650ad60e5443344d585c2053c1438283047604ec31c863709aa1a34431885510a621ac25a846d099e1aac24585fd0bea1b9c42d83ed0bfe3384430468d8f86225c267868c912f010431d86390c6e122c23f8481094e225c45288a30bfa0fb444c48a3915a25043078e50913312d402086390c6e10dc1fe85f50bfe394426f889d1156228c44c86e8914b03a4452489999162d8a44bc6390c6e225c49888ff0bfa0c9c1f68924912f18e431b83310652241c47e880987da17f226ac2e1029e0a1c141823b027613542458809121e225c18e832911f1225e09d87f910b920264b686390c6e202444b886310aa21ac42d821b0bea121c2ff8daa912f03a4404c6390c6e) (q (ReplayFast.packedGroup 6 0x18408c85b91f0622bc49684f30c5e129410d893309c62422465c8cd097e231c4a288f7002a22e437e886d002e18e431b80f5125a232c4a18b3b0cfa1aac6a38b2d115e01641f8887b0bfa06ac264893e919718d431b86171e35231e466803d11ee005445c86fd10da005c10e8d050d1219fc59d89431196018448c88c71b89232e47b86fd10da232607488ae918f355c67846fd8dfa238a461c6390c6a230a462c015117218e431a81ef03e6250c3108f3c918712642db48c18c7218dc76c48bd802a22e431a81ef03e6250c30b854a901f134c7fe47b39af22252332c4c90c7218dc38d85fd07b60bec18c866512651bf63d9815b12661bf4407892d064a1a74484480f8dfa056c4998141119a1ecc47b801511720a0c1438d79112a338c33e86ab08da22bc6758009005a242418789191ad60fbc11e80e08dfb056c4998141119a1ecc47b8015117209f4143800d000a015c0298919115e0c3c37e89090d12355c33f820f19c6203a3d9c7b3117a056c49948bd91ee005445c8489096a22f4496861109be1ba4373867f0d56338c23688951b6e22ba45ec4b5002a22e424488f70c7209f431a8637050e22f444a820d19c619f433f86ab0dd211b43769015115e250c2ff901d07e2348445fc4730be522f647b80291af233ac02b88af1be624623d9c14111990e364848939002a22e4144843904fa10cc43981a5071a05ec3d948ad9b262d92455c8ab115a28f41b78a30915b0dcc1ba8bfe915730dc5228371181922a61568f16913b0ad444e48a784ae32fa452c44f1bd1228e1dd88a18566373a406ca771f1a2ef2405c44f10191c8e4058722913f07647a1489d84ae2cda44dc1cd1e85226627b862c912f0a7c535489381223862448c17b175d223e15b8c86911b199c320419f8512067a445c315065e266a444c27d051200540ce488786e2292a441c1d904ce3b3a359cc090d66309242ac29b10a922061588ccc90fb26a44d8830f138d21e6730887784c6373243ad001084d067e00a819e90e33024612830f188121be28a8572900f0724403486b852637fa412c3bb104921a618e899c90cf186c733486599b20b3a430c2c91f75217616381c290b30b5c1454857854a14d4323485584ae2992429c2931cc9214627b8590902f023c1638f6c901f031c44a480d8766116a405cccb08a920260e48c6e900f0adc67b47f9888e11a23f4c3e313e91f2e1878ba48f8f334c38b47c3974a0c445d447219fba0c6c198832717f51c3e186831913411c0e19289ae8df31c8459d46b3862226ea358c3291dcd1a3618589b08d170c8c18b8bfc8d0b07841508dee8cc30a740e98f688c571b54213460b83be3dba2e7c42d08b516fe15682ce8aa3009c74d451f88e611e42a2451d9e2235ca275c48909b9136614c85170882190226ac30b0d623c1a254c5031e9a1502253c4471935122e2ef83f888df0f7c457446b872a24fa20ecd3f190613aa1c3c0491b290b8625982f8845318e431b84d1046617d209ec9330c02250a09dc5010ad6147a09bc3ef0839046631c8637099e202200ac28905060a1c09d8015027a04dc09c81190612173c269806309160b841c3886306460c9c48d822912490e1e184806309a60a24141828706520c9419088610452217a170c30900c6134c1448283050e216c47f832f066223ec47e8229994a3ff41f68e4c823308a428e801507ee045c08c84a70946134c235838705c204e409b813d11b2233c46f88db11aa13542548cad08dd13562b5839511b912a630784e10dd2322c6fa80e9018a21f2237c01908de23cc475860d14ae34fa237c5fb0aa111ae235838705c208a400a813911f223ec47284d301d203d444e8cad11f911ae1c382e10452005409c84a907ee239c4858b5909a90e1e170801504520e1c25383f70272239c074889f01de1a14444438785c2005409c8137027a0e1c23585cf09a60fdc24584810232045c26c88d90ae213743748c8b08de2394074889c89b317ec26c85bf0c1623b447288850ae2375a305c8d911a2238446f88830c12164c33044d98bf6154447688e511e623ac2b884d88b9f08a428ec015026e234a237c019140911ae00a81371e5208a400a813711a60fde31d86391fdd0e1e00a813d026e04e411482e1095a122c09d83870452005409b863b087210cc1fb84b111a6238446d84a31f050fde00a8137027a23621c3c3870ae223621c3c4ad0c7618e41fb83871cfa11fa1fbc8e511fe23e4258890701d222741fb862a870f10e41d684330a1e0e1c235846f00320dbc17186b319161bbc374851d11b212c427085ff0c16245447989410b9e18441f6892a8c1716943f44229802a04dc09d822910ad16fe1f8862a8453005409b813d11b2005409b863b0c7212cc18e82290952122c67d84d10b7e01048088d4b09c215a4305863b0c6a236c72788d48c1715bc46e45bf802a04e409b88ce8453005409c8137119e182c02180150d1608a42df892b01d222ac50485ff0c1225041f885ce8b7f00542df820b0452010c07780e9111621f453388930c1228222dfc4a70c7218d42df468b8c16241407780e9110e1a1444e462b8c7218dc26882390bf9182e00a8139063a12cc0218d450c15173e31c86370b9d182e25986ed11ed173e26885f28aff18e431b861f0afd16e631c86371e0916161878df48aff) (ReplayFast.packedGroup 6 0x12cc00a88b90912005c18e818f08e6132449f8e551246016c2118e3c80b7005445c863b0c6a1aec35f867f0dd6331c27581790ad215ac2a189388083008448c81b310da0c7400a88b9002e2514259848909ae18d431b805b119a010469385ff027a02ec10c809f1aca063449c86890d1e17242e2867f08e220e42898cc68177008448c831d002a22e400b84b3091218dc05d81270b9a037c71e8ced0215049e0c685c90ffd037e0bc84d7027a17fc18e80151172005c25984890c6a17342e38e3d0d761afc33f86b50dd6043428984eb03de24e42b48c9e817718d431b88390b961ff204fc6390c6a127c2db405b841e00f2010c03d024e24b405d8021126634a46b188af112a0574071886c804300f404f802112460cbc1034021807a049c49680bb002a22e424480df112a008433f86e90d021bbc02d8945072a24fc09d837f026e21ca09dc4b1002a22e424484d70c7618d4721813d09b61f142b488b3127104de00a88b909120db41be893902f604ea06fc0151172122405d8127125a10e421982010942334449c836d01be21cc1c5817b1a2a1a04377813b08d5037e05d8cd1013e0dfc491832f10da030602b8d7e813f005445c84890176049c496805b128a00f421c8433013e030445780df0042225410084a119a20e2c6a98d7f10da031400b8d2c81bf19f433f86ab0dd234d472c88cd128612941fb4021802a22e401086390c6a043438381ef1286188c68f40c1824e24b405d805b128a00f400a88b91ffa0fbc2398d9b0402250c44a8e59196a1c1a04fc1b310da03044578ee3017633441cb837f013d030605d8127125a3ff42398397169a027e43d809f10e502ee093892d00b6251401e890902d206cc43680bb01be24cc0608137115d0306258801511721254012846701c6225421285ff09be1ba4645867f05c6392c086808102f207bc06088728177238c49181b310da087c43981b310da05a400a88b912121254012805b128a00f409f8159119a24cc25e80bb06da028c599887b0ade0e8449f40bb80b6251401e813f119a12f40ac893302d22424093892d0c7618d411c836f1272065471985491ffa127c457813d017508e600a88b9092a009431a8c8510522ccc0bc85690a2e151c49c421f814a248a0d9c1b3007905a6484803d02d224cc194820790da06ce0ab88e282d32424093892d007a05a443683231682248a0b4c15d0079049e02d894505060a1c21b8403024e24240b488af07fa0f8403188cd048a08843fb8325064e24cc6a6886c82d3016c4a2812702d2046608c893282d3005445c8909004a00f431c86350962181c192841d1b5e33844a188950dd2081c05986b9005e3e541c641278806016c4a28015117210dc08c89330912049c71c86e70d5605a445783fd1a6a018c466416980b604640938169036621b2107c13f11c506ce00a88b9128a24cc2448e390dd219fc00b810d03de03c444a80370bf505a6030869c824f016c4a281191266181c258803d06620cac4368923072a0bbc1cb893f127221ec3e281450dce233435581ab008e049a08cc03d01bf0564471405b807a15fc6c588af00b624cc496803d02ba03ac436405b9b1622bc01e857f125a016c4368145119a12d402580df06560c944918909072a0bbc1cb893f127221ec280856b03561bd206fcd8b115e00f402d886d028a233402580151172015c24480df202a36ac37482190cfe16e430c89430e0e1eca06fc03d1b1622bc2bf892d0c6a17fc306894301ce36ec44a405b9b1622bc01e857f01d624b201ec8f70dfa21b402d80df047224cc01e81191232362c4644119802a22e42448017063a349c07a86e9125a19fc08c403d802a22e411c89330912016c06f803d11ee1bf44368945096206cc0b48919063a349c07480ef0dce22bc44a870b016636e471e41b38472005437e816482d308e44a281690c5a016c2698c971ffa2d4a0b4c2391266016c06f86fd10da23dc00a88b9041e138c48c8605043e0fdc64b892d093e05a40d981cf066224e449f856b1069181600a816489c7122400b831d1a4e1fec1258a98843f083c11c893300b6037c37e886d11ee134c1fb8ffd094a22bc484821f06521fea107c2391266016c06f88f7002a22e437e886d04fa0a1c4a1820f03e61f9c3f0831d0662087c0b28919125a203c457423991ee1bf4436823901ea24b211cc05b0472251430d88c0847318ec14384371b0223dc462805b01be1bf400a863b0c7209f414388c3041e1f9c3f0821d043e233445784c71ffa11fc48c849b19e1037e47b85ff01be23044a286051186250a06fc5ff11ee18d431b89330c1e407478d894280b7016c06f891909a61bf443688f701d203d44578ffd1259037e02d80df1266050c47140df91ee1bf443680df1191046645e810c81bf005445c84890dfa21b418e805b11ee005c11c901d1a4e03bc37488950cfe29bc086405b843223dc00a88b90dfa21b400b82830c6e0a1c466823d0476362c48c8d650d1219fc59d80f5128624b445e83f1021a37b42448932807b23dc00a88b90dfa21b400b82830c6e0a1c01e82190232016c466823b01be018448c8d650d1219fc59d80f5128624b46f688bd1e7224ca02dc28300b504661418287047a017c11f403d91ee1bf4436803d00be232201ec03d11ee18ec21c8433119a231c4a288cb1232))) (q (ReplayFast.packedGroup 6 0x2f92434ce130d6221a45fb4927905e2eda03dc0db1c4e341c03d49259d4e0f545a383fa90570edc1d9882a92470c142ef83fe9243103c419488597d22c24075899890fb221443e491f93763e9c540491b9a0e378a48cca35149a282451d49179d160fea2dec53b0b792456208884c9227015c7b2491188322252487cd07051524360ce81a1092e356a44ac3c71129242e45283bb1996400a484c2d704c62dba483c00d000a031a482c0e31571240e0728b1e91fb348c5014495804a125409348dd87721dea38fc8dd0b1115561b18ce50aa905f6040851902f9081e29d8206844f089c38f48fb8876167c1ec47998aa234223cbc44108b632246f847858f2e3f4c3cc418b82fe062c14547318f0a020439846ff8ab60f240c7466389f218a22d3c5a70dfe198a47cc6391985238647082f091ef35a46f08ca691eb106c78448f383ae3c0234ac021168d18c62a78515076a18c42b9826f04d61a52478c3cf10a123be0348f808e2f119c4df471588ce303a362c41b06fd173e28d80810e2a1c5c362869f0b9e0dda305c2af0c1523b6644900291d7104412985a482d33a4c0b448e9852e0ec241ac6d30daa117422f86550c82153441a48e785720a6c35a46678822110433348e59cae174a470c00907b1174e32d85d31dad237e1618c9c8ccf199c368422b8e0e201c02f822a91bb13dc66048db860e00341ec48d9854a14fc1758fc5094a191a46bc4a505d523562ae846a8bab177c2ea847e82eb05d479148d39e663c8a468c5051919233e17f8363077e0e8a466c0fb0751232e2288f2c9193389c080489585fe1954329854d0b862252463c2c713a923167c2835705ce39e2461cb4708011976220865d0da123060b282db02c50fd61b1844516a6027473b887b0ac63fcc1fa88bd804210ea45cc2ed05d600147f548b782b2055c1af48b384da1b1a458c41b1cdd229e1b5835706ba00b471348959af63b6a1e5c4450795224614d8cfe835f04ac13082bd1f5a06bc0e2488d81223792442c885182a0c44616488586520c745fe47e3853a1ad213bc4470c46187c13b86488497092c12687e290ff0174660434d805a0d34699451d805e1472327c1c712fd16062c08c7c837b0ad40e68d1b1c1e04ac14285c30c9e06f2405c43f1015080615d829f0892080243dc3c10b7521ce079895e88471454211486d87823692432c5031e69214e24f850508fd012e0258d668dc31b84324444381ce03cc57c44238886108a41ac50f0b1120a61dd8bf2901f19ec4ff47ff8a2a110c15684228c970a7c325411b8b1e140c2c84099823631ca049c099012600447918f7a8ffb13e40e787fb82ce00ac0b046ed8dda32d459d47f783ce02fa020c31d00811c1607d83fa8b4b11042d287050da11f9e24c84970c891f16004800501c11ece1b9848f1a2a3a3c71a47119122285a0cbc015032d1c3e18d870e8d630c8435847098aea31fa383c29d1de51bf615a88a6870f0c541c3419f84fa067a37bc01511711bd67e28e7a8ceb0a3c33a4223851e088a377c4971efd1b1e1278d8e823b096c08e46b9802a3a1235ac1d914d5179e1528ef885830b042f3446b88d6196a34ec29f057608061008cd483870aec0e1468790ca1162340c6351ee519de22786f684530bfc11446658b92295230bc61f0c2e084a32ecc891f35184e20585cd0c2518ee4df8b1f01c62b4a302c44919cd17ae22786548b8f184c38482d28b8b0d640ae83568b73153440645b788363ae22bfccb71fd1092612482d28ac30f3c74a45438a86158456183231575158618883171579150e4b18961061625921e5c3cb08d1144e25f8a728a03020439c44eb88821e72271c4e312e62c140778a8e89c7138c4b280e91569138e07280e31329137e387899a8113002c0028088897b0bfc72944718932324a055c677015511be20384588403080432d446b8bd6179423f44338d36002467544238526377c16843f785fe0fea1c6c2ad1f110dfe1e2846886fb0a8c32442ef85fe0e92141c4470cb6080432e42398ac234ba0cbc187032e0a2a119c4c30b3a11fa114cd5f1931087e18a83bd0d8e3652107c2a51eea395c64682078a5211fa100c4c9191a140c06441f58a06132c23f41b3883613dc313418f89f2163a0c6cc7110a505a62fc8a010be504f62588e468277096c65f4137896212146e54127897e013c5b88e5f09d50466220844f1119037e07d8400817700b4176409f806e34ca02dc01500b622c445b81f510fd016e67a81f303ee221202cc0531afd010625984ea807b402c33e40218232008448c80151172122404f892d063200f44a283dd0c0e352201ec041127e008448c809f125a0c6401e863700b208a4466818f08e6016c2fb8219046a11bc0c6405b80422464020893f013e24b418c80151172238c259803d07b634040ab805b002e21b202cc3190966005445c84890bfe186426f89430dd21b9c33f870b0e0e29b46ba8895115e21ec059823500b21a1c07088cd07b6051471e886c8083008448c809f125a0c64259803d0c7218dc21b80bb119a13340208cdb0466051430c85fd10da250c1ed8e3d1a861c4205dc319002a22e4244804f0176251471c8d431ab102ee027801511720c6425984890992063c2ff90151b561b9c10c870b0cc9027e04f81b310d9027e01e80410c3e08a446680211232) (q (ReplayFast.packedGroup 6 0xf544ff8ea7098201b4174835a82270b9c29e811309ea12aa044c07b1f76074c0188a6b08a6062477581d301f60e840448e250992299a0c4ca6b08a600c47dd81d3084a0a747a1807b01f6024404d8a57032e06241cb8943199e389429e8ea70b0204444608065105e02aa0cbc3bb076e20b20c4c453084a20bc61d4089884a0a740e98f4301f60e840c483fb104e10bc29e873a80f700c425e84531f76074c53581968063022407d80311f760a744c182b905ba091c03d8cd514d63d0c77a81b905ae057428785350b1e0f1c1d68fb508a60e5c71285c3106e1b5422f82ef1cd609ac15882b30c821f22177cfed0f461e942d2875a8373260c018807b1e3a3eec229829d1dea260c7a1808901f600c403d8cd514d62a6c5d883971c4a170c0dc8fb505de39ac15882b30e790bbe2298fed084a20cc03489be83733cfc42b40898062260c04483c714d6114c0cbc425124d03de54783fe8063114c01880fb032e03dc1e8835107ee10bc21b806d124903de4c180f6832f3eec01880fb053a260c77a80c51dc103de3ee8bb080633eec15c898300f6114c79b836b119202241e8806d00f6114c79b89831f7602241c782b906d6232408080db1ce20a7416e8a75006200cc4c1845307a20c241d680cb048e3eec03d8cd514d60a7477a8197150204d42018e1b084e1b5c33d80f7174e2d0c5768bbe832f3f541d68163069e2edc48a85b90e810226044893c81bf140c26085750acd01ee4c1807b073e29ac7dd8453032e06e417780df0aae13ec2c585350a4a18e41e9844b0875037e14e8ecf053a3d0c6a7871b0742098c16b84a91282037a177c29d073e0e841cc82bb0cb6209c16e82d7094217141f48b330a76112a16bc29d105506e603d8fbb053a260c7a18a6b08a606e42ac81888373114c535807b0742260c7dd829d032e0ae407d8e2509920b740ae805100de04440cc8027034200b40148013073205e4412856716ca209c240849f02161a0c65881a3959e30246208c470b0a30920cbcfbb053a260c0cb8ece831303ec1d08189084a0f4c1fd419780f63eec14e89831e8606e41d08399032e068c260815309ea209c0cc84fb0acd068e1ad871302c5065e03d8fbb053a260c7a1839f073229ac0cb8153034615642ba84ef1cf2067c0d083d31a6e10ec07d843d0fe606720d1c197098201ec4c1839914d6209427f8af91a6e03ec0cecacf163a038c4dd419780f63eec14e89831e8606e41d0839914d6114c0b18113104e06742c88e7905ae03ec0cb859d1c4906762298d4f03130e8438d818581f63892044c1a3126101ee4c18fbb053a3b3c0c4807b0af6057449e407b9f760a744c18f4300f602240c48f5d1dea3b3c535819d075a0f1c1ca83910aee35fc0cf8963022606146598e7907a610ec21e819f053a3d0c15c87f71212100c42b887d0c550676044859103460bba0c4c45313063eec14e8ecf08d60f440c484c102a613d44138567033305cc754418980f611ac1ca845307a202247dd829d1dea260c7a18a6b033a06640c4896306a223546a784a90e3625041fc48d5853a18dc15d87f6833b01ec0448fbb053a3bd44c18f431d9e067c0ce89630062044c4138d4f121d209e15d88d488d701ec4c181a312790bbe0cc8962834702247a7802706d60bbc037419d804e209a03dc9831f76067403d8577168101ee14e81a303420a04088807a833b260c7dd829d1d9e2d34260815315f20674140817308d6159a5a6cfbb053a260c7a184531d9e2d041e88b4d05ae040403d80db0222258a5a6c29d02a201b40ce828100f52d064c18931926229da3a7c1f3200d18ae3a7862a825b201c09687f0826304c44034b379faa1e5470e8762910321344408804966718dc21d407b82020354464836b00f52be624b8e0292870e5c07d8425199e0fec753808512852a6e1db83b30ef12a6623b8c78906f109c22d8411081e113c41b4a8f87a617d239dcf5312491b463a287470da21cea540c3ab1d1635ec6cb83fa8e9f1e0422f874e94db0bfc66e47f79f5228041fc40d781ae1fda3a7c74f0efd258e0b19017026920ae0a889630341209e0a88d0c8fe70ecc1db8fd910561fcc70e882694d73eec14e898314d63b3a532ca650c5d29ae1338fba94cf18e4295819e94cb0d5c1ae802d16bd260e0e98fba920b3afc4cc8a9b17d121ce4828b088d2f1a5c4c180f510e5281e2398a06921f0a7415c810101aa07b44874171850a05c479d4a57992e344c1ff4a4b811235fa522c2671f5516e615985b91999285e2848566941303a458e4a0587a224f2500c4371ece0a2a4ffc3d31ece3ac423f45e586620c944ce4239811e399c2f2823893a70d5c016835c92c7009c68646f585d6129437a40bf9c4e02fa33bc3bb0ced257e3c78de90e8110363d0840d0f01234646880c892873ad40d04941854a10bc1e986490b7a323249fc36307860e8a49ecbb114ee028c4c748c588320f0c17f84f7118a233a49dcc410ad6310a49cc39b16a1246e04782c71ead0e261b183a3071208e23f8c91b010600423f0c0e517d11f761dd83b31075092e3f0824b0fba1fc23f0c24b04aa09443f047dd84a61f72125c24f049514ae29e852b08fd246e48d8010926f05bc0e3819c926b122472a49319d122ec2495cbb71dbe2ac210ac2150c320832055c0ab084d24a65678b1d01ca) (ReplayFast.packedGroup 6 0x1cdc04082db078e29020e4c43f08b21b5422f82970c7e168c33140b58766072415c8003016a05bc340809d04562d4a0e4c3b308b6113c203843f08aa1b4c22e8d990396146c2bd87690392113c21f84550da611746cc86d51006145429e457b887e159e40188a10e79146e28d80b48a7b117c227843f0c8209ac32a854d11bd146e0e4829d1e8502d622d81cb087e113c20380b508a9072e1d981ca8733172440241cb88b60ae400184d90396113c203843f08aa1f8c369845d1b3210fc1cc876689b30a7444f445b80061e2a216c29f113d106613586ce88231ea46f887d4881b1da43cb872a87ef13e431643999c3a1cf476a876487230ab41548800832f0a7c7a240038f06114c0cb810500060204018808d1e8d0dde04081ab149d097628a8732837b09740de436184f23b1a1a8c4a1094a4012170c263111d0aee040872a835714646d041a38a36213a0c2c1b718d201d209ec3bb0f8e1362001c0030f05035e06e889c80070ecc001843f1f76035c09e8185010206ac3ea851905760bbc3eb87d103861f6c40586d90cd60bfc0d1857285771f5421f84530822400c70c86d510ea0244361854d06ee0d8479b41ab887e10b20c2c13d00621c9a09ec0d700063eec09e81ab038606140e180310e7106ae7dd800301ae065c0b6813d0062151c04681ab08221e820d5c08102da109c70c86d9012219ac3d2879d05760e0473883990a323a340d58a0e827b00c421f88a102731ccc0b6879c81af00c4001843f1f7604f406b81c305c21f6c09c85cf0f590b860018031027a202c36a845f0e4e37c43a340d7827a00c40018fbb05c2156406b87c702710b8609e8031000610fc227845b0daa117c1708411000600c409e82e9889e1c9c372874685c31f5c6f887aa827b00c40018fbb027a070c17082e902661edc0b6840f10710ba6001813d05c200c422782b310161b4c36c845d0ce6244416d840f0e590b867dd813d038600c400184270db219cc170808d0a021ce4524841905b50b8621386d90ce61b4c22e844f056624440cb82db82da02044778780832f00c4397413d8062000c7dd8559032e04f448a844f0566202c369845d112a0b6c0b6840c85b7103c20887b4827b3eec2ac80030279065e7dd85590006100c09ec031027a1ce40c2c16d0f4904f621386d90ce61b5421f8f2b0b86061409e816d0ed238743d0418581ba39c444e80911d061cdc22f87351c0e1ca209ec43f0e6a0e4439541398fb637c43d640d788221f62057c43f0da102a606e80d713a9000e7dd813900060a7c4414003815220bc1d980a908a610947dd8003015202bc018808d0c6a10fc2298c3b1492140415c8f2b0566376c2e1854d027a39c40808a850afe06ac217812d172504f61cb8184815f02a42298031015e02342128a48815302a409c8133878e04ca09cc0030f2a0ecc227843f08b602d6369845d12bd02a61d980a9078e0bfc001843f006202345208501015e0acc7358ccd0b8615340cb40a98766100421f80a9089e116c01882ff016a1d0c05787a70a320ba205ac0311f76023415c843f0152113c22d86d50d860bfc14f863508a60acc4508f2b199a170c2a68139195204f41a88343112618d473881011e6e3a8c06a80db06c20da41b5801106ee05dc287828b0c9a02d42cc81ff007504f617f8c9907fe03ec745413985fe04e2054c003122a000c1d984270db219cc01882ff06123eec280808d14762904524835106860d3c4ac8a35149a0b8424386bf0dd60ae450f82db015228ac048813d02020fc452a42e990ea068e2a682e8815f020439340039f76070c0018559105e044a001cfbb0bde070c32f8031011a10041d980310576196c66a80031eae0fc403fca4900370204397400385fe14f4184869d0576196c2f78cd5053e18d41ed8b8f14da2904612804f1a02026c04a81b70d761b041458c8b034603147cb8acf015e006c03f800283470aec14f86351de20fdc7dc849709423ddc0d14211809a08420dccd4f037114f64138cd48a77073c37f42b5856a224229bc4970b011356018878a897b0cdc6fb44a982de193a238c61508e1049e0128126842312fc108419f833e3a1a235c24f0c251076192841c81133adc04484c9045104ce20c82ff09ee3af40998a6506ae055c0c484a10b1504ce17f841909ee0e94453813288970a8c70f8648885b1e5c6f8851b085a35ba055c06901551006208879087ef0a8c2da8646873314642b94391889e1c8a177c40f11de10fc33886730d861b646fd42e98daa385c36c42dd8f7e14543e042d79dd216cc23f41b99a3207d20ccc16115ca059a096cc97025a0fea0cbc1970751044e2298112832f3b6c07d8da6831300b417941399db60ea45da843501f6230a096cc971f9d044e41283d1084a30ea044c2ff1d6e29b46af8a16806300c40e580891f7600c4383809d053a07240b78f6b0db60adc66b8807025a133409c8f5f033211fa044c031013a02247dd829d0062201c383814504c605bc3278cd70b82072415b8a6b05fe28042a6893d11c60eb41c887f70876100c21e8b37110102267dd8031100e1c1c0e4814508a6281203dcbb116f22eb45dd8ba709aa2d0a018c07b1f7600c4535808905fe233c14e81d31e8614fc15c8ef501f603142a58113104e0624200871b1a9e29c429b8f531d4d062617f83bf119e))))) (q (q (q (ReplayFast.packedGroup 6 0x30921d8c317184d0dde62e8c2d07c62c8a170c02b1f85045e0b4811685730a1413d8f32856b0454764429b9f7607bc14d803081ef03dc1fd429b85360b8214cc47708e617f2131c6371b0d08e62978590836f2ce423f41758786280a018c74100621d4a055c3b7015505a643980ef01d22a4a0b0cfff0005049e0b087fb0241045e4bb899901ca25a203ac0750d7100c60188ef71f7500c67dd826300623eec08b808f0aba0a6c31b81e1056a0b0478a81b702ee0e040038cde822f3eec00180310536023c2ae8e6702ea197c0b48239022e100c41782ff077e0b9c27a8356822f000c1008e63022e399c3b4879d0f42093c1dd8be9102e2f9208bc239022e000c73182390902399c22982990572093c5c28be916aa34ec1f8842517b2246c18482e709ea3ab45e7812717d90ae6395813d10050a6639a813d0f3505d614d82c70c6e070c2ee865f011e174c2ae817509e63a9408b88c119561a6c01488c682d31324163816881af10141d9403190c21e5401880d700063ffc224895b0f22242c3c740d781ae1dda0ebc3051db9035e001803106ee0ec43b840319f7600c43ca829b05721ad47e5809791461e3a018c3e50f2a035c01881d70f16215404b85f71ef21d9a06bc00305321e2c20082b300060fcc1d682b3089e0edc1b18fcb1bb61164795854d0da6170c76d845d01ae1d7c6be877e87e7000c22984270da611742f5854d078624fc69d8c3a85330acc04b82991f9601fa14cc44f0da6117436786530e6a1e843b385c30786110414c883510aa050c37e43e58f2a113c1f9840107ca109a1f9c6d308ba22943c743e5877613ac22c436588720d921e8cc5517d2182462643b38b9239b21d8c2a31d750dde4518677087a143c6474351932a265c190899085df0bbc1a7c34f0bca05f21a7c31f06560cb44d04339936a3f1c18c89aa85df3fe44d942e981c62b2a16dc49f1ef90b160598cfc8577132423f42af8f8a17ea0decfc5037908a6740822884e70dac464426b983231441928c5884cf0a8c141425d90fe0e9a12dcdc9094e16a471084e50a4214b44c3826703b2176c67d84d1031e119c5224257857a04ac13085e103d108ae298859083a7106c1e78468839b16b471041cb888e112a0e4c12f1c3d06fe1c783f2837b1c4c0d2417d980230d419389b482e33f7c39084de82db2f3c515837117c904e6150816c812f101c22782b10ba2025c2148e6c812f366406780968007000c3c140af8b62382412d852d0a42178433140818bc218a203fc44d08dd019e12c8ee480073eec03f80af00ce0b1c1d9800308a617747d9808d011e153409c8e630b82174c32f85af06a213cc802850f094605c4203817d010229045088a53146a29345058a4907a212d4012861f06121bb4515417d876621d43de417180ce0b1c03f85d3000602bc09c85af200a143c2798481011e02342ff83b30e62290452682ef072a352451d4139811e153404683b3087e1e2c226840708ae1b5436c845f0cd6398c2e0854702fa04e203fc0af02e2101c0018453011a107c03f417d90de08aa09cc139082105a60b48175836e05dc2ec838082e3000c2298731011a211420f8a48815f02bc7dd415f9006044e067860a815f019c16383b3015e239466a8e670992135420382c70006114c20f8c3b02be044c7ab8f9d061230ac0b882c51b2d05c65c98d030d76322c0b885f91d221f142ca82f319be314c6078df515a505c65c982191b89057e14e88f310ae136433c40af80ce0b14033866100ce156421f84d5080e0ecc22684570daa117c369869902be02bc0ba874502e209ac13686c70e79057e0338559087e135420383b3089a115c36b86690cf61b4c34c800302fa05c432f815f037a1e843b4846b055e1b1c2d181dd10ed06f621f84d5080e0ecc22684570db219ac36a845f0a2a18f42b985a30a9a19647978e910a82074c43c415f8f36200c067824f01f201940e9826302bd05c614e843f09aa101c1d9844d08ae1b5422f8637021e3c4c12b81bd02e2168c3c9863d0a1e074c0d0417d8ab210fc26a84070766113422b86d508be1b4c34c817d1ea206fc3d087590ed2033c2e6860a837f11347ac83b10eae1d2c13588b2837b0a7408782571bb105f622f879d0eaa381c3cd41758e8e0ec43a1416d821e24da05ac261039e04ac3fe809312fe05d428540679f76019c3ca40978ba20f92033c0970766116c21f844f080e1164369845d1b3202d404682b90006019c15d816d0ace073444b85f70ece172450e416d853e1ad42fb86650ecd019e21f844f080e116436c8673011a114c216872f010205b45208a4907a202b41a783390686019c48c416d8daa1a44369845d0dc63b54367854d04e609ac0be8743039a06f409580fb037d025e1d9845b087e113c20384590da611746cc86d508be02d4046840d02da151c0e482e904561e5c0e5873304ba097c6ff88e90c7a0a3439485a316a6025c0f088d284570ddc39b41cb889e1e5c3998735083237fa0e4c43f114604e20b6c45b016a02340b681d1039232847aa41c9889e101c21f84590da611740e487a10dc615340de80fb1c21072622787970e5d05b62278407087e1164369845d1b320ba476a81cb03921da40b6872a83930ba412f81c911ce1ca40b6875883971cd40b687a0839310fc22784590db219cc79585c30392) (q (ReplayFast.packedGroup 6 0x1bd425681bd0aa6081c14a813d03fd081e1d783b9107507fe55e80e5161504f61878321027a039458841bd837a2f640ff8bc5179a2d1449a8b7a83ff0c3c17b86bb0cfe331c5aa41bd97ba2c1c5ea8bc917022d2c18582111c95057e03f809701ee05e47498f13130e07bc0818447051621b41ed8467078a0b746468eef037a069c0fe81ff040e14a4256842507563a2c080836b1af604b471382330026057c1c1844117aa2f245f58b81087e29e2220cbd906320bdc35d867f198e298c597871d169d0e0e5f3844117a5057e1c1815f185611062208a6914fa2a1c577444180920bf435d86c10cfe1a3c6638b311b3a2daa0afca83184e057c024803c870703cc1c18ad714b22afc5508ac5087f0c3438e438381e618441c1842d86320c9455d442581f6106620c842501da03cc549442592062b4a20ccbe9081f2ae4127c0e7161103de789807f130e0a0c223886d049e103c23382dd191a16d428f854501ee03ec432440f80fe111c43683a9074631a407d84351186323454c8544849f01fc436828b1e26261c0818447079211a41d483a305ba3234201841501f610d42d181fd1f8a230c2e1840f049e1dcc1268766849f0954127875c881f02340b6876d0b8e1e1a04bc07f088e0a2c04b840f083210b41e483a30c9232342128852885b01fc223886d16e510ae00d8782883301fc2238649191a10942de440f80fe111c7c8409780fe111c436841707e2192464685af081e025c2ef8923082303ec2bf440f80fe105c72e8f850a3e151442988651e3203ec38681ec881b286c50c83251429101e4f189e9061a0c7c4f2839713cd100612c868487e3105c3fc43e59646271c0718ada87870ef418a89bc877b0ce41d8832b062626ba1d8c32f065a0ec219cc3391f8e0cc418d8c208423084433e437d86fa21a4358888a877725844b2832112cd0e765e58bdf06e228a21c6cb511f790df6434837d06460c2c4d7437d93420c5c5fd436198be31642b88c44869f0dcc1b78a32859b0ab416642ef87aa031a16ec44706f90af67918f4b00210ade5dd8fa517710ace159898513150ace3e1832706362e8a14ec98d053a2ea41988baa853b0c6c18e8bb285370f0422288fd1ad10a5e2228a02852b2c645ee80e515910a3e56d8b2304eb03945f6424995ba3e4c5f7421f95be2c9c0728bf0841f0194233868b0d6508365c68af707c62e5a100c5010f11068e16e81a30a3210620d1c1a31081075e14380150419074624d84a10b2101d674b807502c5000e001821e8387000c1de41978006211a0bec9bb17ca05ae0ab8bb082c30184029835a82bf302c7258b66827b2b241878ac282633134607830f1855046654f8ac1159e3aac56e40d7892e32f2055c4f1058e174a04bc447041d02161ce8b5081070bbc1a7808302fa0c8c6054083865e3f8a03fc0030f19016e0ed8bbe80070a6c00187528063367c3244003800600c42278083010a016c20384d50f1601fc462840f0ef501fe1f8872e8063016c00184070f1600c403f8f31124102167dd8083032e00c2041c40100b7025c7e5815f089e1164369845d00b61d8c1588d991c3a376c26a854d03861e4c3978791052e04641f8850f087d016e0af844f012e3f2c01880d700b613543c5876f0f261cbc33383f10f2207441b0405b812e3f2c0af80d7018a113c22c86d508be000c018876f0f260a5c21681190c7e1e4428785a304be016c041872f016a0fc2041c2bd02de0a74404828b010a020c0f38d910262004204bc00302be113c055816109aa025c14782510b7e3cb4354854d0d3e04f41f2409782be000c055816109aa18cc22486350062025c215876f0f161d8c39782b71ffe0a7c15881df052a0f94369827502d628046c340978006057c055816100623eec3c587631c3a1e44325809d012d05860b082490ec505860b086d308ba36643b141618ede3ffc1f240d7851e1042055cfbb053e226c01840978ac6075a018c741012e00c4203878b081e000c100840080633eec04b816100063f2c1e1815f0566113c01884591bb61b542a6845f1c2a24fc048809b01ae1e2c46780ab0ef5035e0b08fcb07b6035c3c982970c821e44287871e812f3eec0af80970f1e19dc287843d1c0a3f2a100c8c50ef5070e36f866f071a1dba0afc07f0f2904f62068e14822702dc063407f9f76170403f8201000501fe2ac80310f2601fc3c581c30f1e0eec22b879080ff00c43c984410ab2101c32e807f0da61a643c885dd1f66170c0af813d0226198439341138bba3ecc2e181130ec5057e0af874288af23b4703408184c202021b0c25f06c23d5222ac55b1ce5114e2068554889b0e643c2444b9fe235fa21fc1d91d6508e6277823887330e643d185cd0ed510461288410885b1724475442999ca07aa113c5d1044d06f65b481bc82672314099434f88060d3a0c5c0150315095e23b825684b7370c12d40a9857e02a2213c43111a1109631c86e0883f1c445b24411889e104220cc517108510461568686881b0f0c7854405987a30041ba8a3e8373297c0dc8d5e87e71ebc28a87b085570aac15687488493366416a8248844f089c6cc43998ba20e6216ec2dd0f750fc63c788290f250f9621383bb0f1d08266bd84cd0745069e10481a6877f005c08643b793620f8c4e741719fbe05c4390870f0e050ece61d8b1d07be) (ReplayFast.packedGroup 6 0x11941e483c5020603ec1d5857f06d217542d787e70c5e19147e28e0b03b601d43bd40c980fe21b4062808f08ce11941e481030162037407d83ab0afe0da454c8f3f0a8a1912058cb5303b624aa026c07f0206016c43683db0752024407d8367082e03243b78b1d188a309402684b705fa1af410b80b1054202345208cbb04aa2f941028acf01c619b2058cb1d018a2b3c49480b104d2086406841078036207206dc0a513f103261d480fb00fe21b41b3841500f704b43bd405b811e032402d828900fe105c03d81311d46041c2bf8f851d16122c1d5836908fe0dac46484270b86040c1e483c501b60374065828510da05b408f817f8f061e3c0bf876f0cea1d8a0bfc74d0e961d6c3ac82b1084505ce4e4856b139505c63c181ab0e5d047e08f821482db13cc6bc8037027b05c43bd413181f601ea064c07b01f60eac1b588c901ba016c144807f020e119c232857f15320da408183c9078a0a1443682eb027a192464680c90c86151429b84d111be04c453b8b79175a1c745de415f88261e42098c80d0262104c3e9413d81ba2a6417580db1e3615043bd86b71afe0b84134824b14562f3c5f783750f05041e466807a81531e443b185cb0f2901ee02d8289050a01fc436810316a6040404d808f00f62ed41d18367030a10d420b8415118602a466484c3084e041c27f849d153204f44868fa102321dea09ec14302b208ea083c10703aa163208cc20f0d661a344d441078986105420b81b100e614942f48cc9020e154c3bc816d02ba3d8a083cf631af2057409e40a9815216240d8858e815301fc1b3841516a6061443680a905da3f1401681070efa01a410389ba815302a40c181070efa081c438410786c224ec2b6856f18ad02a65d880a7840e1dea03dc07f0202026c04a8b530206016c144828510da0f6c23283c50792119c1ff892500f605e40b980a90c92323406488d90c86061c25685df0986386c0f78013014e2d0c083867d0e160bdc5d640a980b601fc436810316a6040404a809b08ca0f141e484670512249403d817307fe0a140548181030605fc01e8cc908e205640ad8dcd1c8100f60bc801307b604646278b1f18a22db46158c4d095e123c085804d0079046603f808f020202445a9886d02320454209879107fe248c30c8d3d05ae03140cf842d02bd067e079824e82bf2adc0768a9082330ffc03f808f020202445a9886d023200dc016811507ca0cc418c89b0823312ac2ea8115082609ac424884d0a9e1f4a08ac83310621f3c4118631105902a65db8aff125603ac6bc898e814f0a7401480a717661f2c5d440a7814e039c55783191551029e57d831915f9025e6bf8ae280f70ffc0ed817708ea11e428382eb191a025c386807b14ae029c23887fa814f023415c80c50ef610ac4f78a1301ca101a04bc08d192613fc5dc8a1f176e2efc3068cba80f7076c1ff861d0ef6023403ac42b0819016e03f805b086e10e47f383ab08ce1c1202dc0970516077403f886d0206016c20b841508ce118c1d483a318d2023c04a809b013a03ec21a88c30b861674054822d1baa09a42fa8a991e363ee40fc81fb09860bac03a81571da2163c2a3807a80eb091c048837d007601d403e808d032a05e46d48119014e206440a87cd103618c440840a79ff61d7c63a82cf0d421a9c34c8673044a038c05340a9851601fc02d8467075203ec23183a3086a230c2ce809d013602540478415082e040c04b80a91e263ee46ea85f51e36130c0af40a98b3a0ea404d808f00fe21b40548f970bea2a6400484c305d601bc06ac37d0ef502a6062859d0752026c634807f10da02a42f8847f01aa04543f280c5027b04b449441158a96031408a877b00d204b44ca8ab517c200b401581f709de22b2096c3af0f050356062821f022e24a46bf802d01aa1fac41d811502d903562b7856d051e125c124405b8516035407d836707fe333c2ce805b03da031468e8418822b094c128882081ef2c7c3f08ad280b7035407d807f06ce1194492801305160ffc2ce839307920f14047809d0136040c04b886d07b63c4c52b812d01ee0454132859d0bea2a6450384c305d6016a08ac0f702be07bc00983ff07b6130c09e8115056a14344b6854702f2067c17e86bb0cfe041c0d381bd15ce03ac4bc41bd81da03d44b541a795d62d24074897a833f067c5898bd301d226b20cfc19f160603ac4c9419f81da03d44b840f787fe12b42fa80f70c3a067c25b84b915e62e2c0768b7c833f067c25f8af5170603b45c8419f98522c540768bd6825b069c0fe841881ab01fc0818097051621b41ed8e7107560ea4745810106d60da46bd83c50792035406d8011046e16740478013013204b409e84ad08e6281c2ef84c305d6016c761815f856a31b202dc1f903f607f402d815710fa057c38a8ad316da2bb4629415f90fa057c0cf8adb01e2271a0cfc41d0c1a12146a48bfc82bf2b8407889cc80b7067c02d8ba7176e10745dc413d8bea11fc16b84f301ef099431740999ce207140e08e9f1e06134409f8547022a050c2ea82d71fae12aa04bc07f088e025c04e81c507560ea4745836908ce0fe426880c8812f0a2c04b81e31d263c4c03f89870506040c223886d07b603dc0bc8dc302be0ea41d18c69012a026c07d8ea7086a02641b3801311860b7477781cb082a3c0c11981a703fa))) (q (ReplayFast.packedGroup 6 0xaee5d38bad03be263a159c29b056607fc1018c4c857326ec0ef8c24812b16547b840878c6e11141b1843b011e399c1f483a10992166c2fc844507820b0404a838908420b9c0d48faf001214ac04342b393623094616846703a230aa049c1c7012506f620d83cc82571054737409384c212a40de812b01263d4c3fd84e90a550ac657f83df17590a862508188853f07c4566429d938e08644d4429b937e271c0fe89b0839b28bc51f8219147906c60e681b0852b0a6c14a898f044a0e5c5d3834514e90a6e5d681ff131d0a564c7820917610a362b8800282ff12fc0bf42898dce08ea142c0af07f50a0e674827d8d96070a13bcc5d189215bc6324257879e095a139c44505363ebc19a887a84db0f242c1857d053635da135c30701a9099e2b0841b11ea23c428182491131096e12c8ea084af10543fc425389963fca125c5791a2d09262ca82ba84830f844f9423b8612137211bc30905c908ce18482e284630c2417d4227861213820e1c30903850896193877a843f0ca43bd4219864a1dea10bc3af0ef50856209877a84230c8c3bd420f86421dea104c32d0ef5081e204877a84070c743bd41ff86361dea0fec3190ef507e618b877a83db0c543bd41e386261dea0efc3110ef50776187877a83af0c343bd41d386161dea0e8c3310ef5072e197877a838b0cac3bd4001862a00020e0c2bf0579016e18a8494808f011c02d40d78aea035a0dec47d04ad06de13e81d683630b7403f41ab84ce01fa0d3c98700fd067e45d85ec82332b2c08c89e6832703cc455418d863e1dea0c3c3c519ba0dfa0c2c18508360f14162835e830b02cc724406980d21dea042c4630109060e06a83a10b1d0606042830682ff013c718408381060d7c3bd416d86e61592068c77b01a233042a1415f894233ca000c1c300061b240008d84828f0744179413d8816208209ac52f1c5a22ec7c341318bb21f1404340b186ba02c43bd412d873a28841b78a2481ab0d6c06a4127831a21aa090cc8f0189047e6e18605088e114a05ac11f18b602d4633411f823e18043068c54823f31743018c4c816b181c62940af885e11a2040c08100fe111c0e9408180fe02bc22380810c3e3972040c07f016a18143c1877b075e01a46e1801b011a13e4313808108ce255a040c07f015e02040ab8467031d03461dd80d1157a0cbc55f40d186520c8c56440b580fe02bc22386231cb902be08a807f088e11a406880b5015e01fc20d84f907e2096c3c58987023e0444219877b0ec6033c5828b0106422c1a088c77b00d20d42068c0810a6604442c440b580fe106c04082eb1f8a3bf445a40af89f2098403f80d10a6a02bc081852d0a4217842ee862d0c52100c20d85a91c4202d409782410196047c397877b1fca19ec352876f055639d208fc76f04a21d4a068c0d1191a0416223807e81a302040688589053e0f2408240d181a2161c08f8105088e22d43108468823f401412f86210c2a0fda068cf8f01a20412088c4e509da02043028ebb0b5209ec0db40d181020f242c6408180fe111c72e80810aea188445a40818ab6044445a841b0c0a3f142bc898701a20fc46e1808101aa018c6e88163000a0482040c111116a14b429080810af2261c06883f11b86153454a8127048e09dc3b1875303be1e5432b878a82330dd41b98abc822b0f2403f40d181a204462d485af1cf103462bb80c9a00a22d4082405f819204fc118805f026a051404e893c8193032426984d104110326064813f00be051403f82311cde038454b8f5d129d032606482310b82197a064c147028a0d7406482310246091c3c580cb1066089c3fa40c9828e051405840bf8ba238a413682cc81630ce41de83b1078626b204dc477117d02662228d868123024407880e7129502464ee80eb1291016e25c8d9c807b01fc01e805b075203f4233891680b703fc01ec07f10da016c13c803d0132025404d8ea70122389c1ea83fb020635cc20b841508ce3344102806f016204643bf82551f6102c640984670231026601e82730755024604a80bf1d4d00f601e807580fe040c3b7404d88862a340768aa4807b01fc02d80910542031403a827d009a02c42e184670792026401e892a8133023c03f810310da032c06e817e807b024402d827903160a840628099022e056c01e409980fe016c04882a1018a09f402680b108ce040c04c8f99022200f40ac892a813301fc02d8091054201d413e804d01620f2430e8111013200f6048807500fe013423383c9078a016c13d80c91d3a00f2064c2a1018a064c49540998bc601fc2e1808f020621b404c40b180fe119c232841107fd0266065817e812301d403f804d011e119c23283c9078a040c02d827d04f621b404682a70a8e3a7404880cb01ba03ec2bf80b10132076c0688697019200ac78d86151d9503467fd828d048e080c16586a50cf6034401d8cc9053a1dea068c24700ca03e4132815f0ef50326109802b0d2d02660e281c1013204fc0a085951fae3f32058c05b00fe0134233809101f609ec1e48103078a00146bc8037016207140e08143027902c60ed82b30ef5024603f886d009a0f24081808f08ce0f140028b530202076c048892b1af200dc159811480eb01fc02684670792040c02d827b04f20a8c34080c50162016c13e804d054609e413d8681019201fc436808d08ce) (q (ReplayFast.packedGroup 6 0x14141d34119832604621fbcbb5078101fe1fb807e85fb36cc1e142b985fa0ae417e8411133e074c4d6441185fa07e41088bf883fb07f45f381d7179107f617a81dd03f910362068bd4853f1d3c14f440d978608645e941bf86c206fa1fcc0a7187220ea187c1a1061d0fde1fc81c507ed0fe61fc81e3031a2fea1fcc3f91801102610c8c2c83fb2f1c0fe8bc2880f07740eb8c4c87ff07f460a43f983ae30821fbc07f03fa08645fb43f585223c3203fc07f17fe2fe40f68c0a80ff01fc60f81dd186901fe0e9820f184d01c6038807e852f0a5c03f43f1992201fa125c24b00fd0c5618a807e87db16dc03f4285850a01fa12bc25700fd099e133807e84db09b403f42b3856601fa139c27300fd0fa6378807e810f021c03f4085810a01fa0c2c18500fd047e08f807e87c327f403f43cb879601fa0c3c18700fd02be057807e8133026403f43db8a7601fa1eac8f500fd0f3e458807e879b23dc03f43c987ea01fa1e2c86d00fd0f0e43d807e8783397403f41b3836601fa1bfc37f00fd0ef63fc807e8777118403f43b99cee01fa1d8c3cd00fd0ebe737807e875735a403f439d9bba01fa1c9cdc300fd0e26688807e8707105c03f437d882a01fa1bac41b00fd0dce1e0807e86cf11a403f436188ca01fa1afc46300fd0d76222807e85d30ba403f435b8412312a1a8cf251f0610a21a3c07f10da39dc262887f082e0c8a0dec1bd068e26e410789c4868f087c1088c3e837b304c4d381cb180d009e03f8db3004e12f4653417580fe06f4222857502ea2cd46b4412b825601fa089c11308750d1603f841b00410ce61e2807e81eb3b4c44280f514f50cc631d83311d8225da198c0f101d62a4a197c1ed125109ae03f84670c36106c135432d99f23b32195c6c500fd0ca6653807e864f01fc05883ad05650c9658483df17b10c8e02384fe83d3175c0f4422b89de08aa0b1c163192e02c209ac36302690c864e48c4303f230ba18fcf950c4d0c6e1e38850862f01a446e80ac80ef1144734407180ee01c464a430f967a22ac3dc42e9853a0aec38a821f18990aee0e8822518290a7614e89be857308240f1818d133508de17182b88017002c03489b080172f6411b8c2b00162b1c0728b1719d600b45fe807f08ce309410782ba80172f6411b8c2b005235e46d9800b14fe35cc51d80a1184a0b5e233807e857730b40ad8bac846f03cc0768ac71b6e2c5a10ecd531af106ae16381aa842f2fb45e781dd17b1077e1b9883a832f008c0bdc6e9191608da092c4870d0619fc65886e919d20ed411d41039822221c61e4049820601fa023c1df09ea065c24e849b092e12640248c1718c22dd40128b3b0cfa1aac0238a89072e0b5c0ad8bba808f2eec0ad814305ae2e541ca804718bd01260ef8197093a126c24c84f509e611cc10b8125043a05ec1878bad057619f402481490d561c2c5bc8d0505d22f020bdc21d032e077c03f83c108e613d424c849b093a085c092849d09362d0c53b82bb15d22be40bd8a1e843b126c10b8ba6824b0e5c1ca812502922e9c4c78225176e32b40748afe824b20345d38b79062e2ef425c8047063604946c5821d15150c5e344867f061f2d0c8068bbe842f077c0cb8217093a126c24c84f509e6056c0a1830f1352306c5c48b5d002e2cec33e86ab0e1635b460e82e917fa0e5c1ca8d8b06363062174c47308ee35946b082e8861f01fc24d830f00fe126424e849b072e0e541898019044a0c5c2338c50862f0e5c24c807f093a126c190831f062d0c862338a84863f011c18f846716d90c7e344867f1676119c629431392ba0c4c4c0431b8972011c5968a5c83bf13d40cb821709362f3c5d0815b00fe26641128314832f065c24b8c4300fe125c24d8297093a065c5b2821709ea13cc240831f178a077c5ce802502b6050c18d8b7f1a522c14190867d0d56012c5f18cc507da01741c0809a864334540858a2502f2023218fc1971762056c0cb849b09ea26ec16082b91a52282218eccb71fe505ee1ba817b0f710c6e5e28bdb044a26520efcb9d178a2f440ad81de85730ae460441df83be265218ccba7175a075c5db430f86220c3a18bc981171208942338b92861f119c187431588ce2fa2189c999139627344d4897d008e009437c4311862207fc1128bfc862326c40eb89a8861f1c5c38a830d83be30aa185cb991736075c5cf42e9809e0d1a166c2e905990bf617e8bff133a07fc5fb42fd85fa08940ef8c1e85fb26ac0eb89b2842f0bf410b43099272108217ec07f08ce05640ae84f5052b0a545db421789ea065c0ae815900d226220cbc2fd09de13d40cb82171075065e24b849b075a13bc17e8297032d0bf627a88dc85f730244dd821f18810bde4cc8bcf04222f92176cb1904222c32172c255052214e2125cd69049639da171c2e303a607e44d442e3936208445fe42e1841e087c4db42dd80c6059216bc9c9185e077c60b4213842630340e88c108427087c1128c4a82db0964109412d873a05b409642cf84b2152a148c2910e5d05ce0b980bb0f0601a410b89ba859b30dc6118ffd163505ce05d8cc900d2271c03f846700d202ec7e28cc900fe119472e878f02e60e5414d42cb989a072c61d42c5885e38aa160c2c1181e30ec10889be85830b04604820913510b060c68225137503e603480f8857b2f745e281dd17a1) (ReplayFast.packedGroup 6 0xe7416b862506ea0e0c0af806502760354166825306b610520afc01505ae091c0be407780ee057c0cc801505ae0e0c1ba81651bc2059c31282fa83330dd41c1807702be05946f08167002a18940cc8211022106660cc8375070601dc0af8167002a18944e3419986ea0e0c03b815f02ca37840b380150c4a05d6107811082cf090c0138a0682cb0dd41c18009000a3ef41838dd1140e0ee41ae83750d29057e1a3807705ae0054312837502be034209dc0e31592087c55e407785ae0054312837507060084015807702ca31044dd821f027630220b2c02101b2044409dc1f31171036610880d8822326a40e58c1480ef0b5c00a862506ea0e0c0ab8057056e009c6bf815103421ef4053841e805700541ba82d70c4a080c0ab802107060344015808b005a11dc0378db3001a24c41ec837a8057080c67980d0802b0b5c015817306ea0e0c00a80f100ee044429383c901bd044600a802b02e603c424b838306ea01dc26088bb0a0605d4194861b0c421c2471d852b03d602647538867079206e203bc36304ba0f1200ac02b02e60dd41c1813b01aa04440318015059a039403b80e9085202646a980b71f79005669583eb02ca005404c402780ae374401383b8827700ac09d805700a20f0a09dc3751afe05cc015835d16b5034618281dc806b35fc194402b86be0b5c0b380d100560dd401a81730276044407482ec80570dd4015803502ce015c0538d791251059e068834506ea0e0c015808102ce18a40d2824303fe066423984790b1207542a441a5806a04ec0b98375022203a407284291aa6031410582dc82cf00d409d802b02e60dd41c18d31099e09ac0888d5301d2039421440d9841e271a068c03502760dd41c1802b00c605cc310861b1a9a21fc2628cc101a2097452f836901b211fc0f28907022d036624e82f701d20c4a068c02b06ea0e0c660800d006a0d141cd843b07b213e44338b531a9d01de088832101d2217a01ac02b06ea0e0c16b825306be00d407d8ff4806b0dd40158d2b07d63ff423982d71a520e0c1298b4708760dac01a80d100ee020414f818e80ef0dd40158d8b0706094c32c806100c601243c58199086635fc0a68dc1057e06bc11e81db04f20694287878f0ede1e5403b874081a300d401583751ffa11cc6958d8b1a520e0c21980a7057e020406c8f60806b0dd401582d71a523ff4239838304a6018403181730222059c0b2803501a203bc4dd80a701020a7e2c481d5032500d60598035002104ee09d82d706ea0e0c0158d4d053e138c27c80a6853f0e0c09d83750056354c660413b85ae04ec1ba821d963a083c591413b82e62c3a015c37502e60b5c11b813b05ae00ac1ba84f9043a109a09dc2d702e60dd40ee817306ea04ea0f8c1a7018906de3e28cde82770b5c182402b85ae05cc1ba838301f60d1c675821d0056011409d81b70c4213e4053829f0ea506de15e838f03e21d4a09dc37507060d1c2198ceb0056087452580fd06be0b5c15a8617036e04ec2008d9f0b56050409788531dfe029c2158a40868f0b5c206817386ea05cc16b842d06ea0d1c101802d05f90a7e14f9008868f0dd4699803310ce13e41e4834701be0eaa21ac0fb078510b61c18375117210b40028de1085f00840f9442d87060dd445c835d060e374423d84730772238434a442989c6258410789668837106c58b419980ae35340318198884f029c494441391ba1e3a206c375046d0f9e1be836687770de47e24305860a074c1078c2c83bb30240ee8c40871f10b4209435b81f60ee2190c32110c6083c42d43218396084447f42ed814e26ea166c40d05da087c0e58b0a81b3078403180d91dc908d611a85f68407080c21382cd03f2271a101cc41184a080c4dd42cd83da109a15ec2cd05790c166048bfd03da30520eec1dd18490b3616681d3041e2f52166cbc903da2f0a109cdd10b1d07fe02b89391ba100e601c8321021300e44e482d7185e07fc6274039939200e4084822505ae313a084c9c90072084462140f186ba0dcc50140398212084c01c80f106e60eac14b803305d634cc16642eb86e60a5c1b1835d16a207ca078c10901e200e64978901093600e2078c21302120bac60b88b9071e0eec6688cc9189603c456a42eb982e22e41098109060a0bac7fe8cd119922b540718b2085d73324166c35b1879084e08489a31382126c175849b1fc20eaa084c9c90396042421482cd042622e2166c1cb03a20bd41f382cd05ae247404c42cd99a20bac23982d7059910a60e88c4e85e30f9c04c421385ae24740f9c3ab013200cc178847708e6236a084c1cb09ae084c16b8c0281170d2c05d4047805a2d8200ec2f5003a2aac55781e30852011c6798aac803b0bd40ad8141029a055c54e8ac915422adc0f1842d097e2b4469c802d19d62b646d98a91092607cc59686890cfe2cec084801d02f227ac1e1808a885b10b40f6820f157510b656281d3157d10a655381d31551109e61681cb1361109609a829686232eec5dc856b17790aee2608322853b0a7415d8c4d043e303a186c311181e0c344df441b961e074c58e441780ca06740e583e485bb0e0c1ba86230c4235e416e80d4882b147c7fe8fc501a9104e2098ac8881b25cc4b7820f12e90b864e182e11349060602e818083fb07f420644139586077455e44119462083c52141938a92)))) (q (q (ReplayFast.packedGroup 6 0x10c0138001161e22bc2628e5b12ee082458f80150dba01dc2ba82ea80ef010c2628001161e009c4578e5b12ee082458f80150dba0eb4593805b0b06053c01c8b3515e21ecc4fc405b86ba01dc2c64043804e00045878b23039607b44bb8df7162d009e0008b0f00660eba000c05b00860d7400082df075a0634108841b163e25dc2628015004e1094191405b80860d741b6800105be0eb4457805b12ee006406b833d162e050c59384c1052e0d8c04c84971b6211fc3f7859716562ca425d849105f23554119414380860db400084b705f21aec57f8c8b029e2cfc57840d7875e010a02dc04300020d541d7404380020eb4127805b06aa0d040a1804306fe20ec0828bb506de035c5924143800213ec02dc24f031a050c58f40019646065457f805b14ba02844fc80010ae207ec592405b832a093c1d6821d00b60cfc59182df1f3e2c9c2b78fa113f20dc413e801e80b706541d6821d05be016c1ab419585be0ca41d6821d164600042b485710ade2c9457f8b27032a0ebc12985bb009206d2129c3a1067e2974051897680030eb410e8b2304a60db4000897700320a0a000c253075e094c1b68b23075a087419f8001162d094e02d824f163e2bfc0ab8b0901e61474549424f92ee02944fc80a314ba34dc02d8330832f016c1d683671a16126c127838880b7016c0cb897703960844591824999922c3a0cbc05b02870eb40a18047161e404c10e4143875a2c5c20d81ed1a162c8a02dc033161e050c1aa833f16462c5c57f814d02822bc402d8af6828700cc587897702860cf459181970ade092459341fb832a02320cbc977014a27e40d98a93090e028c52e83a1164e12bc0cb823a828725dc01983ad01aa2bfc0a180a314b9050e05289f91a6e05640b440438ad22bfc0538043164a07ec019833d06aa2c3c58b8977091a00645b8814315ed07ee0fd8b0f1a16126c179824f806e0cc20fdc56915fe010c592856d164e0b7c0ad83ad12ee07ec124c0a307422972021c0a7075a010c1b38431020a035c2a383a3032a0d044fc80a512ed010e24b80a7075a0cf41aa8db112ee15140ca80da80670d2c4bb8335162e010c1a18b1d06922c8c019836d014a27e4530828d164900ce1a5897706862c740518a5d12ee02944fc80331a1106ce01788af03661472120c2d7163d08f658f823d122612f40148b0f15260864591815d01e62c2211ecb1f12ee08940e88b0f1646027e04f833083cb131418e41bd85ae05920aac50303c901461cf87ee806b1e2c01a823d05ea04541038241037a108403f815502b60fa40288d7f07822ed42ba830e848300d405d823c806b08f417a81150b7601446d9802d006908f617a8115047a09041ae893f06c615d41c58b35052d090612082f5022a08da120ccc9047b0bd408a8213016105fe0bf8d6484270054210420b85261da20fac4a103e9080616c885881f3085407c41ff802a0ec20fec01506cd07ee1ac82b883e70df414241f189120efa0f2c49f049107761588bb6839b131419141bd8102005408a84f900fd02de05b80c319fa00bc19441b99bfa02620d9c0c30131013607a804d036312f40168db3078602ea026c24f0362075c10c8bd900ae35e455b815b009906c658080e7156635e402b81fd02b60c2a0d2c159034906be4828d890619069600a829481b30364615419985ca08020c3c01507a610820bec35f1271059e7198e3f0be5024648f80a101462562040ce63012202040ec825f06360f5424f826681031dbc048801501020cac21e82c50f161e4c3ca8fdb18e2059a0b9c015075d058e0fd80c4826704cc0b187e9146d058e1ee8240826727dc52383df1471024627b8015078e0cac1d78133012218b46d18a65099e0bfc2fe41338ab602746de4091802a0ebc27b8081078e04cc13280911dda16241fb81d505b60c0471f85fd0365024613283c7026613dc0408015012211dc14c831f03660c6c25288b68123099406283c702661e2c00a83af09ee05cc38982f30312058c2a887c503aa10ac0ba809113e905ce0b983c7002a22dc09981870606099406283af12623d74070892a82eb033c3b14173802a0ebc27b8f9f0742062475e416789ee0a4c1e3863f0c82168c28783d50b12091c2a688ca82cb0364615840917f9036620380d882bf073420881c5031a28ca09dc1d50b1d03661ff8c0e818f043465a823a80cb026c63b8e9080c730cc62481f9139d01860d883f080570ef400ac2d7002a188c30f862506ea0e0c2ff80650ad205cc015806302be06f406c816500c20b3406381cb043e012c5c340c782ea26ea030c2d7002a189403280c70b1e00ac030813a818f0dd400a862505ae05cc1c180650056057c06c817507060dd401582d7002a1894032815f137605cc00a862505ae0e0c1ba80650056057c12982cd01b23744002800d0396031a0b2c487090a0b840e58c04809712c426d8cf9009503660b980150c4a036460a413b87060dd4015830708e6019416b80150c4a37442c4808101f6075470a819281b301941c180150c4a0b5c1ba802b02be036400a862505ae3102063c2d7002a18941ba813b04ca031a0afc15700ae084a03bc2711bc20eec00480050719019616b80150c460dd41c18077019207c40328de1094233cc0af82610f8a06720afc375082501961ba8413002a01dc31181f10192) (q (ReplayFast.packedGroup 6 0x1e4c3ff878e80ef1e2c16b8c4900ee05d40004019939e307400c8159027e052c1348c5d01aa2e5c5bb81ef074212d413b804680ef251407e80fb1516028c0508bc1139e295434d813101720642002c18900ee1c4c002896280ff102c09e884d0e32212a03bc115028d01be0378091123e02944ae406f8122276a032c02d002a332446b862e80af08a475b40539c1a1e5201cc1150b1d00b600a806500ae01dc058807f005a01bc029803880ef0054032805700ee025e0d8816480ef00540328057075a0aca02bc07700ca015c04b8261002a0ba448980090d36007204bc07700ae0dcc45c4057802a025c1ae806500ae020c03b8099070a0de445e83cd001200147de409980ee025c02b8065002a10bc0414097802a019402b808300ee22e202bc07700ca005425e8057048635fc6e881570652063c3c5802b140e081c45583f880ef01dc04b815700ae35fc01c80fb1261025e00a8077005d021604b806e80ef01dc6c5801c80ef01dc03280150c4e0dcc46b8015053901de03280150c4e0dcc1ca8397022a09940ab836100ee36fc31a857f003901de188878e80cb05740d2406380da01ac008405b8c720f5c04c40278e161aac25f8026809b0fbc00e40478912031a021c405069e040a014c71305420682013c129019e08c2012c01f050a009400f81dd0f15009600f800102ae00940768285064a1e2a012c01d003e274c0ab8357189a2fa40128c4f09420e241bf40258ae2120c00f8c2b0966000400e823b0dce0504355846d1725007e00e833b06820cdc0218029004a303c61d8419003e2e4c0a08bb6803f31342438be9125a0074000802708da0f4434481b91916147400f8a48804b00a400080ed1742007419b8029000203b45e7833b17ca0d045f68419029a05045aa8b85096a009424380c503de04940864029803a0d040008029003a0cdc19d88b7174e051400e8337067622dc5bc8151003a0cdc19d88b7008e2d0c25a8025083a24ac6a88bbe808f007419b833b116e2eda021c2ff003900a662680ed008e2fb2013c4b504360cb4379401d808600e400e8027009a055c01482d7125500a60148913037901360218039003a009c000804d0052244c10b80ed05ae0362026c03900020b5c07b80ed081d010e01c82d7004e05740268001008603da026c02702b600a401c89130072007416b8318808703b40264039803a009c01c815b008635e402b8bb1174e074c5d64043804e00e40ae801d0002010c49480f700b6018c0728ac703a62b02031cbd903a62f3a02dc15b0042015c6a68d7f010a24c201cc027003a034402b8d79007205ac4944039803a000401380d100ae35e401c80e500b6083c5e78157174d016e00e802701a2015c6bc828f008f055c5dc403980722b02021c0e7158206345674039841e2b6a00ec039004e12f400e815702ba2eb45dc81ed1761007601384bd00720004021834d008e0cbc13a801c808f2b1c0728bd880873344013802d097a0bf201cc02706e602ea013c02705ae009c010803909ae080c02389bb041e26a4021835f002a10847e289390b12029a021c4d70085011e00a84d70042087c0e58c0900ca0bc42104039800200e44e38047004e084c01c89c7004e0054191805b0b06263a02dc039138e016c4dd802700c626c4010817d004e00e44e3805b00ee26ec00a832300c626c42c6809f074e296c0ac8116813f008404240779376018c4d8802112b20284042895c80c70bd466482e280b700e44e380271376008402d82e3093601da02dc027002a00e44e383230042016c0614047898e131426189811362018c11083e302fd00e601380391882011c6b1819c80b70d74262809f030235da023c00101d20bdc0ac8bb08073009c000804700b608dc00a84c5039a084401080e301d22b0417b815306be2d740c08309074e306406480390f66296c51a40c98b062e9a061c4c506ba0a5c1b18575026a097202dc0270042126c664805b00ef00541e280990576061c73c405b999200540e6835d0042027c02d858300ed027e00a81cd06ba15d403bcb351b69011e1088111008e01966688416808f009c021c0150842080c01082f0804f009c017c2c1005e010c0238c410412271a023c1d1038a26ea021c2c1005e0b2c4df402f86ce0d746644027804e0a7408a802100020cc439280370086081c10a80eb0f16271c14d89cd037e0ccc24289cf0c4e0ff408480c90962164c424884b05de14440f785a6804f009c17a809f0619009e0008043004e03ac4d84027804e0e5c19880f5005e056453a4027804e010e03489be804f0454013830d039a010c19880f50c3a030c1fe4043840e1e2a013c3731a1d00060008b1d06e6000458e833900022c741208027164608640e88b0f017625da013c001163a009c1a98d0b161e010c58f81d7047a2c5a021c00105ae2c72013c001163a0b5c0008b1d067225dc58f8225049100060008b0f004e065c0218077010200045878033075a02bc02383fb01622c5c58f802703121e2c03283dd165501de0008b0f008600cc1d6804713a602c4591802707d20a8468489f9164a15c40ef404780860004587833712ee00cc19881b301b5010e0138001161e010c59181cb03da07144bb8b17008e2c7a021c0270002065c587402780022c3c0138043093601dc58b81e303f22c7c679897680ef) (ReplayFast.packedGroup 6 0x234013806b00da027a013c00100320234009802880330064009800b09f600e4002835f005e379415f839f006a009c444843b035208fc1228145005304547b140278002002c0098f4909f629847d08088803300bc73180650f16005e1cc8e6300ca00bc2fb80770009000e07a800a8003009c00c82f5005e1e2c009810306da002c27d80db007200141af81150ad2394c00b8029069600cc0008377007e0f8c0014029801613ec08a80d500e2018a013c0130206002c27d803900b639e200cc0190026002c27d80390742001419f81151279006600584fb0026040c06d8039000a0d7c00b8c33001613ec6168115184a004c081836d007200141af856906c639e40e18ce50d9a30c43758136802f13241b187ee80270014005801906960cd401784fb1cc601942b4804b0136005c4d889c70966009c38982f312fa004c01b804712d207bc0fb80951399009e0328e630136026200bc065005e002c731804b0136001400c8335002e05a401b809905e5005e014800101c60194017800b1cc6012c04d8017000a00641a581cf03aa0d7c27d813f02960964117822d00b2009c1f28933008101661af8a9f0dee010601b820502260d94179402781c6002c2b480410dce009c0628aa280970004002800b00320d2c19a802f0f1613ec2b48377006603a401483e317ea04fc0a5820d16ee009c37380408053000407480e3002e00140058019066a2b1c5ec82590189005e002800b00320d2c19a802f0f1613ec73180650bee00041bb803301d211340ec800b00ca15a46198bf50966052c1348b7703de005c02340038006312200cc029065200a41b1804b03b200141af86390876167c6728029022a0f84291852f08f61fbc0f58533039e01cc2bc802f03aa002c1d180b7074e3a9c19f80ff1d320a2c1538f1f02da002c73181d90f16019408a83990031012e014811507c215e40058f0f1c5900a60ea808d005100d614388fa8053002c27d81150ad200a40008035048e03a40258117138e25644d489bb01ee29cc2bc84af1395012e002800b09f604542b48141067e012c51d8c25171a30b47df8bfc8097000401a80e5005e1e2c0668029001613ec08a804b146a290452689ed090e1ab407b857914a1012e017878b1cc6017201ac001005200bc3c58005001613ec08a8569009605040ab833f006a2e145f68be5179e144c5ec404b801613ec08a80d5019e398c2b4805d146a293402c84870476073c25684b500c2012c062813f13be038c4a64059839e1ba4373867f0d561bcc025813f029625344fd80e303e229bc4ef404b92a228340718c97025e278403080c4806b002c27d85690282055c19f8a0d144e28844f88a23097e121c0138288805300bc0ea800506be002c27d8e6300ca00a42fb8167013600d406b847b08fa1fbc1cf8de4806b002c27d8e6300ca059c6d680d68053002c731802f0f16017400284fb0ad200a401a800114aa28d452683e3090e012c51d8a11067e04fc4ac80e9145500d6731878b00ba002c27d806514aa2934304860114560b3c52940299cc600bc3c5805d003f398c032839914a90016017800b09f6398c032811507961e2c00280290bee01640ea805d011a04cc00f811500160ef427d80651f8200d202cc00b000a04541b384fb1e9200e402c81f5003f007c0414029822a0d9c00584fb00523d2401c80590742379202cc00b09f604541ab89d30e0100a60028115005e0ef43c5800b079613ec731806503aa017404682bf020200a406b81671a8200d605a879080531e2c73180651b5a0e840994005822a0ef400583cb09f611dc23e8005005207542a480d7057e04047cf83a1031202c2014c005022a0ef400583cb09f63d2401c8e3f1bca3e7c1d08799005202c2002c477022a002c1e584fb006a00e42ad80050106007c1ab40358016398c032802f0bee11f423b811506ce10f41de878b079602bc27d81d503b2017404685490266035c1d0810104fe16842d1807f149100be005811505fe07ca005c00b022a007407d893100b224f2005c035005e002a02ec1d903aa013603280ba806b002c06084bd065200d4121804d00b902ee65d8199020d013601a811504260ef201ac00b018212f40ad8329009a075408a842b02bd002e0ea800b089600d40ad81150176034201ac3c50af20eaa005c11103aa15f40ac826d007a00d4005402f822a00bc00e83ef0425044608a8202810f00540434089822a060a027c3390111009e0278026821b092c1944109822a08aa081c115047103de082812081eb13ec22a40ed80ca1ef2075c35d04c5039e19c8a6c81b7045408d40d9820a179a06bc1150b11032600a862c81030054317406583fe019202ec05d022a11cc27384cb0276064c2c4405d822a017443f83a1060e16242c781d51c65019600a8081005a13e400e80650c5a362c0b240c7823204b2053cacf01e62f92012c0b1004a0eca048cb5301220ce41038069067200b41b08021176e26fc0ad80970c5a133c18e409187b6024405382071875024619c802b07b60b242e0809081870b4c1688f8918d6095414887510ec204743c340578672015a052c2a30c6a096c78940a18672290204fc9d500223a9c1408e0081330f141b1835d0132132428487ee80670edc01940998b360d8c1b983a5078a0ebc00a80871b5902463ca876f0f06))) (q (ReplayFast.packedGroup 6 0x45f2400f800a0954062810501ba00741f3837d075a0c541988157001d0046029800480071dbc00282550a7e001c3ca872f1c1a22a43c586a50cf6000a007cbb705ae2ec2006c10f054a0afc0f080dd00ce029475881c88017002c07c4003800a04ac00180cb01f100262ff8004800f399c1d7808701d60e042cd83ea800b1e4400a80050b82001c006807b00d20024007801101221e2c7c5839101861a9c33980ad002601f4126825102721f7a008c00f00922072007c00d00921dbc01385c1013a0044351845f10d6004c12682510952003a009c02d038e2e82008c2d318d60944254876b1fb6003e3b481a70e9500263c88005000e00343c18b53011a006c50f802502b60022006c5c1013a0054024833900560034008876d01221e2c7c58013001e20f2009c2ad01860b5402b4011867200ac046801b0026005c011802f0022293a00bc3390056005c01f801e802f0ab4349842301d9004e00d802f011a00cc527400f8b82003c009881f006e2002007c7770032049c3b5400d82de0ce41618b53013a005402484fd1eb6071c65181bb0a9a157c2b1812300be0614006800f0ea62d4c06580170eda088c3b0401796a6032c3b782231b8e00a2007c33900562d4c06587ed0eea088c3b4400d9d5e067a003c0050f220f240958007000a01d404e83b90a9a0f24095878b052200ec2e08794800b1e4400683cf0f2200340248005067200ac0178017006a2eea006c049000a005c3c88015005a01a45db8ba101e600744c78db7156100163c88005005a008400a83af003a01ec07d80fd004a36dc762800f001a0d8400484f303ca05240ad84e903d20214432847e804b01a400a83af00f60074016802113760d8400484f303ca06ba006c01d01fa00541d7807b001a00b401089051d8a10cc0078361196e002401e815b01be0212007c0a718750036016885d058e1774006801d055e1f14007400582f21e4400a8339000a217404782c70bba05cc05581fd1cce1e2c2e98481004a0e8418183811f4606dc7ae80b9126201bc0c58157097a01141f68cef0216055433f86e90f06010c11383b5018d009666e80fb0049001619c8791002a001417f803101f60a12002c0490ede1e541558791004e1e2c228803900821a8422e86530b8619542a68339005637a439e8747057e108c39f835d06c60ee407d8261000a08fa020c33900563c347c48fdb04de082c3ac801f0e8e13f40d68401030a223201fc3b5011a006c1fa86a70ce6028418b403b855a3c3422886ae8073093405f40378552108c41f4009805a00540048d8b019100060008412806b00040b840338002068a018c001009d00be000854680530004401402780021e3a011c0010ee1007e000879c803300043cf40178002076a009c0011075004628c83f2801f00540168ceb120900362e984f30b660202005c0cb0039002604b8326800f0f2404e8b5301261f141b98d770ac6157c1b183a506ba0c0c3f8805b06a214ac17380f0800b079c01a400382560072000c001039e000a000c0050012001c03e878b000203ec731811512620754086805c800f001c004800101fa002c27d8115001a0584007808d1eba075408480e11e9200e4039819b11f239e2007c1150002002c003800d01f60ec4007833f01e235dc2bc893c801f10d4000400d801629847a481d5011a09cc1d84007800e0ca4003800b0762000407d83350785001e00080fb001a02cc7248006801b0014004878b000203f407d800b1cc6019408a800d1d86152c6c1800f1a823d240378157028232fc00f400f80ca00140068ec30012398c6c1854b0f16100400f400d8012000400584fb001e28ac0068011149a294c3008a548023398c0328234801f002c27d800d149a183c529400d80ca1e42004c00101f6002c08a80e707cd0016024811f0002002c12b80fb0726023408a83bd0f160014006800919be003c0088a410726023408a83bd001615a400b822700261b9c3858019004e0e1c01183350146254a013c9d701de251a011c95501de288a00cc08b067e27641c38a2c802f002c27d8a4c8027008c0058569044e121c0bd4011801613ec08a856913a227ac4f382270dce1c2c1c389e5067e028c4a4400f80160e4c08f82570f160034002808d145609543b7400d9cc60132004c00b00da047c00080fb07260234003c11500dd0016005811f022a000407d8393011a00147a4815700dd001600080fd0016047c08a83bd01f60e4c04686350a420014003806d02ee058c0048579129d0026005806d09f6045401c814b00760cd41d44005800a0004005825701f6047c1c9808d09f604547e881610022380431a810504f601e40184005800203f41c9863500ca003c004800d01a609a41f882a30a4205dc7dc400180320034004800f0002004c0058f4909f6036c01c800506be00bc07a8557004e00a400b80331cc601940e08de501360142019c00b09f61bbc7e48054802f00a4017878b1cc6019412c80168053002c0098f49003213ec01c8557004e03d40068009001e036c0178e6300ca03142a580291b5a39e429284a302ee00cc21b80bd006e070402a403780ca08041538e7f04d100ce00580131e9213ec01c8019018a01942ab80270a9600a473c80f51bd61bbc0248268805329c40f5402780c2388406283d71bcd006600580010032) (q (ReplayFast.packedGroup 2 0x1dbc00280010356095400187830f2a009c15682d31c1a1a843c5845d007e003400480050f2a009c3b180a91bf219443a0854d1d3d0006001800101b21dbc01380050e5e0954047854d05a61a9c37d878280030014082800108060dfc10a40018ede0004008878a800300140048255001e09a45f4831506fa) (ReplayFast.packedGroup 1 0x124002876f04aa0004407800a800300143b78001000604ac029878a8007001c000c00500021dbc12a87930f06009c7db886a8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22578 : (runProg 6 (evenMask 217) (s22578,get4 s22578 0) p22578).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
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
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h24 h42 h64 h72 h76 h78 h79 h80 h84 h103 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4161 u14 14) u42 42) u78 78) u106 106)
  have u81 := (R (R (R (R Z4162 u14 14) u42 42) u78 78) u106 106)
  have u33 := (R (R (R (R Z4163 u14 14) u42 42) u78 78) u106 106)
  have u97 := (R (R (R (R Z4164 u14 14) u42 42) u78 78) u106 106)
  have u8 := (R (R (R (R (R Z4761 u14 14) u42 42) u72 72) u78 78) u106 106)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s22578 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5679,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1343,Z6949,Z1343,Z1343⟩,⟨(R Z2241 u111 111),Z7742,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3054⟩,⟨⟨(R u8 Z263 8),Z6184,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u93 Z1490 93),(R (R Z7151 u64 64) u128 128),(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2522,Z3491⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),Z6552,(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R u103 Z1797 103),Z7343,(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u49 Z2682 49),Z3848⟩,⟨⟨Z1124,(R (R Z6817 u64 64) u128 128),Z1124,Z1124⟩,⟨Z1967,Z7582,Z1967,Z1967⟩,Z2878,(R (R Z5155 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5735 u42 42) u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1380,Z6982,Z1380,Z1380⟩,⟨(R (R Z2292 u76 76) u106 106),Z7770,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,Z3092⟩,⟨⟨(R u8 Z357 8),Z6264,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u93 Z1531 93),Z7221,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2554 113),Z3614⟩,⟨⟨(R Z934 u81 81),Z6620,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1830,Z7383,Z1830,Z1830⟩,Z2762,Z3884⟩,⟨⟨Z1144,Z6842,Z1144,Z1144⟩,⟨(R u103 Z2022 103),(R (R (R Z7642 u24 24) u64 64) u128 128),(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z2942,(R (R Z5190 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5813,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1410,(R (R Z7015 u64 64) u128 128),Z1410,Z1410⟩,⟨(R u45 Z2332 45),(R (R Z7807 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3182 u64 64)⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z6416,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1592 93),(R (R Z7256 u64 64) u128 128),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u113 Z2602 113),Z3651⟩,⟨⟨(R u84 Z1021 84),Z6704,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1854,(R Z7509 u24 24),Z1854,Z1854⟩,Z2781,(R (R (R (R Z5108 u14 14) u42 42) u78 78) u106 106)⟩,⟨⟨Z1198,Z6869,Z1198,Z1198⟩,⟨(R u103 Z2058 103),(R (R (R Z7687 u24 24) u64 64) u128 128),(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R Z2998 u106 106),Z5508⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6004,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z1448 84),(R Z7083 u24 24),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨Z2472,(R (R Z7847 u64 64) u128 128),Z2472,Z2472⟩,Z3326⟩,⟨⟨(R Z562 u76 76),(R Z6488 u24 24),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1733 u33 33) u42 42),(R (R Z7291 u64 64) u128 128),(R (R Z1733 u33 33) u42 42),(R (R Z1733 u33 33) u42 42)⟩,(R Z2653 u20 20),Z3767⟩,⟨⟨(R u84 Z1037 84),Z6754,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1871,Z7533,Z1871,Z1871⟩,(R u103 Z2830 103),(R (R Z5129 u14 14) u78 78)⟩,⟨⟨(R u93 Z1281 93),Z6906,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2199,Z7709,Z2199,Z2199⟩,Z3034,Z5595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5697,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1352,Z6957,Z1352,Z1352⟩,⟨(R u12 Z2251 12),(R (R Z7747 u64 64) u128 128),(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3061⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z6200,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u93 Z1497 93),(R (R Z7166 u64 64) u128 128),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u49 Z2526 49),Z3500⟩,⟨⟨(R (R Z905 u17 17) u20 20),(R (R Z6568 u64 64) u128 128),(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨Z1818,(R (R Z7352 u64 64) u128 128),Z1818,Z1818⟩,(R u113 Z2719 113),Z3864⟩,⟨⟨Z1131,(R Z6821 u24 24),Z1131,Z1131⟩,⟨Z1972,(R (R Z7596 u64 64) u128 128),Z1972,Z1972⟩,(R Z2887 u128 128),(R (R Z5164 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5759,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1385,Z6987,Z1385,Z1385⟩,⟨(R u45 Z2298 45),Z7778,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R Z3100 u128 128)⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),Z6280,(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨(R u29 Z1554 29),(R Z7229 u24 24),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2558 113),Z3618⟩,⟨⟨(R (R Z960 u17 17) u20 20),Z6640,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨Z1834,(R (R Z7396 u64 64) u128 128),Z1834,Z1834⟩,Z2769,(R (R Z5089 u14 14) u78 78)⟩,⟨⟨Z1148,(R (R Z6847 u64 64) u128 128),Z1148,Z1148⟩,⟨(R (R u103 Z2028 103) u111 111),(R Z7653 u24 24),(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,Z2973,Z5427⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5847 u42 42) u106 106),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1414,(R (R Z7021 u64 64) u128 128),Z1414,Z1414⟩,⟨(R u109 Z2363 109),(R (R Z7817 u64 64) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R Z3207 u128 128)⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z6436,(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨Z1606,Z7266,Z1606,Z1606⟩,(R u113 Z2612 113),Z3690⟩,⟨⟨(R u84 Z1025 84),Z6714,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1858,Z7515,Z1858,Z1858⟩,Z2785,(R (R Z5114 u14 14) u78 78)⟩,⟨⟨Z1229,(R (R Z6877 u64 64) u128 128),Z1229,Z1229⟩,⟨(R u103 Z2064 103),Z7691,(R u103 Z2064 103),(R u103 Z2064 103)⟩,Z3005,Z5530⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z6020,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨(R Z1462 u76 76),Z7088,(R Z1462 u76 76),(R Z1462 u76 76)⟩,(R (R Z2482 u111 111) u128 128),Z3333⟩,⟨⟨(R u12 Z573 12),Z6504,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1751,Z7311,Z1751,Z1751⟩,(R u84 Z2663 84),Z3794⟩,⟨⟨(R u84 Z1041 84),(R (R Z6763 u64 64) u128 128),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z7547,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2840,(R (R Z5136 u14 14) u78 78)⟩,⟨⟨(R u93 Z1293 93),Z6910,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2218,(R (R Z7717 u64 64) u128 128),Z2218,Z2218⟩,Z3041,(R (R Z5618 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z5708,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1356,(R (R Z6970 u64 64) u128 128),Z1356,Z1356⟩,⟨(R u12 Z2261 12),Z7754,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3072⟩,⟨⟨Z300,Z6224,Z300,Z300⟩,⟨(R u29 Z1502 29),Z7182,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2530 49),Z3528⟩,⟨⟨(R u84 Z921 84),Z6584,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1822,Z7362,Z1822,Z1822⟩,Z2736,Z3875⟩,⟨⟨Z1135,Z6829,Z1135,Z1135⟩,⟨(R u103 Z2006 103),Z7614,(R u103 Z2006 103),(R u103 Z2006 103)⟩,(R Z2892 u128 128),(R (R (R (R Z5175 u14 14) u42 42) u78 78) u106 106)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5772 u42 42) u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1394,Z6994,Z1394,Z1394⟩,⟨(R u109 Z2315 109),(R (R Z7795 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u1 Z408 1),Z6360,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1566 29),(R (R (R Z7237 u24 24) u64 64) u128 128),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u49 Z2577 49),Z3633⟩,⟨⟨Z979,Z6668,Z979,Z979⟩,⟨Z1838,Z7494,Z1838,Z1838⟩,Z2773,(R (R Z5096 u14 14) u78 78)⟩,⟨⟨Z1177,(R (R Z6855 u64 64) u128 128),Z1177,Z1177⟩,⟨Z2044,(R (R (R Z7666 u24 24) u64 64) u128 128),Z2044,Z2044⟩,Z2985,Z5462⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5964,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u12 Z1425 12),(R (R Z7033 u64 64) u128 128),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2394 45),(R (R Z7829 u64 64) u128 128),(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R Z3233 u64 64)⟩,⟨⟨(R Z538 u15 15),(R Z6456 u24 24),(R Z538 u15 15),(R Z538 u15 15)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z7272,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R u113 Z2616 113),Z3756⟩,⟨⟨(R u84 Z1029 84),Z6720,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1862,Z7519,Z1862,Z1862⟩,Z2802,(R (R Z5118 u14 14) u78 78)⟩,⟨⟨Z1236,Z6884,Z1236,Z1236⟩,⟨(R Z2082 u72 72),Z7697,(R Z2082 u72 72),(R Z2082 u72 72)⟩,Z3018,Z5549⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6092,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1473 29),Z7093,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3393⟩,⟨⟨(R u12 Z580 12),Z6520,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R (R Z1762 u97 97) u106 106),(R (R Z7319 u64 64) u128 128),(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,Z2668,Z3821⟩,⟨⟨(R u93 Z1076 93),Z6770,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1937,Z7555,Z1937,Z1937⟩,Z2852,(R (R Z5144 u14 14) u78 78)⟩,⟨⟨Z1321,Z6921,Z1321,Z1321⟩,⟨Z2225,(R (R Z7729 u64 64) u128 128),Z2225,Z2225⟩,Z3045,Z5660⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5715,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1360,(R Z6975 u24 24),Z1360,Z1360⟩,⟨Z2276,(R (R Z7765 u64 64) u128 128),Z2276,Z2276⟩,Z3082⟩,⟨⟨(R u79 Z343 79),(R Z6248 u24 24),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u29 Z1509 29),Z7204,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2550 113),Z3572⟩,⟨⟨(R u84 Z925 84),(R (R Z6600 u64 64) u128 128),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1826,Z7371,Z1826,Z1826⟩,Z2750,Z3879⟩,⟨⟨Z1140,(R (R Z6838 u64 64) u128 128),Z1140,Z1140⟩,⟨(R u103 Z2013 103),(R Z7633 u24 24),(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R u113 Z2928 113),(R (R Z5182 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5788,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1406,Z7007,Z1406,Z1406⟩,⟨(R u109 Z2325 109),Z7799,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u65 Z446 65),(R (R Z6400 u64 64) u128 128),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 (R u79 Z1582 79) 93),(R (R Z7247 u64 64) u128 128),(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,(R u49 Z2588 49),Z3642⟩,⟨⟨(R u84 Z1017 84),(R (R Z6688 u64 64) u128 128),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1849,(R Z7502 u24 24),Z1849,Z1849⟩,Z2777,(R (R Z5101 u14 14) u78 78)⟩,⟨⟨Z1193,Z6861,Z1193,Z1193⟩,⟨(R u8 Z2049 8),(R (R (R Z7677 u24 24) u64 64) u128 128),(R u8 Z2049 8),(R u8 Z2049 8)⟩,Z2994,(R (R Z5474 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5988,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1441 84),Z7047,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7839 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R (R Z3258 u111 111) u128 128)⟩,⟨⟨(R u79 Z555 79),(R Z6472 u24 24),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u80 Z1644 80),Z7280,(R u80 Z1644 80),(R u80 Z1644 80)⟩,Z2649,Z3761⟩,⟨⟨(R u84 Z1033 84),(R (R Z6730 u64 64) u128 128),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1866,Z7524,Z1866,Z1866⟩,(R u103 Z2821 103),(R (R Z5125 u14 14) u78 78)⟩,⟨⟨(R u84 Z1245 84),Z6891,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R (R Z2133 u97 97) u106 106),(R (R Z7704 u64 64) u128 128),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,Z3030,Z5585⟩⟩,⟨⟨⟨(R u65 Z239 65),Z6144,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u93 Z1485 93),Z7122,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2511 113),Z3427⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z6536,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R (R Z1788 u33 33) u39 39),(R Z7332 u24 24),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,(R u84 Z2672 84),Z3827⟩,⟨⟨Z1095,Z6795,Z1095,Z1095⟩,⟨Z1956,(R (R (R Z7577 u24 24) u64 64) u128 128),Z1956,Z1956⟩,Z2870,(R (R Z5148 u14 14) u78 78)⟩,⟨⟨Z1335,(R (R Z6931 u64 64) u128 128),Z1335,Z1335⟩,⟨(R Z2236 u111 111),Z7734,(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3049,Z5668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5689 u42 42) u106 106),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1344,Z6950,Z1344,Z1344⟩,⟨Z2242,Z7743,Z2242,Z2242⟩,Z3055⟩,⟨⟨Z283,(R Z6188 u24 24),Z283,Z283⟩,⟨(R u93 Z1492 93),Z7152,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u49 Z2523 49),Z3495⟩,⟨⟨(R u80 (R u79 Z813 79) 80),Z6556,(R u80 (R u79 Z813 79) 80),(R u80 (R u79 Z813 79) 80)⟩,⟨(R u103 Z1798 103),Z7344,(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R u113 Z2708 113),Z3854⟩,⟨⟨Z1125,(R Z6818 u24 24),Z1125,Z1125⟩,⟨Z1968,Z7584,Z1968,Z1968⟩,Z2879,(R (R (R (R Z5158 u14 14) u42 42) u78 78) u106 106)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5754 u42 42) u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1381,Z6983,Z1381,Z1381⟩,⟨(R Z2293 u76 76),Z7771,(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3094⟩,⟨⟨(R u8 Z360 8),Z6268,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u93 Z1533 93),(R (R Z7226 u64 64) u128 128),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2555 113),Z3615⟩,⟨⟨Z936,(R (R Z6628 u64 64) u128 128),Z936,Z936⟩,⟨Z1831,(R (R Z7387 u64 64) u128 128),Z1831,Z1831⟩,Z2763,Z3885⟩,⟨⟨Z1145,Z6843,Z1145,Z1145⟩,⟨(R (R u103 Z2024 103) u111 111),(R Z7643 u24 24),(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,Z2946,(R (R Z5191 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5816,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1411,Z7016,Z1411,Z1411⟩,⟨(R u45 Z2337 45),(R (R Z7811 u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3202⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z6420,(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z7257,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,(R u113 Z2603 113),Z3672⟩,⟨⟨(R u84 Z1022 84),(R (R Z6708 u64 64) u128 128),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1855,(R (R (R Z7511 u24 24) u64 64) u128 128),Z1855,Z1855⟩,Z2782,(R (R Z5111 u14 14) u78 78)⟩,⟨⟨Z1199,Z6871,Z1199,Z1199⟩,⟨(R u103 Z2059 103),Z7688,(R u103 Z2059 103),(R u103 Z2059 103)⟩,Z2999,Z5522⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6008,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1450 84),Z7084,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u80 Z2474 80),(R (R Z7848 u64 64) u128 128),(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3327⟩,⟨⟨(R u12 Z567 12),(R (R (R Z6492 u24 24) u64 64) u128 128),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R Z1735 u33 33),Z7307,(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R Z2654 u20 20),Z3771⟩,⟨⟨(R u84 Z1038 84),Z6755,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z7538 u64 64) u128 128),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u103 Z2832 103),(R (R (R (R Z5131 u14 14) u42 42) u78 78) u106 106)⟩,⟨⟨(R u93 Z1286 93),Z6907,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2209,Z7710,Z2209,Z2209⟩,Z3035,Z5605⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5702,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1353,(R (R Z6958 u64 64) u128 128),Z1353,Z1353⟩,⟨(R u12 Z2252 12),Z7748,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3062⟩,⟨⟨(R Z296 u72 72),Z6208,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z7172 u64 64) u128 128),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,(R u49 Z2527 49),Z3501⟩,⟨⟨(R (R Z906 u17 17) u20 20),Z6572,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨Z1819,Z7354,Z1819,Z1819⟩,(R u113 Z2720 113),Z3866⟩,⟨⟨Z1132,(R Z6822 u24 24),Z1132,Z1132⟩,⟨Z1974,Z7598,Z1974,Z1974⟩,(R Z2888 u128 128),(R (R (R (R Z5172 u14 14) u42 42) u78 78) u106 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5760,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1389,(R (R Z6991 u64 64) u128 128),Z1389,Z1389⟩,⟨(R u45 Z2301 45),(R (R Z7781 u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3102⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z6284,(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨(R u29 Z1555 29),(R Z7230 u24 24),(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2574,Z3619⟩,⟨⟨(R u84 Z967 84),Z6644,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1835,(R (R Z7397 u64 64) u128 128),Z1835,Z1835⟩,Z2770,(R (R Z5090 u14 14) u78 78)⟩,⟨⟨Z1167,Z6848,Z1167,Z1167⟩,⟨(R (R u103 Z2029 103) u111 111),(R Z7654 u24 24),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,Z2976,Z5428⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5850 u42 42) u106 106),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u12 Z1416 12),Z7022,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R (R Z2381 u78 78) u106 106),Z7818,(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,(R Z3208 u128 128)⟩,⟨⟨Z512,Z6440,Z512,Z512⟩,⟨(R (R Z1627 u16 16) u24 24),Z7267,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u113 Z2613 113),Z3691⟩,⟨⟨(R u84 Z1026 84),Z6715,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1859,Z7516,Z1859,Z1859⟩,Z2786,(R (R Z5115 u14 14) u78 78)⟩,⟨⟨Z1231,(R (R Z6880 u64 64) u128 128),Z1231,Z1231⟩,⟨Z2067,Z7692,Z2067,Z2067⟩,Z3006,Z5531⟩⟩,⟨⟨⟨(R u84 Z177 84),Z6024,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u29 Z1468 29),Z7089,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u49 Z2490 49),Z3335⟩,⟨⟨(R u12 Z574 12),Z6508,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R (R Z1759 u97 97) u106 106),Z7313,(R (R Z1759 u97 97) u106 106),(R (R Z1759 u97 97) u106 106)⟩,(R u84 Z2664 84),Z3799⟩,⟨⟨Z1042,Z6765,Z1042,Z1042⟩,⟨(R u109 (R u103 Z1912 103) 109),Z7548,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2841,(R (R Z5137 u14 14) u78 78)⟩,⟨⟨(R u93 Z1299 93),Z6911,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2219,Z7719,Z2219,Z2219⟩,Z3042,(R (R Z5634 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5710 u42 42) u106 106),Z35,Z35⟩,⟨Z1357,(R Z6971 u24 24),Z1357,Z1357⟩,⟨(R u12 Z2262 12),Z7757,(R u12 Z2262 12),(R u12 Z2262 12)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u79 Z340 79),Z6228,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u29 Z1504 29),(R (R Z7187 u64 64) u128 128),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u49 Z2531 49),Z3531⟩,⟨⟨(R u84 Z922 84),Z6588,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1823,Z7363,Z1823,Z1823⟩,Z2743,Z3876⟩,⟨⟨Z1136,Z6830,Z1136,Z1136⟩,⟨(R u103 Z2007 103),(R (R Z7617 u64 64) u128 128),(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R u49 Z2895 49),(R (R (R (R Z5176 u14 14) u42 42) u78 78) u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5773 u42 42) u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1395,Z6995,Z1395,Z1395⟩,⟨(R u109 Z2316 109),(R (R Z7796 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u65 Z434 65),Z6368,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1568 29),Z7238,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u49 Z2578 49),Z3635⟩,⟨⟨Z980,(R (R Z6672 u64 64) u128 128),Z980,Z980⟩,⟨Z1845,Z7495,Z1845,Z1845⟩,Z2774,(R (R Z5098 u14 14) u78 78)⟩,⟨⟨Z1181,Z6856,Z1181,Z1181⟩,⟨(R u8 Z2045 8),(R Z7667 u24 24),(R u8 Z2045 8),(R u8 Z2045 8)⟩,Z2987,Z5464⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5968,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u12 Z1429 12),(R (R Z7035 u64 64) u128 128),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨Z2435,(R (R Z7831 u64 64) u128 128),Z2435,Z2435⟩,(R Z3234 u64 64)⟩,⟨⟨(R u79 Z550 79),(R Z6460 u24 24),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z7277 u64 64) u128 128),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,(R u113 Z2617 113),Z3758⟩,⟨⟨(R u84 Z1030 84),Z6721,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1863,Z7520,Z1863,Z1863⟩,(R Z2810 u39 39),(R (R (R (R Z5120 u14 14) u42 42) u78 78) u106 106)⟩,⟨⟨(R u84 Z1238 84),Z6887,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u109 Z2121 109),Z7698,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3026,(R (R Z5569 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z6100 u64 64) u128 128),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1474 29),(R (R Z7094 u64 64) u128 128),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 Z2506 113),Z3395⟩,⟨⟨(R u12 Z581 12),Z6524,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R (R Z1763 u97 97) u106 106),Z7323,(R (R Z1763 u97 97) u106 106),(R (R Z1763 u97 97) u106 106)⟩,(R u84 Z2669 84),Z3823⟩,⟨⟨(R u93 Z1077 93),Z6771,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1940,Z7559,Z1940,Z1940⟩,(R (R Z2864 u24 24) u64 64),(R (R Z5145 u14 14) u78 78)⟩,⟨⟨Z1322,Z6923,Z1322,Z1322⟩,⟨Z2229,(R (R Z7731 u64 64) u128 128),Z2229,Z2229⟩,Z3046,Z5663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5716,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1368,(R Z6976 u24 24),Z1368,Z1368⟩,⟨Z2285,(R (R Z7767 u64 64) u128 128),Z2285,Z2285⟩,Z3086⟩,⟨⟨(R u103 (R u79 Z344 79) 103),Z6252,(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,⟨(R u93 Z1527 93),Z7206,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2551 113),Z3575⟩,⟨⟨Z926,Z6608,Z926,Z926⟩,⟨Z1827,Z7372,Z1827,Z1827⟩,Z2754,Z3880⟩,⟨⟨Z1141,Z6839,Z1141,Z1141⟩,⟨(R u103 Z2015 103),(R Z7634 u24 24),(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R u113 Z2933 113),(R (R Z5187 u14 14) u78 78)⟩⟩,⟨⟨⟨Z87,(R (R Z5798 u42 42) u106 106),Z87,Z87⟩,⟨Z1407,(R (R Z7008 u64 64) u128 128),Z1407,Z1407⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R Z7802 u64 64) u128 128),(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u65 Z447 65),(R Z6404 u24 24),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1583 93),Z7248,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u49 Z2589 49),Z3644⟩,⟨⟨(R u84 Z1018 84),Z6692,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1851,(R Z7503 u24 24),Z1851,Z1851⟩,Z2778,(R (R Z5102 u14 14) u78 78)⟩,⟨⟨Z1195,(R (R Z6862 u64 64) u128 128),Z1195,Z1195⟩,⟨(R u8 Z2050 8),(R (R (R Z7681 u24 24) u64 64) u128 128),(R u8 Z2050 8),(R u8 Z2050 8)⟩,(R Z2995 u106 106),Z5480⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5992,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1443,Z7054,Z1443,Z1443⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7841 u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R (R Z3260 u111 111) u128 128)⟩,⟨⟨(R u79 Z556 79),(R Z6476 u24 24),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u80 Z1649 80),(R (R Z7282 u64 64) u128 128),(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R Z2650 u20 20),Z3762⟩,⟨⟨(R u84 Z1034 84),(R Z6736 u24 24),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1867,Z7525,Z1867,Z1867⟩,(R u103 Z2823 103),(R (R Z5126 u14 14) u78 78)⟩,⟨⟨(R Z1251 u72 72),(R (R Z6900 u64 64) u128 128),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2189,Z7705,Z2189,Z2189⟩,Z3031,Z5586⟩⟩,⟨⟨⟨(R Z244 u77 77),(R (R Z6168 u64 64) u128 128),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u93 Z1486 93),(R (R Z7127 u64 64) u128 128),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2512 113),Z3434⟩,⟨⟨(R u80 (R u79 Z755 79) 80),Z6540,(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R Z1789 u33 33),(R Z7334 u24 24),(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u84 Z2673 84),Z3829⟩,⟨⟨Z1114,Z6799,Z1114,Z1114⟩,⟨Z1957,Z7578,Z1957,Z1957⟩,Z2872,(R (R (R (R Z5150 u14 14) u42 42) u78 78) u106 106)⟩,⟨⟨Z1336,Z6946,Z1336,Z1336⟩,⟨(R Z2237 u111 111),Z7735,(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3050,Z5669⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5690 u42 42) u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1345,Z6953,Z1345,Z1345⟩,⟨Z2248,Z7745,Z2248,Z2248⟩,Z3056⟩,⟨⟨Z292,Z6192,Z292,Z292⟩,⟨(R u93 Z1493 93),(R (R Z7157 u64 64) u128 128),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2524 49),Z3496⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),Z6560,(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨(R u103 Z1808 103),Z7345,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u113 Z2713 113),Z3860⟩,⟨⟨Z1127,(R Z6819 u24 24),Z1127,Z1127⟩,⟨Z1969,(R (R Z7587 u64 64) u128 128),Z1969,Z1969⟩,Z2882,(R (R Z5159 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5757,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1383,Z6984,Z1383,Z1383⟩,⟨(R (R Z2294 u76 76) u106 106),(R (R Z7775 u64 64) u128 128),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,Z3098⟩,⟨⟨(R u8 Z366 8),Z6272,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u93 Z1535 93),(R Z7227 u24 24),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2556 113),Z3616⟩,⟨⟨(R (R Z958 u17 17) u20 20),Z6632,(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨Z1832,(R (R Z7391 u64 64) u128 128),Z1832,Z1832⟩,Z2764,Z3886⟩,⟨⟨Z1146,Z6845,Z1146,Z1146⟩,⟨(R (R u103 Z2025 103) u111 111),(R Z7645 u24 24),(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,Z2959,(R (R Z5192 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5840 u42 42) u106 106),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1412,Z7017,Z1412,Z1412⟩,⟨(R u109 Z2357 109),(R (R Z7814 u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z3205 u128 128)⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z6424,(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1594 93),Z7259,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u113 Z2604 113),Z3675⟩,⟨⟨(R u84 Z1023 84),(R (R Z6712 u64 64) u128 128),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1856,Z7512,Z1856,Z1856⟩,Z2783,(R (R Z5112 u14 14) u78 78)⟩,⟨⟨Z1200,Z6872,Z1200,Z1200⟩,⟨(R u103 Z2061 103),Z7689,(R u103 Z2061 103),(R u103 Z2061 103)⟩,Z3002,Z5526⟩⟩,⟨⟨⟨Z141,Z6012,Z141,Z141⟩,⟨(R u84 Z1454 84),Z7085,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u80 Z2476 80),(R (R Z7851 u64 64) u128 128),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3328⟩,⟨⟨(R u12 Z568 12),Z6496,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R (R Z1736 u33 33) u42 42),(R Z7308 u24 24),(R (R Z1736 u33 33) u42 42),(R (R Z1736 u33 33) u42 42)⟩,Z2659,Z3774⟩,⟨⟨(R u84 Z1039 84),Z6756,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u109 Z1905 109),(R (R Z7545 u64 64) u128 128),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u103 Z2833 103),(R (R Z5132 u14 14) u78 78)⟩,⟨⟨(R u93 Z1287 93),Z6908,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2212,(R (R Z7711 u64 64) u128 128),Z2212,Z2212⟩,Z3037,(R (R Z5610 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5704,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1354,Z6960,Z1354,Z1354⟩,⟨Z2259,Z7749,Z2259,Z2259⟩,Z3066⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z6216,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1500,(R Z7176 u24 24),Z1500,Z1500⟩,(R u49 Z2528 49),Z3505⟩,⟨⟨(R (R Z907 u17 17) u20 20),Z6576,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨Z1820,Z7356,Z1820,Z1820⟩,Z2731,Z3868⟩,⟨⟨Z1133,(R Z6823 u24 24),Z1133,Z1133⟩,⟨Z1975,(R (R Z7604 u64 64) u128 128),Z1975,Z1975⟩,(R Z2890 u128 128),(R (R (R (R Z5173 u14 14) u42 42) u78 78) u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5770 u42 42) u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1390,Z6992,Z1390,Z1390⟩,⟨(R u45 Z2303 45),(R (R Z7786 u64 64) u128 128),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R Z3103 u128 128)⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z6288,(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨(R u29 Z1557 29),(R Z7231 u24 24),(R u29 Z1557 29),(R u29 Z1557 29)⟩,Z2575,Z3620⟩,⟨⟨(R u84 Z968 84),(R (R Z6652 u64 64) u128 128),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1836,(R Z7489 u24 24),Z1836,Z1836⟩,Z2771,(R (R Z5092 u14 14) u78 78)⟩,⟨⟨(R Z1172 u24 24),Z6849,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2030,(R (R (R Z7659 u24 24) u64 64) u128 128),Z2030,Z2030⟩,Z2979,Z5430⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5851 u42 42) u106 106),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u12 Z1419 12),(R (R Z7026 u64 64) u128 128),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2383 45),(R (R Z7822 u64 64) u128 128),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3209⟩,⟨⟨(R u12 Z521 12),(R (R Z6448 u64 64) u128 128),(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R (R Z1628 u24 24) u64 64),Z7269,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u113 Z2614 113),Z3694⟩,⟨⟨(R u84 Z1027 84),Z6718,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1860,Z7517,Z1860,Z1860⟩,Z2787,(R (R Z5116 u14 14) u78 78)⟩,⟨⟨(R u84 Z1232 84),(R (R Z6882 u64 64) u128 128),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2070,Z7693,Z2070,Z2070⟩,Z3009,Z5532⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z6028 u64 64) u128 128),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u29 Z1469 29),Z7091,(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u49 Z2491 49),Z3337⟩,⟨⟨(R u12 Z575 12),Z6512,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R (R Z1760 u97 97) u106 106),Z7314,(R (R Z1760 u97 97) u106 106),(R (R Z1760 u97 97) u106 106)⟩,Z2665,Z3800⟩,⟨⟨(R u29 Z1044 29),Z6766,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1924,(R (R Z7551 u64 64) u128 128),Z1924,Z1924⟩,Z2843,(R (R Z5139 u14 14) u78 78)⟩,⟨⟨(R Z1304 u81 81),(R (R Z6916 u64 64) u128 128),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2223,(R (R Z7722 u64 64) u128 128),Z2223,Z2223⟩,Z3043,(R (R Z5636 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5713,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1358,(R Z6972 u24 24),Z1358,Z1358⟩,⟨Z2273,(R (R Z7758 u64 64) u128 128),Z2273,Z2273⟩,Z3080⟩,⟨⟨(R u103 (R u79 Z341 79) 103),(R (R Z6232 u64 64) u128 128),(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,⟨(R u29 Z1505 29),Z7202,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2532 49),Z3536⟩,⟨⟨(R u84 Z923 84),Z6592,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1824,Z7366,Z1824,Z1824⟩,Z2748,Z3877⟩,⟨⟨Z1137,Z6831,Z1137,Z1137⟩,⟨(R u103 Z2009 103),(R (R Z7626 u64 64) u128 128),(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R u113 Z2921 113),(R (R (R (R Z5177 u14 14) u42 42) u78 78) u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5783,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1396,(R (R Z7000 u64 64) u128 128),Z1396,Z1396⟩,⟨(R u109 Z2322 109),Z7797,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u65 Z440 65),Z6380,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1580 93),Z7240,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u49 Z2579 49),Z3639⟩,⟨⟨(R Z988 u81 81),Z6676,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1846,(R (R Z7500 u64 64) u128 128),Z1846,Z1846⟩,Z2775,(R (R Z5099 u14 14) u78 78)⟩,⟨⟨Z1184,Z6857,Z1184,Z1184⟩,⟨(R u8 Z2046 8),(R Z7668 u24 24),(R u8 Z2046 8),(R u8 Z2046 8)⟩,Z2990,Z5470⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5980,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u12 Z1432 12),(R (R Z7036 u64 64) u128 128),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R Z2456 u64 64),(R (R Z7832 u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u79 Z551 79),(R Z6464 u24 24),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z7278,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,Z2626,Z3759⟩,⟨⟨(R u84 Z1031 84),Z6722,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1864,(R (R Z7521 u64 64) u128 128),Z1864,Z1864⟩,(R u103 Z2816 103),(R (R Z5123 u14 14) u78 78)⟩,⟨⟨(R u84 Z1240 84),(R Z6889 u24 24),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u109 Z2122 109),Z7699,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3028,Z5582⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z6124 u24 24),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1483 29),(R Z7110 u24 24),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u113 Z2507 113),Z3397⟩,⟨⟨(R u12 Z585 12),Z6528,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨Z1765,Z7328,Z1765,Z1765⟩,(R u84 Z2670 84),Z3825⟩,⟨⟨(R u93 Z1082 93),Z6773,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1943,(R (R Z7560 u64 64) u128 128),Z1943,Z1943⟩,Z2867,(R (R Z5146 u14 14) u78 78)⟩,⟨⟨Z1323,Z6925,Z1323,Z1323⟩,⟨Z2230,(R (R Z7732 u64 64) u128 128),Z2230,Z2230⟩,Z3047,(R (R Z5665 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z5718 u42 42) u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1369,(R Z6980 u24 24),Z1369,Z1369⟩,⟨(R (R Z2290 u76 76) u106 106),(R (R Z7768 u64 64) u128 128),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,Z3087⟩,⟨⟨(R u103 (R u79 Z346 79) 103),Z6256,(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,⟨(R u93 Z1528 93),Z7209,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2552 113),Z3589⟩,⟨⟨Z927,Z6612,Z927,Z927⟩,⟨Z1828,(R (R Z7376 u64 64) u128 128),Z1828,Z1828⟩,Z2755,Z3881⟩,⟨⟨Z1142,Z6840,Z1142,Z1142⟩,⟨(R u103 Z2016 103),(R Z7635 u24 24),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u113 Z2934 113),(R (R Z5188 u14 14) u78 78)⟩⟩,⟨⟨⟨Z88,(R (R Z5800 u42 42) u106 106),Z88,Z88⟩,⟨Z1408,Z7009,Z1408,Z1408⟩,⟨Z2329,Z7803,Z2329,Z2329⟩,(R Z3179 u64 64)⟩,⟨⟨(R u65 Z452 65),Z6408,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1590 93),Z7249,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2590 49),Z3647⟩,⟨⟨(R u84 Z1019 84),Z6696,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1852,(R Z7505 u24 24),Z1852,Z1852⟩,Z2779,(R (R Z5103 u14 14) u78 78)⟩,⟨⟨Z1196,Z6863,Z1196,Z1196⟩,⟨(R Z2051 u39 39),(R (R (R Z7684 u24 24) u64 64) u128 128),(R Z2051 u39 39),(R Z2051 u39 39)⟩,(R Z2996 u106 106),(R (R Z5490 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5996,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1444 84),(R (R Z7067 u64 64) u128 128),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7842 u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R (R Z3261 u111 111) u128 128)⟩,⟨⟨(R u79 Z557 79),(R Z6480 u24 24),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1654 u128 128),(R (R Z7286 u64 64) u128 128),(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R Z2651 u20 20),Z3763⟩,⟨⟨(R u84 Z1035 84),(R (R Z6747 u64 64) u128 128),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1869,(R (R Z7530 u64 64) u128 128),Z1869,Z1869⟩,(R u103 Z2827 103),(R (R Z5127 u14 14) u78 78)⟩,⟨⟨Z1254,Z6901,Z1254,Z1254⟩,⟨Z2197,Z7706,Z2197,Z2197⟩,Z3032,Z5587⟩⟩,⟨⟨⟨Z247,Z6172,Z247,Z247⟩,⟨(R u93 Z1488 93),Z7130,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u113 Z2515 113),Z3488⟩,⟨⟨(R u80 (R u79 Z756 79) 80),Z6544,(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨(R (R Z1791 u33 33) u39 39),(R Z7337 u24 24),(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,(R u84 Z2674 84),Z3830⟩,⟨⟨(R Z1119 u24 24),(R (R Z6805 u64 64) u128 128),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1962,Z7579,Z1962,Z1962⟩,Z2873,(R (R Z5153 u14 14) u78 78)⟩,⟨⟨Z1337,(R Z6947 u24 24),Z1337,Z1337⟩,⟨(R Z2238 u111 111),(R (R Z7740 u64 64) u128 128),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3051,Z5670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5694,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1349,Z6955,Z1349,Z1349⟩,⟨(R u12 Z2249 12),Z7746,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3060⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z6196,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u93 Z1495 93),(R (R Z7162 u64 64) u128 128),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u49 Z2525 49),Z3498⟩,⟨⟨(R (R Z904 u17 17) u20 20),Z6564,(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨(R Z1815 u97 97),Z7347,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u113 Z2714 113),Z3861⟩,⟨⟨Z1128,(R Z6820 u24 24),Z1128,Z1128⟩,⟨Z1971,Z7589,Z1971,Z1971⟩,Z2885,(R (R Z5162 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5758,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1384,Z6986,Z1384,Z1384⟩,⟨(R u45 Z2297 45),Z7776,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R Z3099 u128 128)⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z6276,(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨(R Z1552 u78 78),(R Z7228 u24 24),(R Z1552 u78 78),(R Z1552 u78 78)⟩,(R u113 Z2557 113),Z3617⟩,⟨⟨(R (R Z959 u17 17) u20 20),Z6636,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨Z1833,(R (R Z7394 u64 64) u128 128),Z1833,Z1833⟩,Z2768,(R (R Z5088 u14 14) u78 78)⟩,⟨⟨Z1147,Z6846,Z1147,Z1147⟩,⟨(R (R u103 Z2027 103) u111 111),(R (R (R Z7651 u24 24) u64 64) u128 128),(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,(R Z2970 u42 42),(R (R Z5424 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5843 u42 42) u106 106),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1413,Z7020,Z1413,Z1413⟩,⟨(R u109 Z2358 109),(R (R Z7816 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R Z3206 u128 128)⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z6432,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u93 (R u79 Z1595 79) 93),(R (R Z7264 u64 64) u128 128),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,(R u113 Z2605 113),Z3689⟩,⟨⟨(R u84 Z1024 84),Z6713,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1857,Z7513,Z1857,Z1857⟩,Z2784,(R (R Z5113 u14 14) u78 78)⟩,⟨⟨(R u84 Z1228 84),(R (R Z6873 u64 64) u128 128),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u103 Z2062 103),Z7690,(R u103 Z2062 103),(R u103 Z2062 103)⟩,Z3003,Z5529⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z6016,(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨(R u84 Z1457 84),Z7086,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u80 Z2479 80),(R (R Z7852 u64 64) u128 128),(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3331⟩,⟨⟨(R u12 Z569 12),Z6500,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1750,Z7309,Z1750,Z1750⟩,(R u84 Z2661 84),Z3793⟩,⟨⟨(R u84 Z1040 84),Z6758,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u109 Z1906 109),Z7546,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2835,(R (R Z5135 u14 14) u78 78)⟩,⟨⟨(R u93 Z1292 93),Z6909,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2217,Z7712,Z2217,Z2217⟩,Z3038,Z5614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5706,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1355,Z6966,Z1355,Z1355⟩,⟨(R u12 Z2260 12),(R (R Z7753 u64 64) u128 128),(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3067⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z6220,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R u29 Z1501 29),Z7180,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2529 49),Z3506⟩,⟨⟨(R u84 Z920 84),Z6580,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1821,(R (R Z7361 u64 64) u128 128),Z1821,Z1821⟩,Z2734,Z3874⟩,⟨⟨Z1134,(R (R (R Z6828 u24 24) u64 64) u128 128),Z1134,Z1134⟩,⟨(R u103 Z2004 103),(R (R Z7611 u64 64) u128 128),(R u103 Z2004 103),(R u103 Z2004 103)⟩,(R Z2891 u128 128),(R (R (R (R Z5174 u14 14) u42 42) u78 78) u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5771 u42 42) u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1393,Z6993,Z1393,Z1393⟩,⟨(R u109 Z2314 109),(R (R Z7790 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3104 u128 128)⟩,⟨⟨Z406,(R (R Z6292 u64 64) u128 128),Z406,Z406⟩,⟨(R u29 Z1564 29),(R Z7232 u24 24),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2576 49),Z3632⟩,⟨⟨(R u84 Z971 84),Z6656,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1837,Z7490,Z1837,Z1837⟩,Z2772,(R (R (R (R Z5095 u14 14) u42 42) u78 78) u106 106)⟩,⟨⟨Z1175,Z6850,Z1175,Z1175⟩,⟨(R u8 Z2043 8),(R Z7662 u24 24),(R u8 Z2043 8),(R u8 Z2043 8)⟩,Z2983,Z5455⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5871,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u12 Z1423 12),(R (R Z7030 u64 64) u128 128),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u45 Z2385 45),(R (R Z7826 u64 64) u128 128),(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u12 Z522 12),(R Z6452 u24 24),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z7271 u64 64) u128 128),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u113 Z2615 113),Z3722⟩,⟨⟨(R u84 Z1028 84),(R Z6719 u24 24),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1861,Z7518,Z1861,Z1861⟩,Z2796,(R (R Z5117 u14 14) u78 78)⟩,⟨⟨(R u84 Z1234 84),(R (R Z6883 u64 64) u128 128),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z2073,(R (R Z7696 u64 64) u128 128),Z2073,Z2073⟩,Z3011,(R (R Z5544 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z6060,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u29 Z1470 29),Z7092,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u49 Z2495 49),Z3339⟩,⟨⟨(R u12 Z579 12),Z6516,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R Z1761 u97 97),Z7316,(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u84 Z2667 84),Z3813⟩,⟨⟨(R u93 Z1070 93),Z6769,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1936,Z7553,Z1936,Z1936⟩,Z2846,(R (R (R (R Z5141 u14 14) u42 42) u78 78) u106 106)⟩,⟨⟨Z1307,(R Z6920 u24 24),Z1307,Z1307⟩,⟨Z2224,(R (R Z7726 u64 64) u128 128),Z2224,Z2224⟩,Z3044,Z5653⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5714,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1359,(R Z6974 u24 24),Z1359,Z1359⟩,⟨Z2274,(R (R Z7762 u64 64) u128 128),Z2274,Z2274⟩,Z3081⟩,⟨⟨(R u103 Z342 103),Z6244,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u29 Z1507 29),(R Z7203 u24 24),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2549 113),Z3540⟩,⟨⟨(R u84 Z924 84),Z6596,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1825,(R (R Z7369 u64 64) u128 128),Z1825,Z1825⟩,Z2749,Z3878⟩,⟨⟨Z1139,Z6833,Z1139,Z1139⟩,⟨(R u103 Z2010 103),(R (R Z7632 u64 64) u128 128),(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u113 Z2927 113),(R (R Z5180 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5787,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1402,Z7002,Z1402,Z1402⟩,⟨(R u109 Z2323 109),Z7798,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u65 Z441 65),Z6392,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1581 93),Z7242,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u49 Z2587 49),Z3641⟩,⟨⟨(R u84 Z1016 84),Z6680,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1848,(R Z7501 u24 24),Z1848,Z1848⟩,Z2776,(R (R Z5100 u14 14) u78 78)⟩,⟨⟨Z1190,Z6860,Z1190,Z1190⟩,⟨(R u8 Z2048 8),(R (R (R Z7672 u24 24) u64 64) u128 128),(R u8 Z2048 8),(R u8 Z2048 8)⟩,(R Z2993 u106 106),Z5472⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5984 u24 24),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1440,Z7039,Z1440,Z1440⟩,⟨(R Z2457 u16 16),(R (R Z7836 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3237⟩,⟨⟨Z554,(R Z6468 u24 24),Z554,Z554⟩,⟨(R u80 Z1638 80),Z7279,(R u80 Z1638 80),(R u80 Z1638 80)⟩,Z2628,Z3760⟩,⟨⟨(R u84 Z1032 84),Z6723,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1865,Z7522,Z1865,Z1865⟩,(R u103 Z2819 103),(R (R Z5124 u14 14) u78 78)⟩,⟨⟨Z1242,Z6890,Z1242,Z1242⟩,⟨(R u109 Z2128 109),Z7701,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3029,Z5584⟩⟩,⟨⟨⟨(R u65 Z233 65),Z6140,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1484 93),(R (R (R Z7117 u24 24) u64 64) u128 128),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2508 113),Z3399⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R (R Z6532 u64 64) u128 128),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R (R Z1786 u33 33) u39 39),(R (R Z7331 u64 64) u128 128),(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,Z2671,Z3826⟩,⟨⟨(R Z1091 u81 81),(R (R Z6778 u64 64) u128 128),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1948,(R (R Z7566 u64 64) u128 128),Z1948,Z1948⟩,Z2869,(R (R Z5147 u14 14) u78 78)⟩,⟨⟨Z1327,Z6930,Z1327,Z1327⟩,⟨Z2235,Z7733,Z2235,Z2235⟩,Z3048,Z5666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5724,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1370,(R (R (R Z6981 u24 24) u64 64) u128 128),Z1370,Z1370⟩,⟨(R (R Z2291 u76 76) u106 106),Z7769,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,Z3088⟩,⟨⟨(R u8 Z354 8),Z6260,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u93 Z1530 93),(R (R Z7214 u64 64) u128 128),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u113 Z2553 113),Z3613⟩,⟨⟨Z929,Z6616,Z929,Z929⟩,⟨Z1829,(R (R Z7382 u64 64) u128 128),Z1829,Z1829⟩,Z2757,Z3883⟩,⟨⟨Z1143,Z6841,Z1143,Z1143⟩,⟨(R u103 Z2019 103),(R Z7636 u24 24),(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R u113 Z2939 113),(R (R Z5189 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5801 u42 42) u106 106),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1409,Z7010,Z1409,Z1409⟩,⟨(R u45 Z2331 45),Z7806,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3181 u64 64)⟩,⟨⟨(R Z455 u77 77),Z6412,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z7251,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,(R u49 Z2591 49),Z3649⟩,⟨⟨(R u84 Z1020 84),(R (R Z6700 u64 64) u128 128),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1853,(R Z7506 u24 24),Z1853,Z1853⟩,Z2780,(R (R Z5106 u14 14) u78 78)⟩,⟨⟨Z1197,(R (R Z6868 u64 64) u128 128),Z1197,Z1197⟩,⟨(R u103 Z2057 103),(R (R (R Z7686 u24 24) u64 64) u128 128),(R u103 Z2057 103),(R u103 Z2057 103)⟩,(R Z2997 u106 106),Z5505⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6000,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1446,Z7082,Z1446,Z1446⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z7845 u64 64) u128 128),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,(R Z3263 u111 111)⟩,⟨⟨Z558,(R Z6484 u24 24),Z558,Z558⟩,⟨Z1712,(R (R Z7289 u64 64) u128 128),Z1712,Z1712⟩,(R Z2652 u20 20),Z3764⟩,⟨⟨(R u84 Z1036 84),(R Z6752 u24 24),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1870,Z7532,Z1870,Z1870⟩,(R u103 Z2829 103),(R (R Z5128 u14 14) u78 78)⟩,⟨⟨(R u29 Z1255 29),Z6904,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2198,Z7707,Z2198,Z2198⟩,Z3033,Z5589⟩⟩,⟨⟨⟨(R u8 Z251 8),Z6180,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R u93 Z1489 93),(R (R Z7144 u64 64) u128 128),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3489⟩,⟨⟨(R u80 (R u79 Z758 79) 80),Z6548,(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨(R u103 Z1796 103),(R (R (R Z7342 u24 24) u64 64) u128 128),(R u103 Z1796 103),(R u103 Z1796 103)⟩,Z2675,Z3847⟩,⟨⟨Z1122,Z6809,Z1122,Z1122⟩,⟨Z1963,Z7580,Z1963,Z1963⟩,Z2876,(R (R Z5154 u14 14) u78 78)⟩,⟨⟨Z1342,Z6948,Z1342,Z1342⟩,⟨(R Z2240 u111 111),Z7741,(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3052,Z5671⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22578 ok22578)
