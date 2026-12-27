import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1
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
private def s38120 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293443) (lf 1153029267752779812) (lf 57349)) (node (lf 12148056197) (lf 1008913530995081268) (lf 12148056197) (lf 12148056197)) (node (lf 12953575599) (lf 8265096207105371308084) (lf 12953575599) (lf 12953575599)) (node (lf 9224371956932425629850) (lf 1130538758749208632) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 1188989885655097348) (lf 3473723) (lf 891813887195267128) (lf 1188989885655097348)) (node (lf 130304007577765) (lf 6346382606463792283672) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535120453641) (lf 138001863180296) (lf 44535120453641) (lf 44535120453641)) (node (lf 1990819) (lf 1099005862830047336) (lf 1990819) (lf 1990819))) (node (node (lf 46732801122323) (lf 3408241) (lf 1062977062656868440) (lf 46732801122323)) (node (lf 29140480991253) (lf 7379472334386467536924) (lf 29140480991253) (lf 29140480991253)) (node (lf 8707854109071898132620) (lf 738675560972320788) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315497005) (lf 101160975794184) (lf 7315497005) (lf 7315497005))) (node (node (lf 48932092846103) (lf 819744752848519196) (lf 48932092846103) (lf 48932092846103)) (node (lf 12953526455) (lf 7379562415175108132908) (lf 12953526455) (lf 12953526455)) (node (lf 134704470204565) (lf 1098968479434702884) (lf 134704470204565) (lf 134704470204565)) (node (lf 69826975031351) (lf 675621313871790100) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 1335431) (lf 3162383) (lf 1153022670817132582) (lf 1335431)) (node (lf 15503515783) (lf 900825489529700416) (lf 15503515783) (lf 15503515783)) (node (lf 1153027620231151792) (lf 8265105215404137693238) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 14832803997) (lf 1130537660042870852) (lf 14832803997) (lf 14832803997))) (node (node (lf 11610988683) (lf 3260743) (lf 1153055657374416952) (lf 11610988683)) (node (lf 61026049810471) (lf 7822194189957278826520) (lf 61026049810471) (lf 61026049810471)) (node (lf 128107132035271) (lf 138005219033096) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443613413) (lf 140753461534830) (lf 16443613413) (lf 16443613413))) (node (node (lf 117110136283283) (lf 3416479) (lf 117110136283283) (lf 117110136283283)) (node (lf 103915996881045) (lf 7084360458003596869660) (lf 103915996881045) (lf 103915996881045)) (node (lf 16040845455) (lf 1130533258775068692) (lf 16040845455) (lf 16040845455)) (node (lf 69826438324271) (lf 1098987168514752520) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 12349284502) (lf 1008895937198424092) (lf 12349284502) (lf 12349284502)) (node (lf 516147) (lf 8265105209906579554348) (lf 516147) (lf 516147)) (node (lf 103367511432038389123694614) (lf 1044926383417786406) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9372058511608756486326) (lf 1153055654958497812) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 4630683653) (lf 3178789) (lf 828759094365454384) (lf 4630683653)) (node (lf 127555161342116) (lf 1144019866924638272) (lf 127555161342116) (lf 127555161342116)) (node (lf 97926681079912863791333380) (lf 9371909865326282195008) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1843297) (lf 1130537660177088582) (lf 1843297) (lf 1843297))) (node (node (lf 1171471) (lf 3408215) (lf 1107993268392230980) (lf 1171471)) (node (lf 8781505959783715618958) (lf 7527082313574408159256) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1679437) (lf 1130517865075179532) (lf 1679437) (lf 1679437)) (node (lf 7986798631) (lf 792716001010696200) (lf 7986798631) (lf 7986798631))) (node (node (lf 7822230220957885309060) (lf 774708756306296856) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 65425170161703) (lf 8265006121918684200988) (lf 65425170161703) (lf 65425170161703)) (node (lf 15101206729) (lf 1130512368188047382) (lf 15101206729) (lf 15101206729)) (node (lf 7315726417) (lf 140753326931976) (lf 7315726417) (lf 7315726417))) (node (node (lf 516111) (lf 918841537910636588) (lf 516111) (lf 516111)) (node (lf 2056363) (lf 7527136368864564609070) (lf 2056363) (lf 2056363)) (node (lf 53332287348809) (lf 891809493645049904) (lf 53332287348809) (lf 53332287348809)) (node (lf 140753864818872) (lf 1153018271696814102) (lf 140753864818872) (lf 140753864818872)))) (node (node (node (lf 4764852231) (lf 3506477) (lf 1153035865627951152) (lf 4764852231)) (node (lf 1417261) (lf 1008918479804039244) (lf 1417261) (lf 1417261)) (node (lf 12027664485213765386246) (lf 9371954913417183887446) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 942183) (lf 140751448268880) (lf 942183) (lf 942183))) (node (node (lf 13959807116) (lf 3514795) (lf 8707908146763358076998) (lf 13959807116)) (node (lf 1581233) (lf 7896107267041817853976) (lf 1581233) (lf 1581233)) (node (lf 100344827939109294114897932) (lf 792718756098211854) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15638241481) (lf 891803990382395400) (lf 15638241481) (lf 15638241481))) (node (node (lf 819738705199775878) (lf 954870333587488792) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 9076653868811560468630) (lf 9371954881531346681884) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 64327135158341) (lf 828752501791981604) (lf 64327135158341) (lf 64327135158341)) (node (lf 9224480056519836713138) (lf 1153055654421626892) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 352291) (lf 954870335063883822) (lf 352291) (lf 352291)) (node (lf 12953559197) (lf 8265105211006091182126) (lf 12953559197) (lf 12953559197)) (node (lf 680011) (lf 140749300785200) (lf 680011) (lf 680011)) (node (lf 9445881521099734106334) (lf 140747555405846) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 90119) (lf 3482023) (lf 936838888352776228) (lf 90119)) (node (lf 125906229502117) (lf 900819991971561526) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325167) (lf 9371954894725486215220) (lf 17114325167) (lf 17114325167)) (node (lf 794717) (lf 1130512371275055172) (lf 794717) (lf 794717))) (node (node (lf 2885804043) (lf 3375425) (lf 8707800052675719594040) (lf 2885804043)) (node (lf 6936768500368374268044) (lf 7084252369413516525592) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 48933703852101) (lf 138002668584968) (lf 48933703852101) (lf 48933703852101)) (node (lf 7852597349) (lf 140754334580840) (lf 7852597349) (lf 7852597349))) (node (node (lf 29139004465157) (lf 3277173) (lf 140753461166168) (lf 29139004465157)) (node (lf 64325255864341) (lf 8264916049926136627228) (lf 64325255864341) (lf 64325255864341)) (node (lf 14966988999) (lf 1130500273425743892) (lf 14966988999) (lf 14966988999)) (node (lf 130307833233612) (lf 891820483057057800) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 31337759285257) (lf 878307490923020316) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953526453) (lf 8265006130714777223212) (lf 12953526453) (lf 12953526453)) (node (lf 1098995421161226388) (lf 140754334023716) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17114783987) (lf 6789194534027151147028) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 1335443) (lf 3277077) (lf 1153029267886997542) (lf 1335443)) (node (lf 11879637157) (lf 918839888039215168) (lf 11879637157) (lf 11879637157)) (node (lf 565315) (lf 7822320312737077985344) (lf 565315) (lf 565315)) (node (lf 6510338135) (lf 140754334285892) (lf 6510338135) (lf 6510338135))) (node (node (lf 112711552835723) (lf 3342667) (lf 8707755023276515573828) (lf 112711552835723)) (node (lf 61026049777679) (lf 6641611576436974796824) (lf 61026049777679) (lf 61026049777679)) (node (lf 127556839325892) (lf 698139315498287116) (lf 127556839325892) (lf 127556839325892)) (node (lf 16443547813) (lf 140754334679156) (lf 16443547813) (lf 16443547813))) (node (node (lf 99516071190661) (lf 3539325) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002857885867424759956) (lf 7896017197248293535772) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1071978771065159822) (lf 1130538756333289492) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16040943791) (lf 1044949469739221000) (lf 16040943791) (lf 16040943791))) (node (node (lf 1269899) (lf 1144000075715338268) (lf 1269899) (lf 1269899)) (node (lf 1548467) (lf 7084360467899201519662) (lf 1548467) (lf 1548467)) (node (lf 122609976533143) (lf 1071947981182058534) (lf 122609976533143) (lf 122609976533143)) (node (lf 17249001705) (lf 6494001593950499291158) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 13221601413) (lf 3309861) (lf 1153022671488221232) (lf 13221601413)) (node (lf 1400875) (lf 963880284506996808) (lf 1400875) (lf 1400875)) (node (lf 125908377247941) (lf 9371864833728054919240) (lf 125908377247941) (lf 125908377247941)) (node (lf 141302345490641) (lf 140754334302278) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 11745222795) (lf 3277145) (lf 9076861041537218084932) (lf 11745222795)) (node (lf 3288719405) (lf 9371756720948718764056) (lf 3288719405) (lf 3288719405)) (node (lf 42336231399437) (lf 1062934733606715404) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638257863) (lf 936831191234035720) (lf 15638257863) (lf 15638257863))) (node (node (lf 47832447000599) (lf 878300893584719896) (lf 47832447000599) (lf 47832447000599)) (node (lf 93696104730988573316399126) (lf 7896107269240841109532) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15101206733) (lf 1130531059885998102) (lf 15101206733) (lf 15101206733)) (node (lf 1657385143260479568) (lf 1153002877862707212) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 532509) (lf 1008900880973979692) (lf 532509) (lf 532509)) (node (lf 4362575925) (lf 7527172397661583638574) (lf 4362575925) (lf 4362575925)) (node (lf 53332287332377) (lf 96767425839152) (lf 53332287332377) (lf 53332287332377)) (node (lf 208914994790492) (lf 8707691947592964833302) (lf 208914994790492) (lf 208914994790492)))) (node (node (node (lf 10134610055) (lf 3391797) (lf 8781695110963702595632) (lf 10134610055)) (node (lf 59926672416805) (lf 963886881576763476) (lf 59926672416805) (lf 59926672416805)) (node (lf 14430052551) (lf 85222083428360) (lf 14430052551) (lf 14430052551)) (node (lf 1892581) (lf 129752774836312) (lf 1892581) (lf 1892581))) (node (node (lf 13960085644) (lf 3260771) (lf 1153055658313941062) (lf 13960085644)) (node (lf 7717953587) (lf 7896125281440327368728) (lf 7717953587) (lf 7717953587)) (node (lf 121510062301381) (lf 1130512367651176462) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315742795) (lf 828759092217905160) (lf 7315742795) (lf 7315742795))) (node (node (lf 963870386017198214) (lf 1008895936929988632) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 35737953558553) (lf 7527055302971760164908) (lf 35737953558553) (lf 35737953558553)) (node (lf 64327403610133) (lf 891802896575283236) (lf 64327403610133) (lf 64327403610133)) (node (lf 7852433461) (lf 1153003977508569102) (lf 7852433461) (lf 7852433461))) (node (node (lf 1400995) (lf 1144009973803499566) (lf 1400995) (lf 1400995)) (node (lf 1564735) (lf 8264961099116549947444) (lf 1564735) (lf 1564735)) (node (lf 1810635) (lf 891813891691561016) (lf 1810635) (lf 1810635)) (node (lf 17249067233) (lf 9076861016248450646038) (lf 17249067233) (lf 17249067233))))) (node (node (node (node (lf 548883) (lf 3211529) (lf 9002947946860493013028) (lf 548883)) (node (lf 10846928735012479320070) (lf 918841538581725238) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 4362543153) (lf 8265006136212335362102) (lf 4362543153) (lf 4362543153)) (node (lf 6241820701) (lf 138001863344196) (lf 6241820701) (lf 6241820701))) (node (node (lf 1155085) (lf 3547567) (lf 140749837107256) (lf 1155085)) (node (lf 8707709974640019669132) (lf 7895909108658213191704) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48933166948361) (lf 138004279394312) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315693605) (lf 1130537662727225452) (lf 7315693605) (lf 7315693605))) (node (node (lf 83418980840616371656237074) (lf 3252619) (lf 9003074085033454960744) (lf 83418980840616371656237074)) (node (lf 93091568025196665124454420) (lf 7084333436405832597532) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14966988943) (lf 891797948303196180) (lf 14966988943) (lf 14966988943)) (node (lf 1067481769849749676) (lf 1062957271447273480) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 5972893705) (lf 918823944650850332) (lf 5972893705) (lf 5972893705)) (node (lf 1515701) (lf 8265042159511796252716) (lf 1515701) (lf 1515701)) (node (lf 48934106488855) (lf 882796796832153638) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114783959) (lf 1153022669609173012) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 872488965) (lf 3490077) (lf 1062940778773020710) (lf 872488965)) (node (lf 15637815463) (lf 954870336271843392) (lf 15637815463) (lf 15637815463)) (node (lf 1614019) (lf 7822338327135587500096) (lf 1614019) (lf 1614019)) (node (lf 778327) (lf 138001997561926) (lf 778327) (lf 778327))) (node (node (lf 11611119757) (lf 3457357) (lf 936856480538820676) (lf 11611119757)) (node (lf 97318524477583) (lf 7527055291976643887128) (lf 97318524477583) (lf 97318524477583)) (node (lf 7181279307) (lf 747682759690207244) (lf 7181279307) (lf 7181279307)) (node (lf 7449944167) (lf 140747017928712) (lf 7449944167) (lf 7449944167))) (node (node (lf 117108525670533) (lf 3441023) (lf 117108525670533) (lf 117108525670533)) (node (lf 1499191) (lf 7527091322972686172188) (lf 1499191) (lf 1499191)) (node (lf 53331750395977) (lf 747682760361295894) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114718383) (lf 129749620555784) (lf 17114718383) (lf 17114718383))) (node (node (lf 10478164998020038557708) (lf 819749701120606252) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1564851) (lf 7896017207143898185774) (lf 1564851) (lf 1564851)) (node (lf 999917328870719638) (lf 1107976778201088038) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17248985273) (lf 1153012774138593302) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 882795696851353733) (lf 3227943) (lf 8707746005082144538672) (lf 882795696851353733)) (node (lf 3154468875) (lf 1144024264971190339) (lf 3154468875) (lf 3154468875)) (node (lf 7822338331541218279556) (lf 9371954905720602493000) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 140752589668572) (lf 1130531063778312272) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 1433743) (lf 3440987) (lf 936857580050448454) (lf 1433743)) (node (lf 106114751783085) (lf 7379562404179991855128) (lf 106114751783085) (lf 106114751783085)) (node (lf 51132727140365) (lf 1130537656284774412) (lf 51132727140365) (lf 51132727140365)) (node (lf 16040911015) (lf 140747554865160) (lf 16040911015) (lf 16040911015))) (node (node (lf 84023517546404981246148614) (lf 864774695634100248) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 100617327796375) (lf 7896125283639350624284) (lf 100617327796375) (lf 100617327796375)) (node (lf 14430150867) (lf 1130537656955863062) (lf 14430150867) (lf 14430150867)) (node (lf 1657384043480219696) (lf 1153011673955860492) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 794689) (lf 810743601377476654) (lf 794689) (lf 794689)) (node (lf 4094074925) (lf 9371846805035894243374) (lf 4094074925) (lf 4094074925)) (node (lf 12691792317210438565912) (lf 1062946279485440048) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 1711431637323710524) (lf 8707745990788493377558) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 13355901063) (lf 3424567) (lf 9076861030542101807152) (lf 13355901063)) (node (lf 90671650296583557193433100) (lf 1144030862041055299) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8486466154191170060422) (lf 137999715434504) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876131) (lf 138005084799064) (lf 1876131) (lf 1876131))) (node (node (lf 12013707411) (lf 3211625) (lf 8707908152260916215888) (lf 12013707411)) (node (lf 12148170899) (lf 9371900836136794882072) (lf 12148170899) (lf 12148170899)) (node (lf 121510062301325) (lf 1044920335231418382) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906726059) (lf 96762929217544) (lf 15906726059) (lf 15906726059))) (node (node (lf 13745439023113) (lf 774708756574732316) (lf 13745439023113) (lf 13745439023113)) (node (lf 1405158271937331224) (lf 7084360466799689891884) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 102762089264516544363790356) (lf 90170356072484) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 134706483601589) (lf 1153022669206519822) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 55528894341157) (lf 900818892459933748) (lf 55528894341157) (lf 55528894341157)) (node (lf 8523358271) (lf 7896071253637961613364) (lf 8523358271) (lf 8523358271)) (node (lf 1827019) (lf 138001058037816) (lf 1827019) (lf 1827019)) (node (lf 141304291655872) (lf 1153012775078117412) (lf 141304291655872) (lf 141304291655872))))) (node (node (node (node (lf 1204357) (lf 3326217) (lf 9076861023945032040484) (lf 1204357)) (node (lf 11745419399) (lf 1008913531129298998) (lf 11745419399) (lf 11745419399)) (node (lf 141300197695665) (lf 9371846809433940754486) (lf 141300197695665) (lf 141300197695665)) (node (lf 15101305045) (lf 1130533261996294212) (lf 15101305045) (lf 15101305045))) (node (node (lf 9887652997285959254020) (lf 3293509) (lf 9003074058645175894072) (lf 9887652997285959254020)) (node (lf 26941189316623) (lf 6641602569237720039448) (lf 26941189316623) (lf 26941189316623)) (node (lf 57729796874249) (lf 138004682096648) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906709733) (lf 1099009161364930670) (lf 15906709733) (lf 15906709733))) (node (node (lf 99516071190675) (lf 3187075) (lf 1153052362329145452) (lf 99516071190675)) (node (lf 103916265447589) (lf 7895990175650529263644) (lf 103916265447589) (lf 103916265447589)) (node (lf 16040681615) (lf 137998642118676) (lf 16040681615) (lf 16040681615)) (node (lf 7449960495) (lf 936857579513495560) (lf 7449960495) (lf 7449960495))) (node (node (lf 101165338640532) (lf 954848888547205148) (lf 101165338640532) (lf 101165338640532)) (node (lf 12953526425) (lf 8265060173910305767468) (lf 12953526425) (lf 12953526425)) (node (lf 65426780905495) (lf 936839992360697894) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577650871) (lf 1153035863748902932) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1409392645) (lf 3490079) (lf 1153051258119880742) (lf 1409392645)) (node (lf 15637880997) (lf 1008911880586788928) (lf 15637880997) (lf 15637880997)) (node (lf 1613893) (lf 7896161332227578953792) (lf 1613893) (lf 1613893)) (node (lf 17114603743) (lf 1130533262130511942) (lf 17114603743) (lf 17114603743))) (node (node (lf 112710479093893) (lf 3375445) (lf 1044942872669519940) (lf 112710479093893)) (node (lf 7010555477762724118670) (lf 9371729699350954491928) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15772262603) (lf 1130504670935449612) (lf 15772262603) (lf 15772262603)) (node (lf 7986864231) (lf 81369766199304) (lf 7986864231) (lf 7986864231))) (node (node (lf 7822122132367603810436) (lf 107212852977692) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 31339772698647) (lf 7379562406379015110684) (lf 31339772698647) (lf 31339772698647)) (node (lf 1513262256791060552) (lf 1130504671606538262) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 7449976881) (lf 17180590088) (lf 7449976881) (lf 7449976881))) (node (node (lf 990895282651873428) (lf 878307491996762156) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1466539) (lf 7527091332868290822190) (lf 1466539) (lf 1466539)) (node (lf 9076798001593970114710) (lf 828759098861748272) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153056760913526968) (lf 8707655918795945803798) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 2617319431) (lf 3162411) (lf 936845485422542896) (lf 2617319431)) (node (lf 11611234443) (lf 963882476215304259) (lf 11611234443) (lf 11611234443)) (node (lf 1630279) (lf 9371909871923351961676) (lf 1630279) (lf 1630279)) (node (lf 843877) (lf 1130534362313244752) (lf 843877) (lf 843877))) (node (node (lf 14026924173) (lf 3318163) (lf 1062958370959065158) (lf 14026924173)) (node (lf 12953460911) (lf 8265006119719660945432) (lf 12953460911) (lf 12953460911)) (node (lf 100344237589254090412032012) (lf 1130484879860072462) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9076870068535266164902) (lf 90165859352584) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 118207768879239) (lf 900809545872900120) (lf 118207768879239) (lf 118207768879239)) (node (lf 9076653869361651925158) (lf 8265096193911231774748) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14430134419) (lf 747687708499165220) (lf 14430134419) (lf 14430134419)) (node (lf 16577896691) (lf 1153030365653811212) (lf 16577896691) (lf 16577896691))) (node (node (lf 6510092313) (lf 900815593925050414) (lf 6510092313) (lf 6510092313)) (node (lf 499757) (lf 9371864819434403758126) (lf 499757) (lf 499757)) (node (lf 778333) (lf 1098975076504469552) (lf 778333) (lf 778333)) (node (lf 1720444884026638398) (lf 936831191771381782) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 9740205143286557491204) (lf 3309881) (lf 7305793459875714990136) (lf 9740205143286557491204)) (node (lf 90673421238057828838834188) (lf 1144031961552699459) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 57729259987013) (lf 138000520839176) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892515) (lf 1062977065811017832) (lf 1892515) (lf 1892515))) (node (node (lf 7748434236364146507923) (lf 3359083) (lf 9076861048134287851600) (lf 7748434236364146507923)) (node (lf 8929043885775664726162) (lf 6420241642551826022428) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130305886822541) (lf 1130534357884059662) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941613) (lf 140749299908616) (lf 1941613) (lf 1941613))) (node (node (lf 3825410071) (lf 783712101566103580) (lf 3825410071) (lf 3825410071)) (node (lf 101717107974297) (lf 8264952087519248678956) (lf 101717107974297) (lf 101717107974297)) (node (lf 134704470319301) (lf 1062939682415673380) (lf 134704470319301) (lf 134704470319301)) (node (lf 134705544077493) (lf 1153035863346249742) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10773348927598900822020) (lf 954862082686738484) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 516143) (lf 8265042163909842763828) (lf 516143) (lf 516143)) (node (lf 2056403) (lf 1130533261190987832) (lf 2056403) (lf 2056403)) (node (lf 3219847) (lf 1153022670682914852) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 90117) (lf 3350935) (lf 7674737337554715590692) (lf 90117)) (node (lf 15369412773) (lf 1144013272338382900) (lf 15369412773) (lf 15369412773)) (node (lf 17114341567) (lf 9371900851529957670964) (lf 17114341567) (lf 17114341567)) (node (lf 1810525) (lf 140749837656120) (lf 1810525) (lf 1810525))) (node (node (lf 1138699) (lf 3506491) (lf 1153030368606601272) (lf 1138699)) (node (lf 130304007577741) (lf 6420169582758764707864) (lf 130304007577741) (lf 130304007577741)) (node (lf 57730333745223) (lf 108862053597192) (lf 57730333745223) (lf 57730333745223)) (node (lf 8929278100447367282850) (lf 1130537662458789992) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 29139004497941) (lf 3457393) (lf 1099008059235991640) (lf 29139004497941)) (node (lf 64324987412517) (lf 7527046286976412385308) (lf 64324987412517) (lf 64324987412517)) (node (lf 8707854107422429315212) (lf 747682760227078164) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315497005) (lf 1062950674377408520) (lf 7315497005) (lf 7315497005))) (node (node (lf 1677893641) (lf 819740898585133084) (lf 1677893641) (lf 1677893641)) (node (lf 12416639129) (lf 7527136367765052981292) (lf 12416639129) (lf 12416639129)) (node (lf 1098999269653364932) (lf 1130537657895387172) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 13798732086116386390102) (lf 8707538824106122330132) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 1597575) (lf 3244303) (lf 7305793449980110340134) (lf 1597575)) (node (lf 100617059360903) (lf 900825483422752832) (lf 100617059360903) (lf 100617059360903)) (node (lf 1153027620231119024) (lf 9371909859828724056118) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 14832738461) (lf 1107993270875504708) (lf 14832738461) (lf 14832738461))) (node (node (lf 13758472331) (lf 3293511) (lf 7674737355146901635140) (lf 13758472331)) (node (lf 61026049810447) (lf 7895981166252251250712) (lf 61026049810447) (lf 61026049810447)) (node (lf 128107132035269) (lf 17181138952) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906676933) (lf 140754334629998) (lf 15906676933) (lf 15906676933))) (node (node (lf 86321931657349) (lf 3441021) (lf 86321931657349) (lf 86321931657349)) (node (lf 134702322458773) (lf 7379508363183486566428) (lf 134702322458773) (lf 134702322458773)) (node (lf 1071978771065159878) (lf 1071941933398343700) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 69826438291503) (lf 1107994367903711240) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 12349284500) (lf 1008892084880957468) (lf 12349284500) (lf 12349284500)) (node (lf 417835) (lf 9371909854331165917228) (lf 417835) (lf 417835)) (node (lf 135804116164807) (lf 1130531060959739942) (lf 135804116164807) (lf 135804116164807)) (node (lf 17249001717) (lf 7674584207470803320854) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 4630814725) (lf 3195173) (lf 8707691961886615994416) (lf 4630814725)) (node (lf 127555698213028) (lf 918844280247222339) (lf 127555698213028) (lf 127555698213028)) (node (lf 97926681115941660810297348) (lf 9371954901322555981888) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6510338137) (lf 1107994370387132486) (lf 6510338137) (lf 6510338137))) (node (node (lf 3154239499) (lf 3424599) (lf 140750642413636) (lf 3154239499)) (node (lf 8781505959233624260750) (lf 7822230218754297856024) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535388921925) (lf 85221547114508) (lf 44535388921925) (lf 44535388921925)) (node (lf 6912794663) (lf 828744798566531080) (lf 6912794663) (lf 6912794663))) (node (node (lf 1237015) (lf 783715955561054232) (lf 1237015) (lf 1237015)) (node (lf 65424633159703) (lf 9371810766343270563868) (lf 65424633159703) (lf 65424633159703)) (node (lf 1712329) (lf 936833944711200790) (lf 1712329) (lf 1712329)) (node (lf 7315726385) (lf 140753461166088) (lf 7315726385) (lf 7315726385))) (node (node (lf 778255) (lf 954870334929666092) (lf 778255) (lf 778255)) (node (lf 2056347) (lf 7822284274044454305838) (lf 2056347) (lf 2056347)) (node (lf 53332287348761) (lf 1130512369932877872) (lf 53332287348761) (lf 53332287348761)) (node (lf 2089211) (lf 7305739397988488773654) (lf 2089211) (lf 2089211)))) (node (node (node (lf 2617434119) (lf 3359023) (lf 1062946276331159600) (lf 2617434119)) (node (lf 24741897609229) (lf 1144026463994478659) (lf 24741897609229) (lf 24741897609229)) (node (lf 12027736542807803314182) (lf 85221546491912) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 843843) (lf 140754334384208) (lf 843843) (lf 843843))) (node (node (lf 114361021612172) (lf 3162467) (lf 9076861042636729712710) (lf 114361021612172)) (node (lf 1466419) (lf 8265042148516679974936) (lf 1466419) (lf 1466419)) (node (lf 114912724082885) (lf 882790748645785614) (lf 114912724082885) (lf 114912724082885)) (node (lf 1908965) (lf 91265370996744) (lf 1908965) (lf 1908965))) (node (node (lf 963853893275631750) (lf 963853888912908312) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1515577) (lf 6641611587432091074604) (lf 1515577) (lf 1515577)) (node (lf 51133264076869) (lf 1130504672546062372) (lf 51133264076869) (lf 51133264076869)) (node (lf 2007157) (lf 6124994650483552600078) (lf 2007157) (lf 2007157))) (node (node (lf 417827) (lf 1008901984982138926) (lf 417827) (lf 417827)) (node (lf 12685058221) (lf 9371909855430677545006) (lf 12685058221) (lf 12685058221)) (node (lf 1558297154291384394) (lf 140754334122032) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 9445881521099733975230) (lf 8707908120375079010326) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 155655) (lf 3514795) (lf 8560226089090658467876) (lf 155655)) (node (lf 8412526040113556504708) (lf 900827140072210486) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1581121) (lf 7379562420672666271798) (lf 1581121) (lf 1581121)) (node (lf 6510321693) (lf 936856485035114564) (lf 6510321693) (lf 6510321693))) (node (node (lf 9597722763) (lf 3408193) (lf 8781587028970692018232) (lf 9597722763)) (node (lf 8707709976289488486564) (lf 7379400274593406222360) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57729796874309) (lf 10402594824) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258181) (lf 1071986464089030764) (lf 7047258181) (lf 7047258181))) (node (node (lf 46732801187861) (lf 3342709) (lf 140753863868504) (lf 46732801187861)) (node (lf 64324987297813) (lf 9371720694350722990108) (lf 64324987297813) (lf 64324987297813)) (node (lf 16040730823) (lf 828747553519894548) (lf 16040730823) (lf 16040730823)) (node (lf 130307833233580) (lf 936856480001851400) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 48929945329673) (lf 900809546141335580) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115288703129) (lf 9371810775139363586092) (lf 106115288703129) (lf 106115288703129)) (node (lf 1098999269653250196) (lf 792724804284579878) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577880279) (lf 792714904183635988) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 1597587) (lf 3277079) (lf 891803991590617126) (lf 1597587)) (node (lf 12416508069) (lf 918839882200670272) (lf 12416508069) (lf 12416508069)) (node (lf 581699) (lf 7896107289032050409536) (lf 581699) (lf 581699)) (node (lf 8523620447) (lf 936857584546742342) (lf 8523620447) (lf 8523620447))) (node (node (lf 10537246853) (lf 3375437) (lf 9002902928456405270596) (lf 10537246853)) (node (lf 91276186993368266130636814) (lf 6715398552731947221016) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 127557309112518) (lf 1130484879725854732) (lf 127557309112518) (lf 127557309112518)) (node (lf 15369543845) (lf 140754334695542) (lf 15369543845) (lf 15369543845))) (node (node (lf 117108257235077) (lf 3359103) (lf 117108257235077) (lf 117108257235077)) (node (lf 9002839869819446395028) (lf 8264952078723155656732) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1071978771065127054) (lf 140747891441684) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 17114718439) (lf 1062963868517138440) (lf 17114718439) (lf 17114718439))) (node (node (lf 1286173) (lf 783720904101576748) (lf 1286173) (lf 1286173)) (node (lf 1548459) (lf 7379508373079091216430) (lf 1548459) (lf 1548459)) (node (lf 135804653068439) (lf 1130534359494672422) (lf 135804653068439) (lf 135804653068439)) (node (lf 17249001657) (lf 7305658333195195957270) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 11074183301) (lf 3326245) (lf 7305793455477668479024) (lf 11074183301)) (node (lf 3154485291) (lf 1008916278633300040) (lf 3154485291) (lf 3154485291)) (node (lf 117111747289221) (lf 7896161336625625464904) (lf 117111747289221) (lf 117111747289221)) (node (lf 141302345474257) (lf 114359611883600) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 1171595) (lf 3342681) (lf 1153051260133146692) (lf 1171595)) (node (lf 4362477615) (lf 7084369463003828371480) (lf 4362477615) (lf 4362477615)) (node (lf 59928551710733) (lf 1130533258238197772) (lf 59928551710733) (lf 59928551710733)) (node (lf 15638257831) (lf 82469277843464) (lf 15638257831) (lf 15638257831))) (node (node (lf 3691175955) (lf 819744752580083736) (lf 3691175955) (lf 3691175955)) (node (lf 101717107859607) (lf 8265042150715703230492) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101206729) (lf 1062934734277804054) (lf 15101206729) (lf 15101206729)) (node (lf 1657385143260479536) (lf 6493929530858903093260) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 794653) (lf 1008913530458210348) (lf 794653) (lf 794653)) (node (lf 4362575917) (lf 7822320302841473335342) (lf 4362575917) (lf 4362575917)) (node (lf 48933972287513) (lf 138000521166896) (lf 48933972287513) (lf 48933972287513)) (node (lf 208914994790460) (lf 8781478923887937257494) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 11208351879) (lf 3424565) (lf 1153049059767681072) (lf 11208351879)) (node (lf 59926672416781) (lf 1008922875703066708) (lf 59926672416781) (lf 59926672416781)) (node (lf 13490512007) (lf 85222217662472) (lf 13490512007) (lf 13490512007)) (node (lf 1925349) (lf 138004547862616) (lf 1925349) (lf 1925349))) (node (node (lf 1543675923) (lf 3309923) (lf 1044949469739286608) (lf 1543675923)) (node (lf 3691405331) (lf 8265060162915189489688) (lf 3691405331) (lf 3691405331)) (node (lf 130306155323589) (lf 936833944174329870) (lf 130306155323589) (lf 130306155323589)) (node (lf 13355938164705535279146) (lf 882802288551657480) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 963870385950048390) (lf 1008889885857701912) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35737953542169) (lf 7822203208151649861676) (lf 35737953542169) (lf 35737953542169)) (node (lf 64327672045637) (lf 1130512369127571492) (lf 64327672045637) (lf 64327672045637)) (node (lf 13724904574675183108148) (lf 7674584203072756809742) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1466531) (lf 819754099167117364) (lf 1466531) (lf 1466531)) (node (lf 4362592311) (lf 7379562419573154644020) (lf 4362592311) (lf 4362592311)) (node (lf 2056413) (lf 1130512370469748792) (lf 2056413) (lf 2056413)) (node (lf 17249067201) (lf 1153051257046138902) (lf 17249067201) (lf 17249067201))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227913) (lf 9076734923155465437220) (lf 77978150488493595035746308)) (node (lf 10847144907794593103878) (lf 954870335600754742) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 11806208975238779568176) (lf 9371810780636921724982) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 761933) (lf 1044942876092203076) (lf 761933) (lf 761933))) (node (node (lf 42334217674763) (lf 3178821) (lf 8707908139066776682552) (lf 42334217674763)) (node (lf 8707709976289488437388) (lf 8264843990133075312664) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57729259970569) (lf 129752774836232) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564549) (lf 1108015261108060268) (lf 7852564549) (lf 7852564549))) (node (node (lf 83418980840614172431630340) (lf 3277175) (lf 9076861061328427384936) (lf 83418980840614172431630340)) (node (lf 93091568025198314593222676) (lf 7379481341585722294300) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16040730767) (lf 936833944576983060) (lf 16040730767) (lf 16040730767)) (node (lf 130307430383788) (lf 1098986069003108360) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 5973155865) (lf 918820090991370268) (lf 5973155865) (lf 5973155865)) (node (lf 12416622745) (lf 9371846803936382615596) (lf 12416622745) (lf 12416622745)) (node (lf 65426915254295) (lf 1130511269750145062) (lf 65426915254295) (lf 65426915254295)) (node (lf 17114783927) (lf 882786896731209748) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1409359877) (lf 3522845) (lf 140748629147686) (lf 1409359877)) (node (lf 15637880999) (lf 963875879145463872) (lf 15637880999) (lf 15637880999)) (node (lf 1630403) (lf 7896125303430559924288) (lf 1630403) (lf 1630403)) (node (lf 1040479) (lf 1044943975603830854) (lf 1040479) (lf 1040479))) (node (node (lf 13758603405) (lf 3490125) (lf 8560226106682844512324) (lf 13758603405)) (node (lf 131403519221927) (lf 7822203197156533583896) (lf 131403519221927) (lf 131403519221927)) (node (lf 5167996939) (lf 1130494775330652172) (lf 5167996939) (lf 5167996939)) (node (lf 7986815079) (lf 675621309442588680) (lf 7986815079) (lf 7986815079))) (node (node (lf 117110136348821) (lf 3473791) (lf 117110136348821) (lf 117110136348821)) (node (lf 31339772796967) (lf 7822239228152575868956) (lf 31339772796967) (lf 31339772796967)) (node (lf 5436448841) (lf 1130494776001740822) (lf 5436448841) (lf 5436448841)) (node (lf 1144045712696983726) (lf 130849266401288) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 121506572181645) (lf 819749694678155308) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564843) (lf 8264952088618760306734) (lf 1564843) (lf 1564843)) (node (lf 1108007568553951382) (lf 1130538757541249062) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16443580601) (lf 6789194535126662774806) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 1105927) (lf 3260711) (lf 1153029268558086192) (lf 1105927)) (node (lf 7181033515) (lf 1144024269602144328) (lf 7181033515) (lf 7181033515)) (node (lf 8412634141899923931268) (lf 8265096220299510841420) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1153045214564942032) (lf 1062963871671484496) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 11745222795) (lf 3473755) (lf 8560226107782356140102) (lf 11745222795)) (node (lf 11879702701) (lf 7527136356769936703512) (lf 11879702701) (lf 11879702701)) (node (lf 59928820162573) (lf 1107970729880502284) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577781959) (lf 882795691481792520) (lf 16577781959) (lf 16577781959))) (node (node (lf 100615582834835) (lf 864780748853870616) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015642742935) (lf 8265060165114212745244) (lf 105015642742935) (lf 105015642742935)) (node (lf 16309199059) (lf 1130538756467507222) (lf 16309199059) (lf 16309199059)) (node (lf 7986913395) (lf 1153012773467504652) (lf 7986913395) (lf 7986913395))) (node (node (lf 4362313753) (lf 819750800632234030) (lf 4362313753) (lf 4362313753)) (node (lf 4094074909) (lf 7822338317239982850094) (lf 4094074909) (lf 4094074909)) (node (lf 12691760790363645214744) (lf 1130533260654116912) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 2089087) (lf 1153029266813255702) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13356032135) (lf 3178809) (lf 1153051258790969392) (lf 13356032135)) (node (lf 90673421238059478307651620) (lf 1144030866671910996) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1646665) (lf 91269867290632) (lf 1646665) (lf 1646665)) (node (lf 1925351) (lf 138005219033176) (lf 1925351) (lf 1925351))) (node (node (lf 14161191059) (lf 3260777) (lf 8781695128555888640080) (lf 14161191059)) (node (lf 16308936883) (lf 8265105198911463276568) (lf 16308936883) (lf 16308936883)) (node (lf 130306155323533) (lf 1130531059349127182) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040943819) (lf 1044931877552914440) (lf 16040943819) (lf 16040943819))) (node (node (lf 31337759301653) (lf 774704902311346204) (lf 31337759301653) (lf 31337759301653)) (node (lf 1405158271937314840) (lf 7379508371979579588652) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 102762974726248130400632852) (lf 137999715860516) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443547861) (lf 1153029266276384782) (lf 16443547861) (lf 16443547861))) (node (node (lf 10773132750418740527108) (lf 900827139937992756) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 4228309039) (lf 8265006135112823734324) (lf 4228309039) (lf 4228309039)) (node (lf 2056415) (lf 1044936279022436408) (lf 2056415) (lf 2056415)) (node (lf 3162371) (lf 6789194542823244169252) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1335429) (lf 3178765) (lf 1153051257985663012) (lf 1335429)) (node (lf 15503581351) (lf 1144014371850010678) (lf 15503581351) (lf 15503581351)) (node (lf 869299194305118384) (lf 8265060179407863906358) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15101305037) (lf 1071964473856475204) (lf 15101305037) (lf 15101305037))) (node (node (lf 9887797112474035109892) (lf 3342661) (lf 9076861034940148318264) (lf 9887797112474035109892)) (node (lf 61026184060967) (lf 7084324427007554584600) (lf 61026184060967) (lf 61026184060967)) (node (lf 57730333745161) (lf 134150821412872) (lf 57730333745161) (lf 57730333745161)) (node (lf 16443580645) (lf 1130537662861443182) (lf 16443580645) (lf 16443580645))) (node (node (lf 117108257235091) (lf 3219847) (lf 9076897092324469669996) (lf 117108257235091)) (node (lf 101716973625493) (lf 8264925057125391384604) (lf 101716973625493) (lf 101716973625493)) (node (lf 16040845511) (lf 1044920335634071572) (lf 16040845511) (lf 16040845511)) (node (lf 8523735143) (lf 108857557303304) (lf 8523735143) (lf 8523735143))) (node (node (lf 10268885140) (lf 963859940924637212) (lf 10268885140) (lf 10268885140)) (node (lf 1515673) (lf 9371864818334892130348) (lf 1515673) (lf 1515673)) (node (lf 103367511432038939215151174) (lf 1130517866820010022) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140204310421687) (lf 140747421188116) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 2483134469) (lf 3178785) (lf 1153055656166457382) (lf 2483134469)) (node (lf 15637881009) (lf 1008911876090257472) (lf 15637881009) (lf 15637881009)) (node (lf 46734412161093) (lf 8265096213702441074752) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827031) (lf 1071965573368102982) (lf 1827031) (lf 1827031))) (node (node (lf 112711552835717) (lf 3391829) (lf 1062957271447437380) (lf 112711552835717)) (node (lf 8781505959783715651750) (lf 6715425574329711493144) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 13758980235) (lf 882790748511567884) (lf 13758980235) (lf 13758980235)) (node (lf 7449927751) (lf 1062930883167813640) (lf 7449927751) (lf 7449927751))) (node (node (lf 7822230220957885309074) (lf 107214463729699) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 65424767508519) (lf 7527136358968959959068) (lf 65424767508519) (lf 65424767508519)) (node (lf 14027432137) (lf 882790749182656534) (lf 14027432137) (lf 14027432137)) (node (lf 7449944145) (lf 1062977062656868360) (lf 7449944145) (lf 7449944145))) (node (node (lf 990895282651873420) (lf 900814488306475052) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1466523) (lf 7896026214343152943150) (lf 1466523) (lf 1466523)) (node (lf 53332287348821) (lf 1130504673351368752) (lf 53332287348821) (lf 53332287348821)) (node (lf 140753999134904) (lf 8781442895090918227990) (lf 140753999134904) (lf 140753999134904)))) (node (node (node (lf 4764803079) (lf 3375405) (lf 8560226095687728234544) (lf 4764803079)) (node (lf 15772000427) (lf 963882483530252364) (lf 15772000427) (lf 15772000427)) (node (lf 56630687899719) (lf 9371954907919625748556) (lf 56630687899719) (lf 56630687899719)) (node (lf 942181) (lf 1098992668690514000) (lf 942181) (lf 942181))) (node (node (lf 14027202703) (lf 3375457) (lf 1098987168514900038) (lf 14027202703)) (node (lf 12953460909) (lf 9371810764144247308312) (lf 12953460909) (lf 12953460909)) (node (lf 100344827885064449117683724) (lf 738675560569667598) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1908841) (lf 1062939679260966920) (lf 1908841) (lf 1908841))) (node (node (lf 118209782161559) (lf 918817891968114712) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653869361651925142) (lf 9371900838335818137628) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8929188018558074372242) (lf 1130494776941264932) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443662547) (lf 140746884317196) (lf 16443662547) (lf 16443662547))) (node (node (lf 1297089473536032792) (lf 900827139535339566) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 499741) (lf 7896161322331974303790) (lf 499741) (lf 499741)) (node (lf 761939) (lf 1130537658700693552) (lf 761939) (lf 761939)) (node (lf 14093884494345342271550) (lf 8707800033984021921814) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 1188989884648439812) (lf 3326265) (lf 882806687940509752) (lf 1188989884648439812)) (node (lf 90673421238059478307602444) (lf 1144037461594194016) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 40136939708425) (lf 101165472088072) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990891) (lf 1130533264412213352) (lf 1990891) (lf 1990891))) (node (node (lf 1220629) (lf 3457387) (lf 1153051260938453072) (lf 1220629)) (node (lf 1482805) (lf 6641602571436743295004) (lf 1482805) (lf 1482805)) (node (lf 8707854109071898132676) (lf 1130537656418992142) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315742797) (lf 882806686598234120) (lf 7315742797) (lf 7315742797))) (node (node (lf 5972893719) (lf 878297595318222876) (lf 5972893719) (lf 5972893719)) (node (lf 12416639157) (lf 9371756731943835041836) (lf 12416639157) (lf 12416639157)) (node (lf 117112149942421) (lf 1130533259848810532) (lf 117112149942421) (lf 117112149942421)) (node (lf 1103514964915290292) (lf 140747018534926) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 12148121765) (lf 963869282075697204) (lf 12148121765) (lf 12148121765)) (node (lf 8523341871) (lf 9371846808334429126708) (lf 8523341871) (lf 8523341871)) (node (lf 1728667) (lf 1071957876786708536) (lf 1728667) (lf 1728667)) (node (lf 3227907) (lf 7305793448880598712356) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 155653) (lf 3416479) (lf 891802892078989348) (lf 155653)) (node (lf 15369281669) (lf 864791194952532022) (lf 15369281669) (lf 15369281669)) (node (lf 12819292335) (lf 8265105214304626065460) (lf 12819292335) (lf 12819292335)) (node (lf 6510321749) (lf 140754334187576) (lf 6510321749) (lf 6510321749))) (node (node (lf 1006739467) (lf 3522875) (lf 936849883469054008) (lf 1006739467)) (node (lf 130304812884133) (lf 6641530511643681980440) (lf 130304812884133) (lf 130304812884133)) (node (lf 48933166964745) (lf 138001997414408) (lf 48933166964745) (lf 48933166964745)) (node (lf 1876069) (lf 1108013062084804712) (lf 1876069) (lf 1876069))) (node (node (lf 46731190542357) (lf 3482023) (lf 1108015258624950360) (lf 46731190542357)) (node (lf 31339638464533) (lf 7822194192156302082076) (lf 31339638464533) (lf 31339638464533)) (node (lf 8707854109071898083468) (lf 1130494775867523092) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 130307900154029) (lf 1071957873766367240) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3825410069) (lf 864780749122306076) (lf 3825410069) (lf 3825410069)) (node (lf 1515703) (lf 7822284272944942678060) (lf 1515703) (lf 1515703)) (node (lf 990909030104334484) (lf 1130538757407031332) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 13798732086116386390070) (lf 7674584206371291693076) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 1204363) (lf 3326223) (lf 882796792335859750) (lf 1204363)) (node (lf 127005875364007) (lf 900827140743299136) (lf 127005875364007) (lf 127005875364007)) (node (lf 1153027620096901296) (lf 9371954895824997842998) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1008927826794610844) (lf 1130538759554515012) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 95118293049483) (lf 3342663) (lf 891820484265033796) (lf 95118293049483)) (node (lf 34637770711055) (lf 8264916047727113371672) (lf 34637770711055) (lf 34637770711055)) (node (lf 114362699792580) (lf 17181925384) (lf 114362699792580) (lf 114362699792580)) (node (lf 15906676901) (lf 1130538762775740532) (lf 15906676901) (lf 15906676901))) (node (node (lf 99516339658901) (lf 3473789) (lf 99516339658901) (lf 99516339658901)) (node (lf 6936804533563976614036) (lf 7527082315773431414812) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 999913480043151502) (lf 1130534358286712852) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 17114718443) (lf 140750776483848) (lf 17114718443) (lf 17114718443))) (node (node (lf 1286299) (lf 1008913529384468508) (lf 1286299) (lf 1286299)) (node (lf 1414164371881738282) (lf 9371954890327439704108) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 118211661586583) (lf 1062940781927301158) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577896681) (lf 8707601875600417259542) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 10000375941) (lf 3227941) (lf 9002839867066505691184) (lf 10000375941)) (node (lf 127555698294950) (lf 954873085252239432) (lf 127555698294950) (lf 127555698294950)) (node (lf 117111747322053) (lf 7822338331533634011208) (lf 117111747322053) (lf 117111747322053)) (node (lf 6510288977) (lf 1130538759688732742) (lf 6510288977) (lf 6510288977))) (node (node (lf 3154239495) (lf 3490135) (lf 8707908145663846449220) (lf 3154239495)) (node (lf 1450033) (lf 7896017195049270280216) (lf 1450033) (lf 1450033)) (node (lf 44535388921869) (lf 1044920335097200652) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040927463) (lf 882787994900283400) (lf 16040927463) (lf 16040927463))) (node (node (lf 3691192343) (lf 810737553325326360) (lf 3691192343) (lf 3691192343)) (node (lf 93694038668630720082395158) (lf 7527172387765978988572) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1843409) (lf 137998776336406) (lf 1843409) (lf 1843409)) (node (lf 7315529777) (lf 140753863868424) (lf 7315529777) (lf 7315529777))) (node (node (lf 1288081174635397134) (lf 963864884029186092) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 9224227824150015983770) (lf 7896071250339426730030) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 48934106505241) (lf 936845489918836784) (lf 48934106505241) (lf 48934106505241)) (node (lf 2056435) (lf 7674674279463350894614) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4764917767) (lf 3408175) (lf 140749300236336) (lf 4764917767)) (node (lf 59926403964965) (lf 1144026468625399884) (lf 59926403964965) (lf 59926403964965)) (node (lf 98531217821732469624815622) (lf 85221680726024) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 942187) (lf 127553751547992) (lf 942187) (lf 942187))) (node (node (lf 114361021612172) (lf 3195235) (lf 1153051260267364422) (lf 114361021612172)) (node (lf 3691421747) (lf 9371846792941266337816) (lf 3691421747) (lf 3691421747)) (node (lf 130305886871749) (lf 1130511268139532302) (lf 130305886871749) (lf 130305886871749)) (node (lf 1908937) (lf 1062940778772611080) (lf 1908937) (lf 1908937))) (node (node (lf 963870386017198226) (lf 963877532842246168) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 35737953558581) (lf 7084333445201925619756) (lf 35737953558581) (lf 35737953558581)) (node (lf 64327403610181) (lf 882795697320525860) (lf 64327403610181) (lf 64327403610181)) (node (lf 7852679221) (lf 6493929531958414721038) (lf 7852679221) (lf 7852679221))) (node (node (lf 1351843) (lf 1008901980485607470) (lf 1351843) (lf 1351843)) (node (lf 12685058205) (lf 9371954891426951331886) (lf 12685058205) (lf 12685058205)) (node (lf 1827037) (lf 882806692436803640) (lf 1827037) (lf 1827037)) (node (lf 9445881521099197104318) (lf 1153049058022850582) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 548871) (lf 3547567) (lf 8707800041680603316260) (lf 548871)) (node (lf 1368103) (lf 918834390481076278) (lf 1368103) (lf 1368103)) (node (lf 35738222010417) (lf 7527136373262611120182) (lf 35738222010417) (lf 35738222010417)) (node (lf 6241820749) (lf 1130517868833275972) (lf 6241820749) (lf 6241820749))) (node (node (lf 11476787339) (lf 3473729) (lf 1153035866164822072) (lf 11476787339)) (node (lf 8707655931444491223180) (lf 7526974227183351070744) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535120437257) (lf 16845045768) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047258149) (lf 1130534364192292972) (lf 7047258149) (lf 7047258149))) (node (node (lf 46732801122309) (lf 3162487) (lf 140753998102616) (lf 46732801122309)) (node (lf 93091568025198314593337380) (lf 6641611578635998052380) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14027382927) (lf 1130504671472320532) (lf 14027382927) (lf 14027382927)) (node (lf 1067481769849749676) (lf 107758045659144) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 48932092846101) (lf 900805692213452828) (lf 48932092846101) (lf 48932092846101)) (node (lf 12953526453) (lf 7527172396562072010796) (lf 12953526453) (lf 12953526453)) (node (lf 1761367) (lf 1130500274633703462) (lf 1761367) (lf 1761367)) (node (lf 16577880247) (lf 8707655917696434176020) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 7158066364012550996100) (lf 3326231) (lf 1153030367398641702) (lf 7158066364012550996100)) (node (lf 15637733541) (lf 954868685058244672) (lf 15637733541) (lf 15637733541)) (node (lf 614467) (lf 8265042170506912530496) (lf 614467) (lf 614467)) (node (lf 794719) (lf 1130517868967493702) (lf 794719) (lf 794719))) (node (node (lf 11610988677) (lf 3391821) (lf 9076689904751377694788) (lf 11610988677)) (node (lf 91277957943850287122169894) (lf 7084333434206809341976) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 127557309112516) (lf 698140415009931276) (lf 127557309112516) (lf 127557309112516)) (node (lf 9003074085041038983332) (lf 76971719622664) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 117110136316053) (lf 3383707) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002857884217955877012) (lf 9371756723147742019612) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1071978770662473870) (lf 140754333892628) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 140203773452463) (lf 140751447654408) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1946329101) (lf 878297596391964716) (lf 1946329101) (lf 1946329101)) (node (lf 1548443) (lf 7527082325669036064814) (lf 1548443) (lf 1548443)) (node (lf 135804116066455) (lf 1098969578946330662) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577798329) (lf 8707610882799672016918) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 13221666949) (lf 3162407) (lf 7674728336952530599984) (lf 13221666949)) (node (lf 3020251147) (lf 1008916274136809539) (lf 3020251147) (lf 3020251147)) (node (lf 125907840311429) (lf 8265096218100487585864) (lf 125907840311429) (lf 125907840311429)) (node (lf 1153045214564942032) (lf 138002668650576) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 11745222791) (lf 3359067) (lf 1153052359644790852) (lf 11745222791)) (node (lf 4362477613) (lf 7527091320773662916632) (lf 4362477613) (lf 4362477613)) (node (lf 59928820162629) (lf 1071941932861472780) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577847527) (lf 1062931982679457800) (lf 16577847527) (lf 16577847527))) (node (node (lf 5838659591) (lf 819738699561877528) (lf 5838659591) (lf 5838659591)) (node (lf 135802102669479) (lf 9371846795140289593372) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728595) (lf 1130533258909286422) (lf 1728595) (lf 1728595)) (node (lf 1657385143260282928) (lf 1153003977374351372) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 532505) (lf 1144008874291871788) (lf 532505) (lf 532505)) (node (lf 4362575901) (lf 7896107279136445759534) (lf 4362575901) (lf 4362575901)) (node (lf 53332287234073) (lf 1044931880975925296) (lf 53332287234073) (lf 53332287234073)) (node (lf 208914994659388) (lf 1153022669743390742) (lf 208914994659388) (lf 208914994659388)))) (node (node (node (lf 13355835527) (lf 3359031) (lf 8781713125362212110384) (lf 13355835527)) (node (lf 33538124849165) (lf 1008922871206674499) (lf 33538124849165) (lf 33538124849165)) (node (lf 15503909063) (lf 137998775795720) (lf 15503909063) (lf 15503909063)) (node (lf 1990885) (lf 130852286480472) (lf 1990885) (lf 1990885))) (node (node (lf 5570207763) (lf 3342691) (lf 1062963868517204048) (lf 5570207763)) (node (lf 7717969971) (lf 9371864807339775852568) (lf 7717969971) (lf 7717969971)) (node (lf 114912724033677) (lf 85221681332238) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040960235) (lf 891809487940616200) (lf 16040960235) (lf 16040960235))) (node (node (lf 1253401) (lf 1144003925751349272) (lf 1253401) (lf 1253401)) (node (lf 1405158271937331252) (lf 7895990184446622285868) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 64327135043605) (lf 936838892849070116) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662549) (lf 1153011674090078222) (lf 16443662549) (lf 16443662549))) (node (node (lf 1351717) (lf 864790088998453300) (lf 1351717) (lf 1351717)) (node (lf 4362592303) (lf 7527136372163099492404) (lf 4362592303) (lf 4362592303)) (node (lf 1810587) (lf 1130517868027969592) (lf 1810587) (lf 1810587)) (node (lf 141304358772929) (lf 1153052356557783062) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 1106053) (lf 3260681) (lf 1153035864822644772) (lf 1106053)) (node (lf 10847144912192639614982) (lf 1008906383028650038) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 141300197744825) (lf 7896107283534492270646) (lf 141300197744825) (lf 141300197744825)) (node (lf 6241755165) (lf 1130531062973005892) (lf 6241755165) (lf 6241755165))) (node (node (lf 42334217674757) (lf 3195205) (lf 8781695115361749106744) (lf 42334217674757)) (node (lf 1433647) (lf 9371648634557661675544) (lf 1433647) (lf 1433647)) (node (lf 57730333810761) (lf 138004547862536) (lf 57730333810761) (lf 57730333810761)) (node (lf 7852564517) (lf 1130538762238869612) (lf 7852564517) (lf 7852564517))) (node (node (lf 83418980840616371656237060) (lf 3342711) (lf 1153051262549065832) (lf 83418980840616371656237060)) (node (lf 101716973740197) (lf 7527055294175667142684) (lf 101716973740197) (lf 101716973740197)) (node (lf 16040681671) (lf 1130517865612050452) (lf 16040681671) (lf 16040681671)) (node (lf 1957999) (lf 1107993268392067080) (lf 1957999) (lf 1957999))) (node (node (lf 48932092846089) (lf 918841536836894748) (lf 48932092846089) (lf 48932092846089)) (node (lf 12953526425) (lf 7822338316140471222316) (lf 12953526425) (lf 12953526425)) (node (lf 65426781003799) (lf 891803996086911014) (lf 65426781003799) (lf 65426781003799)) (node (lf 16577781975) (lf 891794095985967124) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 2483101701) (lf 3359007) (lf 9003074048749571244070) (lf 2483101701)) (node (lf 12416589989) (lf 963877535526600768) (lf 12416589989) (lf 12416589989)) (node (lf 1663171) (lf 8265060184905422045248) (lf 1663171) (lf 1663171)) (node (lf 15101321431) (lf 1130531063107223622) (lf 15101321431) (lf 15101321431))) (node (node (lf 13758734477) (lf 3178833) (lf 8707800059272789360708) (lf 13758734477)) (node (lf 105015105872015) (lf 7895990173451506008088) (lf 105015105872015) (lf 105015105872015)) (node (lf 12175328511995280900106) (lf 792718755963994124) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 7047274567) (lf 792714901499052040) (lf 7047274567) (lf 7047274567))) (node (node (lf 117110136283269) (lf 3506559) (lf 117110136283269) (lf 117110136283269)) (node (lf 31339772796951) (lf 8264961085922410414108) (lf 31339772796951) (lf 31339772796951)) (node (lf 6510223437) (lf 792718756635082774) (lf 6510223437) (lf 6510223437)) (node (lf 7449976937) (lf 134148203937800) (lf 7449976937) (lf 7449976937))) (node (node (lf 846763051944411276) (lf 864785697394393132) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564827) (lf 9371756733043346669614) (lf 1564827) (lf 1564827)) (node (lf 1108003719927611542) (lf 140748629696550) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17248886969) (lf 792716003695263766) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 1006706695) (lf 3309863) (lf 891809489148756016) (lf 1006706695)) (node (lf 90068884478223274941366282) (lf 954875276826345539) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8412670170696942895236) (lf 9371900864724097204300) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 140752589668560) (lf 1130533262801600592) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 11745222791) (lf 3490139) (lf 1153035867104346182) (lf 11745222791)) (node (lf 12953460911) (lf 7822284261949826400280) (lf 12953460911) (lf 12953460911)) (node (lf 59928551661581) (lf 140747891376140) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577781927) (lf 891802890870751240) (lf 16577781927) (lf 16577781927))) (node (node (lf 118207768879251) (lf 864774695835664408) (lf 118207768879251) (lf 118207768879251)) (node (lf 135801968320663) (lf 9371864809538799108124) (lf 135801968320663) (lf 135801968320663)) (node (lf 14295916691) (lf 140747891458070) (lf 14295916691) (lf 14295916691)) (node (lf 7852679219) (lf 1153022669072302092) (lf 7852679219) (lf 7852679219))) (node (node (lf 6509797401) (lf 864786796906020910) (lf 6509797401) (lf 6509797401)) (node (lf 499765) (lf 7896125293534955274286) (lf 499765) (lf 499765)) (node (lf 12691792317210438467608) (lf 1071953478740197424) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1720444884563640382) (lf 891795195497594902) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 40133852209159) (lf 3211577) (lf 9003083061446384140336) (lf 40133852209159)) (node (lf 90673421184014633310388236) (lf 1008923970718318659) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 44535120453701) (lf 137999849668616) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990887) (lf 17181139032) (lf 1990887) (lf 1990887))) (node (node (lf 12013723795) (lf 3309929) (lf 8781713142954398154832) (lf 12013723795)) (node (lf 12282388627) (lf 9371909843336049639448) (lf 12282388627) (lf 12282388627)) (node (lf 130306960629957) (lf 1062934733740933134) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943787) (lf 1062946276330831880) (lf 16040943787) (lf 16040943787))) (node (node (lf 48929945346069) (lf 878296495806578716) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115288719541) (lf 7527082324569524437036) (lf 106115288719541) (lf 106115288719541)) (node (lf 102762974726246480931749908) (lf 1044925283906158628) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16443547829) (lf 891790797451083790) (lf 16443547829) (lf 16443547829))) (node (node (lf 10773348927599370608674) (lf 918833285130903604) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 516151) (lf 7527172400960118521908) (lf 516151) (lf 516151)) (node (lf 1826971) (lf 1130531062167699512) (lf 1826971) (lf 1826971)) (node (lf 3187075) (lf 7674638258362913259556) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597573) (lf 3195149) (lf 9076897052742051069988) (lf 1597573)) (node (lf 12282290311) (lf 1144014369366499382) (lf 12282290311) (lf 12282290311)) (node (lf 9445602264933595545776) (lf 9371864823832450269238) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15101304989) (lf 1130534361507938372) (lf 15101304989) (lf 15101304989))) (node (node (lf 9887797121270128132100) (lf 3162439) (lf 1153051259327840312) (lf 9887797121270128132100)) (node (lf 61026184060943) (lf 7379472332187444281368) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912455614661) (lf 138005084798984) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638241477) (lf 1108016360619688046) (lf 15638241477) (lf 15638241477))) (node (node (lf 99516339626131) (lf 3375485) (lf 1153055660864077932) (lf 99516339626131)) (node (lf 134702591025317) (lf 9371729701549977747484) (lf 134702591025317) (lf 134702591025317)) (node (lf 14966907023) (lf 1130531059751780372) (lf 14966907023) (lf 14966907023)) (node (lf 7449927727) (lf 1044943972181000200) (lf 7449927727) (lf 7449927727))) (node (node (lf 101165338640532) (lf 963856087936163868) (lf 101165338640532) (lf 101165338640532)) (node (lf 499763) (lf 8265096202707324796972) (lf 499763) (lf 499763)) (node (lf 103366625961301253300994070) (lf 91269867700262) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140204310323383) (lf 9076861015148939018260) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 4630618117) (lf 3211553) (lf 7231952435987167510576) (lf 4630618117)) (node (lf 101166882275492) (lf 1008913531800387648) (lf 101166882275492) (lf 101166882275492)) (node (lf 55530505183301) (lf 9371900858127027437632) (lf 55530505183301) (lf 55530505183301)) (node (lf 17114587351) (lf 1130534361642156102) (lf 17114587351) (lf 17114587351))) (node (node (lf 112711552966797) (lf 3424597) (lf 1071964470836396100) (lf 112711552966797)) (node (lf 8781442908838841073806) (lf 7084360455804573614104) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1925323) (lf 891797947766325260) (lf 1925323) (lf 1925323)) (node (lf 7449927719) (lf 140747420631048) (lf 7449927719) (lf 7449927719))) (node (node (lf 7822230218758660702340) (lf 734172511369134104) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 65424767508503) (lf 7822284264148849655836) (lf 65424767508503) (lf 65424767508503)) (node (lf 15101206733) (lf 1130511268676403222) (lf 15101206733) (lf 15101206733)) (node (lf 7449944113) (lf 1099008059235991560) (lf 7449944113) (lf 7449944113))) (node (node (lf 8117414155484147122316) (lf 918828892922937388) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 2056371) (lf 8264961095818015064110) (lf 2056371) (lf 2056371)) (node (lf 48934106603593) (lf 882802294390292528) (lf 48934106603593) (lf 48934106603593)) (node (lf 135256306679992) (lf 9002803823975835500566) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 1543626759) (lf 3391789) (lf 8707800048277673082928) (lf 1543626759)) (node (lf 11745452171) (lf 1008918477656555596) (lf 11745452171) (lf 11745452171)) (node (lf 47833655336967) (lf 8265105231896812109908) (lf 47833655336967) (lf 47833655336967)) (node (lf 827459) (lf 1130537660848177232) (lf 827459) (lf 827459))) (node (node (lf 14027202701) (lf 3408225) (lf 1107994367903858758) (lf 14027202701)) (node (lf 1450157) (lf 7527172385566955733016) (lf 1450157) (lf 1450157)) (node (lf 100344827939109294114947084) (lf 1130493675953225742) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1621353597059760200) (lf 140748494503944) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 118209782145171) (lf 954852741401444376) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076626847213796245654) (lf 8265105201110486532124) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1744981) (lf 792723704772952100) (lf 1744981) (lf 1744981)) (node (lf 16577880275) (lf 9076861010750892507148) (lf 16577880275) (lf 16577880275))) (node (node (lf 303139) (lf 918829992434565166) (lf 303139) (lf 303139)) (node (lf 12953559221) (lf 8265096203806836424750) (lf 12953559221) (lf 12953559221)) (node (lf 761931) (lf 1107982275759226928) (lf 761931) (lf 761931)) (node (lf 141304358953199) (lf 1153035863883120662) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 9740205143286557491204) (lf 3359035) (lf 8707746009480191049784) (lf 9740205143286557491204)) (node (lf 130303739125925) (lf 1144037459110920259) (lf 130303739125925) (lf 130303739125925)) (node (lf 48933703852103) (lf 138001057775624) (lf 48933703852103) (lf 48933703852103)) (node (lf 1925315) (lf 1071984265065775208) (lf 1925315) (lf 1925315))) (node (node (lf 29139004465171) (lf 3285391) (lf 1153052360450097232) (lf 29139004465171)) (node (lf 31339638579237) (lf 6715389547731715719196) (lf 31339638579237) (lf 31339638579237)) (node (lf 8117504253868195217548) (lf 140747891392526) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 893005) (lf 891813885987192840) (lf 893005) (lf 893005))) (node (node (lf 31337759301641) (lf 810737553593761820) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953526455) (lf 7084369473998944649260) (lf 12953526455) (lf 12953526455)) (node (lf 134705007206597) (lf 1071946881670430756) (lf 134705007206597) (lf 134705007206597)) (node (lf 2023543) (lf 9076861011850404134926) (lf 2023543) (lf 2023543))) (node (node (lf 11611185285) (lf 1008905283517022260) (lf 11611185285) (lf 11611185285)) (node (lf 1040447) (lf 7822338320538517733428) (lf 1040447) (lf 1040447)) (node (lf 2056395) (lf 1130534360702631992) (lf 2056395) (lf 2056395)) (node (lf 3260675) (lf 7674728330355460833316) (lf 3260675) (lf 3260675)))))) (node (node (node (node (node (lf 548869) (lf 3449251) (lf 1153030367264423972) (lf 548869)) (node (lf 99517413499013) (lf 864791188510081078) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114325175) (lf 9371909858729212428340) (lf 17114325175) (lf 17114325175)) (node (lf 6510321741) (lf 891820488761327684) (lf 6510321741) (lf 6510321741))) (node (node (lf 5033271307) (lf 3350935) (lf 8560226100085774745656) (lf 5033271307)) (node (lf 130303739076749) (lf 6715317487938654404632) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729259986953) (lf 114359611817992) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315726437) (lf 1130538761970434152) (lf 7315726437) (lf 7315726437))) (node (node (lf 46732801155093) (lf 3195253) (lf 140753326932056) (lf 46732801155093)) (node (lf 64325255864357) (lf 7895981168451274506268) (lf 64325255864357) (lf 64325255864357)) (node (lf 16040730827) (lf 792718756500865044) (lf 16040730827) (lf 16040730827)) (node (lf 130307497500845) (lf 140749836845064) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5972893717) (lf 864776894858919964) (lf 5972893717) (lf 5972893717)) (node (lf 12416639129) (lf 7896071249239915102252) (lf 12416639129) (lf 12416639129)) (node (lf 1098999269653364884) (lf 140748495478820) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 13798700558169410289718) (lf 1153012774004375572) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 1335435) (lf 3195157) (lf 8707745999584586399782) (lf 1335435)) (node (lf 8486322024707295297670) (lf 918839882200645667) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1597507) (lf 7527172407557188288576) (lf 1597507) (lf 1597507)) (node (lf 1826911) (lf 140750642962500) (lf 1826911) (lf 1826911))) (node (node (lf 112710479093899) (lf 3244363) (lf 8560181070686570725444) (lf 112710479093899)) (node (lf 61027123585063) (lf 9371720692151699734552) (lf 61027123585063) (lf 61027123585063)) (node (lf 1044949476249747652) (lf 698136016963354636) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16443547845) (lf 140753864188020) (lf 16443547845) (lf 16443547845))) (node (node (lf 117108525703317) (lf 3506557) (lf 117108525703317) (lf 117108525703317)) (node (lf 9002857885867424759972) (lf 7822230220953321111580) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1071971074081079438) (lf 1098963531162615828) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 140203773485231) (lf 114355115524104) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1269907) (lf 1144003926019784732) (lf 1269907) (lf 1269907)) (node (lf 1564861) (lf 6715425586424339398702) (lf 1564861) (lf 1564861)) (node (lf 135804653068487) (lf 1130533259983028262) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577896633) (lf 1153011674626949142) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 11074117765) (lf 3260709) (lf 9076626843361478115376) (lf 11074117765)) (node (lf 127555698294948) (lf 963880277192015939) (lf 127555698294948) (lf 127555698294948)) (node (lf 112713432342661) (lf 8265060189303468556360) (lf 112713432342661) (lf 112713432342661)) (node (lf 12986944728738600517712) (lf 140750777180230) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1215997189164187654) (lf 3178841) (lf 9003074065242245660740) (lf 1215997189164187654)) (node (lf 35737416622125) (lf 8264952076524132401176) (lf 35737416622125) (lf 35737416622125)) (node (lf 59928551710789) (lf 1130531059214909452) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577798375) (lf 891795194289242120) (lf 16577798375) (lf 16577798375))) (node (node (lf 5838675991) (lf 810731500307120152) (lf 5838675991) (lf 5838675991)) (node (lf 93696104730989123407855638) (lf 7822320292945868685340) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14027432137) (lf 1044920335768289302) (lf 14027432137) (lf 14027432137)) (node (lf 7047094321) (lf 1152999579327774732) (lf 7047094321) (lf 7047094321))) (node (node (lf 237593) (lf 1008900885470511148) (lf 237593) (lf 237593)) (node (lf 1548349) (lf 8265006131814288850990) (lf 1548349) (lf 1548349)) (node (lf 53332287332425) (lf 1130517867491098672) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056427) (lf 828744800714293270) (lf 2056427) (lf 2056427)))) (node (node (node (lf 4765048839) (lf 3457327) (lf 8707908134668730171440) (lf 4765048839)) (node (lf 26941055082509) (lf 963886874261880899) (lf 26941055082509) (lf 26941055082509)) (node (lf 12027736550504384708614) (lf 137998238859272) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 106994141370981130044981282) (lf 138004279394392) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13960085646) (lf 3228003) (lf 1153052359779008582) (lf 13960085646)) (node (lf 3557187603) (lf 7822338305145354944536) (lf 3557187603) (lf 3557187603)) (node (lf 112713566560397) (lf 891797947900542990) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449976939) (lf 140748628738056) (lf 7449976939) (lf 7449976939))) (node (node (lf 7896026202252887867526) (lf 1008889885857439768) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 31339772813337) (lf 7379481350381815316524) (lf 31339772813337) (lf 31339772813337)) (node (lf 48933972254741) (lf 1130511269615927332) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852564533) (lf 8781325797102559870990) (lf 7852564533) (lf 7852564533))) (node (node (lf 1368227) (lf 1008913530592428078) (lf 1368227) (lf 1368227)) (node (lf 12684992669) (lf 7379517383576880857140) (lf 12684992669) (lf 12684992669)) (node (lf 1810643) (lf 1130511270958104632) (lf 1810643) (lf 1810643)) (node (lf 9408965512754617893054) (lf 9003074039953478221846) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 155659) (lf 3178761) (lf 8781587017975575740452) (lf 155659)) (node (lf 56628540203047) (lf 918834384642531382) (lf 56628540203047) (lf 56628540203047)) (node (lf 4362575929) (lf 7822284278442500816950) (lf 4362575929) (lf 4362575929)) (node (lf 761941) (lf 107762542116932) (lf 761941) (lf 761941))) (node (node (lf 7453250302387237781643) (lf 3522881) (lf 1062950674377670712) (lf 7453250302387237781643)) (node (lf 8707709976289488486540) (lf 7822122132363240767512) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57730333745221) (lf 127553751547912) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315693637) (lf 1099008061853302892) (lf 7315693637) (lf 7315693637))) (node (node (lf 83417800140907063963435012) (lf 3211639) (lf 8781713156148537688168) (lf 83417800140907063963435012)) (node (lf 93091568025198314593337364) (lf 6715398554930970476572) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16040845521) (lf 882790749048438804) (lf 16040845521) (lf 16040845521)) (node (lf 130307833036972) (lf 1044942872669356040) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 3825410057) (lf 900827138327379996) (lf 3825410057) (lf 3825410057)) (node (lf 12416622745) (lf 7822320301741961707564) (lf 12416622745) (lf 12416622745)) (node (lf 65426915254343) (lf 1130504672680280102) (lf 65426915254343) (lf 65426915254343)) (node (lf 17114783975) (lf 828743701202665492) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1089541) (lf 3391773) (lf 1153035864956862502) (lf 1089541)) (node (lf 12416589991) (lf 954868679756505152) (lf 12416589991) (lf 12416589991)) (node (lf 680003) (lf 9371846814931498893376) (lf 680003) (lf 680003)) (node (lf 8523604055) (lf 108862053744710) (lf 8523604055) (lf 8523604055))) (node (node (lf 13758472325) (lf 3440973) (lf 1153030369411907652) (lf 13758472325)) (node (lf 91277957943850287122169870) (lf 7379481339386699038744) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1663051) (lf 738675560435449868) (lf 1663051) (lf 1663051)) (node (lf 1892455) (lf 140746883694600) (lf 1892455) (lf 1892455))) (node (node (lf 99516339626117) (lf 3408255) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002857885867424645268) (lf 7084369465202851627036) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1712209) (lf 738675561106538518) (lf 1712209) (lf 1712209)) (node (lf 16040911023) (lf 127550328864776) (lf 16040911023) (lf 16040911023))) (node (node (lf 33537050976269) (lf 810742501865848876) (lf 33537050976269) (lf 33537050976269)) (node (lf 2056381) (lf 7822230230848925761582) (lf 2056381) (lf 2056381)) (node (lf 1108007568553951430) (lf 1130537658029604902) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17248985321) (lf 8781397859094644441110) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 13221798021) (lf 3211559) (lf 882802289893998640) (lf 13221798021)) (node (lf 7181017131) (lf 1008916280780783688) (lf 7181017131) (lf 7181017131)) (node (lf 8412670172896167502018) (lf 9371900862525073948744) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 123709958095056) (lf 1044949473161969744) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 1171591) (lf 3391835) (lf 1153055658179723332) (lf 1171591)) (node (lf 11879702701) (lf 8264961083723387158552) (lf 11879702701) (lf 11879702701)) (node (lf 44535388872717) (lf 1130534357749841932) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911047) (lf 1071939182068416520) (lf 16040911047) (lf 16040911047))) (node (node (lf 5838921751) (lf 878301993096364056) (lf 5838921751) (lf 5838921751)) (node (lf 135802102669463) (lf 7822338307344378200092) (lf 135802102669463) (lf 135802102669463)) (node (lf 5839167571) (lf 1130534358420930582) (lf 5839167571) (lf 5839167571)) (node (lf 1657385142991847472) (lf 7674584201973245181964) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 794649) (lf 1144008871808360492) (lf 794649) (lf 794649)) (node (lf 532541) (lf 8265042160611307880494) (lf 532541) (lf 532541)) (node (lf 103971162662587912732344344) (lf 1130531061630828592) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 208914457788476) (lf 882787996242837526) (lf 208914457788476) (lf 208914457788476)))) (node (node (node (lf 11208417415) (lf 3408183) (lf 9003074054247129382960) (lf 11208417415)) (node (lf 59926403915789) (lf 1008922877850550356) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430036103) (lf 90170355646472) (lf 14430036103) (lf 14430036103)) (node (lf 1876163) (lf 138004682096728) (lf 1876163) (lf 1876163))) (node (node (lf 10134659219) (lf 3178857) (lf 140751447720016) (lf 10134659219)) (node (lf 12282405043) (lf 8265096191712208519192) (lf 12282405043) (lf 12282405043)) (node (lf 130306960662733) (lf 137998239465486) (lf 130306960662733) (lf 130306960662733)) (node (lf 15906726091) (lf 936845484885409800) (lf 15906726091) (lf 15906726091))) (node (node (lf 1677910037) (lf 1143997876692082712) (lf 1677910037) (lf 1677910037)) (node (lf 1405154423445291032) (lf 8264925065921484406828) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 102762974726248130400632900) (lf 1130517866685792292) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443662517) (lf 1153012773601722382) (lf 16443662517) (lf 16443662517))) (node (node (lf 29140078338053) (lf 878307492533633076) (lf 29140078338053) (lf 29140078338053)) (node (lf 532543) (lf 7822284277342989189172) (lf 532543) (lf 532543)) (node (lf 1827027) (lf 101165472350264) (lf 1827027) (lf 1827027)) (node (lf 17248821441) (lf 7674593222366639472676) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 1138821) (lf 3293449) (lf 140748494929956) (lf 1138821)) (node (lf 12282355879) (lf 1008906378532118582) (lf 12282355879) (lf 12282355879)) (node (lf 141300197728441) (lf 8265042165009354391606) (lf 141300197728441) (lf 141300197728441)) (node (lf 761885) (lf 1062957274601717828) (lf 761885) (lf 761885))) (node (node (lf 42334217805837) (lf 3227973) (lf 8781713129760258621496) (lf 42334217805837)) (node (lf 26941189349391) (lf 6420241640352802766872) (lf 26941189349391) (lf 26941189349391)) (node (lf 48933703852041) (lf 130852286480392) (lf 48933703852041) (lf 48933703852041)) (node (lf 6778560549) (lf 140754334613612) (lf 6778560549) (lf 6778560549))) (node (node (lf 86321931657363) (lf 3449251) (lf 9076870070726705397868) (lf 86321931657363)) (node (lf 99517816152213) (lf 7822203199355556839452) (lf 99517816152213) (lf 99517816152213)) (node (lf 13624729743) (lf 85222083985428) (lf 13624729743) (lf 13624729743)) (node (lf 8523735147) (lf 140750642249736) (lf 8523735147) (lf 8523735147))) (node (node (lf 101715094462613) (lf 954852741669879836) (lf 101715094462613) (lf 101715094462613)) (node (lf 1581241) (lf 7896125292435443646508) (lf 1581241) (lf 1581241)) (node (lf 65427317907527) (lf 1130512369261789222) (lf 65427317907527) (lf 65427317907527)) (node (lf 16577781943) (lf 1153030366190682132) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 4630585349) (lf 3408159) (lf 9076861025044543668262) (lf 4630585349)) (node (lf 15637815461) (lf 1008911876090232867) (lf 15637815461) (lf 15637815461)) (node (lf 1728707) (lf 9371864829330008408128) (lf 1728707) (lf 1728707)) (node (lf 1843423) (lf 1062958374113345606) (lf 1843423) (lf 1843423))) (node (node (lf 95118293049477) (lf 3244369) (lf 1153035866970128452) (lf 95118293049477)) (node (lf 131403384938639) (lf 8264925054926368129048) (lf 131403384938639) (lf 131403384938639)) (node (lf 1679563) (lf 828747552983023628) (lf 1679563) (lf 1679563)) (node (lf 7047274535) (lf 828743699054886920) (lf 7047274535) (lf 7047274535))) (node (node (lf 6641530511650192507012) (lf 3539327) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 65424767508531) (lf 9371765730346996776988) (lf 65424767508531) (lf 65424767508531)) (node (lf 6510223433) (lf 1130500273559961622) (lf 6510223433) (lf 6510223433)) (node (lf 7449976913) (lf 135247849783304) (lf 7449976913) (lf 7449976913))) (node (node (lf 990878240020267148) (lf 864785690951942188) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 2056383) (lf 7379517380278345973806) (lf 2056383) (lf 2056383)) (node (lf 1108007568553853078) (lf 140754334040102) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 140753999134952) (lf 8560081966206000955414) (lf 140753999134952) (lf 140753999134952)))) (node (node (node (lf 1543577607) (lf 3326247) (lf 1153030368069730352) (lf 1543577607)) (node (lf 11745468587) (lf 954875284275494988) (lf 11745468587) (lf 11745468587)) (node (lf 8412670172895966150788) (lf 8265105227498765598796) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 140752589652176) (lf 1071971070926241872) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 11879440525) (lf 3539291) (lf 1044943972181147718) (lf 11879440525)) (node (lf 1450159) (lf 7896071238244798824472) (lf 1450159) (lf 1450159)) (node (lf 100344827939109294114947140) (lf 140754333827084) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15503777959) (lf 936838887815544840) (lf 15503777959) (lf 15503777959))) (node (node (lf 100615582834823) (lf 878307490654584856) (lf 100615582834823) (lf 100615582834823)) (node (lf 7010591510958326464662) (lf 7896161312436369653788) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16309215443) (lf 140754333909014) (lf 16309215443) (lf 16309215443)) (node (lf 7986896947) (lf 882782498684698636) (lf 7986896947) (lf 7986896947))) (node (node (lf 6510092317) (lf 864786790463569966) (lf 6510092317) (lf 6510092317)) (node (lf 4094009373) (lf 8265060175009817395246) (lf 4094009373) (lf 4094009373)) (node (lf 12691792317210304249880) (lf 1130534360165761072) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 1720444884563509310) (lf 1153030366324899862) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 1188963496369373188) (lf 3277113) (lf 1153052358302613552) (lf 1188963496369373188)) (node (lf 90673421238059478307651596) (lf 1008923977362178134) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 48933166964805) (lf 96767425511432) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892547) (lf 17181925464) (lf 1892547) (lf 1892547))) (node (node (lf 14161207443) (lf 3342697) (lf 9003074071839315427408) (lf 14161207443)) (node (lf 16308953267) (lf 9371954879332323426328) (lf 16308953267) (lf 16308953267)) (node (lf 121509793800333) (lf 1071941932995690510) (lf 121509793800333) (lf 121509793800333)) (node (lf 9224444023324234301610) (lf 1071953475719790600) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1677910025) (lf 783715955829489692) (lf 1677910025) (lf 1677910025)) (node (lf 12416639157) (lf 7822230229749414133804) (lf 12416639157) (lf 12416639157)) (node (lf 102762974726248130400518164) (lf 1130531060825522212) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16443416757) (lf 1153030365788028942) (lf 16443416757) (lf 16443416757))) (node (node (lf 10773348923200854310916) (lf 918841538447507508) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8523341879) (lf 7896107282434980642868) (lf 8523341879) (lf 8523341879)) (node (lf 1728715) (lf 1062950677531951160) (lf 1728715) (lf 1728715)) (node (lf 3195139) (lf 7674674287159932289060) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204359) (lf 3244301) (lf 8707655927592038826022) (lf 1204359)) (node (lf 15503646887) (lf 900825483422728227) (lf 15503646887) (lf 15503646887)) (node (lf 1153027620231151800) (lf 8265096208204882935862) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 14832804045) (lf 1098986071620747332) (lf 14832804045) (lf 14832804045))) (node (node (lf 10537246859) (lf 3227975) (lf 1153052358839484472) (lf 10537246859)) (node (lf 25841409253391) (lf 7527046284777389129752) (lf 25841409253391) (lf 25841409253391)) (node (lf 128106595147973) (lf 135250333057032) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241445) (lf 1130538762373087342) (lf 15638241445) (lf 15638241445))) (node (node (lf 117108525670547) (lf 3391869) (lf 1153056760375722092) (lf 117108525670547)) (node (lf 134702591025301) (lf 6715425576528734748700) (lf 134702591025301) (lf 134702591025301)) (node (lf 16040648847) (lf 1062934734143586324) (lf 16040648847) (lf 16040648847)) (node (lf 8523735087) (lf 1062958370958917640) (lf 8523735087) (lf 8523735087))) (node (node (lf 101165338640532) (lf 1008892084880695324) (lf 101165338640532) (lf 101165338640532)) (node (lf 499755) (lf 9371900847131911159852) (lf 499755) (lf 499755)) (node (lf 103367511432038939215151126) (lf 137999850078246) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204310192311) (lf 1153051256911921172) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 2483200005) (lf 3326241) (lf 7305739412282139934768) (lf 2483200005)) (node (lf 1044936280432230564) (lf 1144019869408149568) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 97926090784102505085681668) (lf 8265105220901695832128) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 2089183) (lf 1098987171132375110) (lf 2089183) (lf 2089183))) (node (node (lf 7527046286980775231620) (lf 3359063) (lf 1098986069003272260) (lf 7527046286980775231620)) (node (lf 8781505959783715651726) (lf 7379508360984463310872) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1663115) (lf 936833944040112140) (lf 1663115) (lf 1663115)) (node (lf 7986798663) (lf 747680004065902600) (lf 7986798663) (lf 7986798663))) (node (node (lf 7822230220957683957892) (lf 702645109250031640) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 65424633258023) (lf 7896071240443822080028) (lf 65424633258023) (lf 65424633258023)) (node (lf 1712333) (lf 891797948437413910) (lf 1712333) (lf 1712333)) (node (lf 7449747505) (lf 1108015258624950280) (lf 7449747505) (lf 7449747505))) (node (node (lf 188431) (lf 918828887084392492) (lf 188431) (lf 188431)) (node (lf 1400987) (lf 7379562416274619760686) (lf 1400987) (lf 1400987)) (node (lf 48934106603545) (lf 1130511270421233712) (lf 48934106603545) (lf 48934106603545)) (node (lf 140753999036600) (lf 9076590800270807924758) (lf 140753999036600) (lf 140753999036600)))) (node (node (node (lf 2617368583) (lf 3457325) (lf 8781587024572645507120) (lf 2617368583)) (node (lf 15772016811) (lf 1008918473160097859) (lf 15772016811) (lf 15772016811)) (node (lf 12027736550504451858498) (lf 9371954912317672259668) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 827427) (lf 1130538760359821392) (lf 827427) (lf 827427))) (node (node (lf 11812323468) (lf 3490145) (lf 140750776631366) (lf 11812323468)) (node (lf 12953460909) (lf 7822320290746845429784) (lf 12953460909) (lf 12953460909)) (node (lf 100344827939107644646129676) (lf 747682759824424974) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1908967) (lf 882796790993436680) (lf 1908967) (lf 1908967))) (node (node (lf 118209782145159) (lf 954846689523949592) (lf 118209782145159) (lf 118209782145159)) (node (lf 9076653869361651826838) (lf 9371909845535072895004) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48933972369477) (lf 1130500274499485732) (lf 48933972369477) (lf 48933972369477)) (node (lf 16309182643) (lf 1153051256375050252) (lf 16309182643) (lf 16309182643))) (node (node (lf 319523) (lf 918841538044854318) (lf 319523) (lf 319523)) (node (lf 12953559213) (lf 9371900848231422787630) (lf 12953559213) (lf 12953559213)) (node (lf 778315) (lf 1130538758212337712) (lf 778315) (lf 778315)) (node (lf 141304358887615) (lf 1062931982679998486) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1188989885655097350) (lf 3391803) (lf 1153029269094957112) (lf 1188989885655097350)) (node (lf 97318390243469) (lf 1144037463741677664) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729796874311) (lf 107762541953032) (lf 57729796874311) (lf 57729796874311)) (node (lf 1925283) (lf 1130534363923857512) (lf 1925283) (lf 1925283))) (node (node (lf 46731190509587) (lf 3375473) (lf 1153055658985029712) (lf 46731190509587)) (node (lf 64325255864371) (lf 7084324429206577840156) (lf 64325255864371) (lf 64325255864371)) (node (lf 8707800064226900869260) (lf 140754333843470) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 892973) (lf 936849882931986440) (lf 892973) (lf 892973))) (node (node (lf 48929945346057) (lf 810733699330375708) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115288719513) (lf 8264961094718503436332) (lf 106115288719513) (lf 106115288719513)) (node (lf 121510330671253) (lf 1130534359360454692) (lf 121510330671253) (lf 121510330671253)) (node (lf 69826975260727) (lf 1153051256509267982) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 15369347237) (lf 1008905279020490804) (lf 15369347237) (lf 15369347237)) (node (lf 12953575607) (lf 8265060178308352278580) (lf 12953575607) (lf 12953575607)) (node (lf 1663131) (lf 1130537659237564472) (lf 1663131) (lf 1663131)) (node (lf 3285391) (lf 882795692824231972) (lf 3285391) (lf 3285391)))))))
set_option maxRecDepth 524288 in
private def p38120 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4aee3d49014a57323d436e45b78b6e215a95bc8d910a94ad634386dca56701bc7f7807120061b0c76b848500a6064491d52b18dba4abe8fc88eea55b0a6c10952ab88521a4c2b28442a5531b9425545b7910e229491545b58b6a17bc2db52a78aa216ca952c7590d4e1a0a951c567088545162189144a543015c94fc151000a01f294ec34325114a6e01a80311e9d2b860bf859115c14a6635f859908c94a5e938805b252b23d4949c07d06bf236440b435d86ba0ec41af51e383ba478a944c1df25114a4642888239222208a947c019002a0582946c01502c54a2e0ef8213243a01f2944c6b700c608520b9c1df01d605cc19c821502a2214c943c8fd10554a162a291e4865f1e443c9816486570cbc1d4832aa50718ec23485aea503186493fc6350c9d49f609386210b0d49ee333878311ca246c48751878812461a0b4c3cf07b22dc20b2c169003e059293cc4b70a4949de07781368e271864327470f8e2619ac387527584ee49ce492885f920a217a938c6b50db949be3d19014a4db092c157526b8d56082a934c57b0c01499e3768732a4cb10141ab526381de058a930c7ef0ca9422e35184f90e25421e843908b0e6a422292fc88711ed49763519174a4b71adc03392598dba495e3fa88ee83ef077401d826f03ed417e077813ca0bb18ec300505ba0ba417c39a905aa4ab0b94901c3a524062472929c1e724a31b54113524f8c364792270c40109c149362f285e90a45195e1cb84228cab195c2f28654a49724dc442c3a511222212924c347248f24c4438c91710e149162b48ac288cf163c21586b30dba23bc48c889d08cd06ee0d281baa4870e5c20d47df8fbe1004399524189f21c2291fc5530ec1241e48d8906a47b07a412c802ca47748ac907807ea473016c90952378676085291ac0cf01cd48ce02d8035242548c640787f58fea2274915522f80421a0a916c6c3245710ac2315229809a161a913c42b00ce1192912c847121323f44845223875a0efc144522183ce1b44341521f842a48768a1880ea4371484300521980f6210e42192179236204290ad14311dd22d68fc88b4a42710ac231921180f6483e44e8919101d48362b7920b924622f648b88bca4131a0c3e2875d0c01481e0268454a40b0e944449203925a21f2900c3ed082547fe1e787caa3fb18243e44441885211028fdc42b08bd47e648c889ca3ef17b42ff84fca3eb002404e51f383ba07da8f8cb39039a2a2a8f7c06b23d547b61ea87caa3d701cc292475b8f8a1d6a8f4c4290d16122c22051e7896e13f28f2c6370c9d1d6e3ad8600a3c70c14346803f03f14786345848f0db9477e1b791dd909a246443951db81de04e28ecc61f088a13f28ebc4030f861e243f587e2a3ab0f6438187cea39f18e48e744e184ae0b4415f44db89b6177427051d38c0a171c32351d18c261bf489c51cf8f861fb4212c4030fc9050625e87c70c7e1c943f283b30ded04ee09d80190281108e21283a708451fe602684508fef004c3fc87f6a39b1f0c3c487e30bde1d828e5d13111b54726168916ea38f10243f351c58d3a113a8e1c0810ba6466440a51c18d1a07da8dfc7870cb61b728dec2f7078946ee30f8500a3731ddc3de51b7886612843648470a36b0bbc1ac51b3809a04f28d8c04d0b0204f28d7d19d10e9232648c88ee8fff1ffc46485d2a35b03bc0b347e78f861f9a43bc8fd10ed46ae21881e5009e00b28d4c5510c01469e33b866908ae14ec22a51a58aba174a8d1c6a309ea115a8d0c61f0c01209e48d882699f333e467b8600a33f1aac02784529133236444c519d9236210a425c0f10789200e401884aa33706a4047519991fa23228cbc1fd00594656286850b057d464e1d582bea323079c11340f581ea05828c7c0ef02c120c630e883082630f9c0dc411f8262047c016518d823604ac01641b98c4206e28c5c61f0b094626091802ca30706948c151878f8618fc39887e4a30b079c36b8226903f244440f5181834a4602414c8fd1051231648d8894917f24b445f485d92422172461c8e11189201e40388c2a307188c8c0c3e1037545fe44c88d9109145f61ef9166a2f71b9425651258c4644928bcc39b0345003600680010d16110436e9177912a246c47851758dda1c2a8b9c2d522d924ae47f874c923f21ac48b89229207095c15d4805923e1bfc40289010ea123fe495892d11fd04d609a844b0b1520264048902a2b30f5c8ac5171a26224728b7c3df083545b61ca841aa2d70e2c895516983d207ac1e2516784ae0a3a417c921105d45968a8841290b30f8c12b82cf03f6458c279828a84ab1fd442c8254a2c707ec1f1828890d324844345161886a10dc300515f8a9e167a8aed1370ea1456e37f8276a2b3185c8abc6ff0f9d4556177915384ae0f8c1e25151a26a222a8a7c3e5024a448a8a6c1bb036e0f9409e514b870606828a4c6170f99451e09681a2a28b1a9c22a514392322132447c93708262036406888e91c71fd44718666a2830e0c89fc1570341219e482886690c724b4431513d81de00b289dc5510b0d44e63a687cf226f240489ac921123d20d64968834a26724d441cc8e1107144c6496892aa25f0ea41ac512d871244ae1ee841aa2530f94193512787c60a2a892c1a5017a20c61f381ba9017202c41841b9834a049c0dc5123834a06e2890c4b909f5) (ReplayFast.packedGroup 6 0x4cc4358900f0566146c28a925106624cbc1b7873305f619ac80a87a320220c247c2804d24d204ec09e84570c4603cc30053319032221c47b926ea65f1f7480a52698afe49a2937c1730dba1a249379010a65b402476b8ff7237f0654801805b237e01fa415c33d02fa20b4443882a905b1acc416532b8d421c22221c42908854ca6040822f1fe94c9e0ef8214a617077c35b930aa6470acc97f52c983be4bdc15492c8a63f1ad491852ff80de079c1aa9250a37f206444388a502e6402e35a922a905b23dc48a91be9057206441692a081034bfc76b900901021634805900326463e8c2d68191105546c6026802c905705cc80986b3093620ac8d6c887103201fa415c17311ee4c7a0a8c057264a20ac0a8500b82e6126c21586b500b611940c8900a88c7478436e8ffd0d12404418f91b081034bfc23181731dae402424d82c50db6090403993231f460d2c8d6888710324b647c2803303160202992c033031601f28d6d1ad02e54c8e0b9849b02fe01fc40c8887235b23dc8d690130d664c7e36e8689260740443d89014a35b1eac80a4ae18db6091a069c0d30059118e0b98ed720120b1436d900309564bfc120805b02e61ad4215849b15c23e140c5846295c305cc24d930315c23e8c037834b23594c0e02d81730d6a10ac24d816d032e402c7d193018b22119297fc1730db60b1412352ad83be4ab2974c6b7257d4b86344927088c7402c23152d38dda1c2292fd25f10314b0639891c6a01705cc243889d1232203c03f4173a0164b4c0b9415181d605d40a852bba43a01da903c51d0c01477621980710b5a11c244ac61f0b0d20868ee83708b47244c47e8853246d05ce4108fef1fee4c7c219889508e6402c76b80590b4600540388fa306724aec80986c12012164c248890d02e63ff48088f850d3a11562c084548b473b5c4108fef1fee402c98f86c9086622542398d6f1ada11c4981858d240e18ec9709011121a404c2d685a30f3240242488ffd0d3a48a47c2832b033e0c2455d5229809a1154229857f0a55243602c92e89043402498f900b0d92225403981e71fee3b5c981930109223ff448682310a3e14547fa8f6b00aa01dc40b880f11b2246443c88212452031c14a822706624b02914d31f112a11cc80586c9086601cc238863b03ce35bc6b68083010a4bfa486d2bb20263b5c970900b201222542488ffd0d3a4c7c23986c9086601cc238863b1fee243419e8fa30b4a48a4805931f1fee3b5c97092bb121a0cc4364807303ce0344113490da026403c35c931f20161b2444a8473086601cc238858d20221d4c3c3890d123221cc805930304624b047fa52e1a5c2402a97fd2ff1e9d48a629485e9096e114c91491c4a643062418492cea63f400c44a9009090a3b5a95dd2bb201514ae25b86008a4f149c2f8852aa59f0cec8ef9236a56f031c94fc919104121f6496887d074920ae41588fd10292256805889500a64adc03980711fde3e8c76b92cf0f5a1ecc8049013202205fc1a186c10b261d4c3c38913122a23f44438815105a4a7a967c07100e63fbc76b8ff700a63e8c967921ea5c71b8c34152b7a016225496992b6a58f062c2b485d2a57f077c96352b79fee400c0299009257e3fbc95b8fa32566402295bc591256d4afe7fb806f1f46400c8048ed725c64afa98ec69925b911862158460a56f10ac95b52e3867a4b8a95bc6c3256e4c6e19c92caa587019c96192ca912b225476b5319a522031a974c6c1246e1d4c3c392e910ad162e3cc835c8b1316242f3858aa613019c98452c3a586215a98bc7a908454c563cc85b4a62710c422a52b7a56e119244fd22b1047031c411889ea62318840db530f8bee17c42d7530d8cbe1964985c33904294be6218804925f14c2695e92b7246d4c1e02d92c5a58a01f2982c4b70a5148de0ef9236a6034c0494d520786760ce49039012a607065480453018d9210cc6b78d6d005e00dc0198ffd1f0a1a7424f845308aa13dc27384710af6417297fc4330d3a012424f845308aa13dc01685550c014bf6215834325324b2c95bd2b711454bee21986990092127c97cc4f908a54bde35d922aa5eb139430052f380b648aa978c7890d054bbe02d92bca5db18fc3f352eb8cb248e2971c17f0d7e4b8a974c8871229239648d88e50ccd4b9e48c890ca5cb485c03c52e380b610ac2c88465113a228448c88fd101e20ac94f52e18f5e405296fc1df00b248de3609236a5bb1bb4386407f80fe000404052db885200dc22152d9832e46b296bc09101d14b062088370a3871b0c91c4895a0164b048e18fef112a3fdc969c7b52029225602c90090d9210cc0ca807f1022205c48d88d9112a215496b833906763e8c80985ad25a54b5e0ef8215259f1b0495f52078b5a3e8a8e1d2cf20121b2421981950dc61b94238858d23860004017803700fe3ff440c8455110e157446585d2a38706548e1855d202a1ebc80885650ad23ff49038f84a5ab097c1e25217a42e2252969c7a508e2404424f8ffd25a300dc95552cf84663fda966c1bf1ed54b06960900aa597077c3618214a43f077c0be8339243e01fa963c29904254b06801900925823fbc02d8191258d4b2645192b704254b1e03f92c590324b0e44388a524594b0611990092006016c7fb819500fe206444388a5257a4afe95d9012a57b10ac35f858f08c9)) (q (ReplayFast.packedGroup 6 0x7740f941f983ba07e221fc429087d08460ef821088cb10ac232421383be084a448c48f1e9d20ce4488832914f238445348b391c2237a443c8e1116521ee443887a907f221c41f4825910e209240cc8871031200646c88009147236445148d7920a235a458c905116121ae48b886a9107248444147fd92421ff2456c92111591bae49686ea915324b4454486d925a21b2473c8fd122522064888880916f244445b481d923620723f9c9190fe51bae47c86ea91af23ec375466791da199a46ac8eb0ccd234e474866691a3239c33345e391ae178a467c8d10bc5233646985e2915323342f148a791aa178a441c8cf0bc512d645484b49103229c25a43a591060e9243fc88107491ff643f83a480271ff400947fb8ff6004a3f9c7f3002520064008012a30b19ec3855155834a4c428a4c06125ed405603392caa0271214977501183ca49aa807c7c5247d07de34881f6a01b019c91647f988621fe2804c401239110963e18424a00710c48e24831834a20c207cc1a701f11d863e287608fc31f0c3f047e38f861f8a3f2c7c30fc906d60d281b4836f06940db41bd834a06f2105c1e504151146218845088af10c422b46f78f8e1bda238c43308e10be60f582f88ab710dc2ad4ffd87b64522229c43108a5113e218844e9fef18fc9604ff58da647727f7c07323093e8e218919e9f0b13b4229446387720ecc1ac445f8d6a10ac958845e8527123c23142278c4204f210ac6b703be089c10a428d851a0eac1494f6b8bd214a2158c48f05613d3e02082b09daf03440724d6f8d66089c94e4d6d8bca23262f48524909b1ad442688c924e123de35192f8917710148aa489d85f604f242bc88710ad21360ef842b109a227410a8465066220b62c68166905712dc28045b78d6a16da40bc63d238d197e35a92568afb1bb43414463808247848bb82b088ab48dc113d2150db905ce34586b524b1054676b81730102126c8044083924222ea040ced708aa3fbc02c817308aa3fbc35b82270866020c8048ed70cbe3e140408fa30b4a16a40a88ffd105623d446c88170507064403f415182e606442be40819dae40240a884551fde05cc35b80811fea05fc2be8ffd105a1b7495a8689201a4044141929b08c601f2416ced7201205fc28e465f9dae402404181510b1a4c9440c888711964b1c9814463902e236442a929d0f4e404a22ad32902a10ac6214868b2545089e041858d20123b5c0b986db200612ac21586b500b61194451889d11b2246447a880f25c24c948088f8524e247843428ffd0862013422a41518106163480480811fea3b5c0b98ff7032a118c0a8805300b2015c02a8fef1f463dac0f386d70b5a0ac48098227066246b441641519fee118c21990091dae06540b9808302a2197c2d285ad0b52404c359857d1ffa1474415c04d02e635bc6b686dd256a1a14344900d2022160422b91a325e9197e7fb846302e61b6c32f80730485197e041817320123fdc2318ed71f4620ac809865f0da602047fa88f724de1ac435b900f1fde0acc3cc822691ef3b5c80481950a39197e0b986db0cb7079c12141519fee118c8048ed7032a05cc041858d01023fd47c293251032205c44388d9119623dc48a88550baa19040a885ad0b5201c480986b3246e20b436e92b51fde0cc432d900d03ce1b5c113933105aa471c3f8901482a3020c2c690091dae3fdc0b98f85264a205c46c885508c602047fa8fa310564c2c0a890131fde0cc40f3807324a20ac49664463a01246fc76b4083a01202047fa8ed702e6020c7a7925f20261acc32f819701de4a54038822f25b23fbc19881df00b2085442b888711ee118a94ac65f02e6497c80986b31e9e020c8048ed70db6400c255805b257a163c4518a4911b20e1447a92d923c21b7497080151ffa1a1422a90108cbf020c0408ff51dae08bc7f7805901023fd40b98ed720123e1492f90130d664c9440c888711ee1b7432f881711b221540418f4f045e3fbc10a83310736059292fcf4f010640241a7925f1f0a4acc96c525f810640240408ff51dae05cc3d3822f20223fbc34486b700b21b7492f93249e9f3e8c76b900902fe020c7a78fef00fe05cc35b8819102e221c46c88f710aa1b7494e868920261e9c8084f4fa652020a43cc42b2601020e0b986db0106090a2bec037252a478228ec8f5011f236440b807e8107402476b8ff7032a01fc0b9932320261acc36d932d10f201c421986d708e212b40f38ed701023fd46b78d6d1022206448d8887103a23dc36e92b50d0a1a24806901105063d3c2be929b01de01342c0802d2346115c04184bf0982027499782610a3a1c2c378808e8afb3b5c0408ff5201205cc7fb8195265a10cc43c80710dae11c436d84ad2646206444390130d6623dc36e92b5201a1a24808901505061a144658d6f1ada068c2be80710866038428e8517265e058c00c91a28afb11142be82df0e1d4cc60f382b30dda089c39983310fa61e12997c75b0c0203dc2ad42838506422a2bec55d0afa15e422285d70e12190437787f10c7e1802991c17310f2402476b8ff7032a02047fa9323201e1ac4998807e90f3402476b8ff702e61b6c7d1882b202621e4121482b8b2620aa43cced720123fdc0ca807f02e61b6c996807308661b5c23884ad03ce402476b8ff7032a02047fa8d6f1ada205c46c88790342) (q (ReplayFast.packedGroup 6 0x4dfa9a7d38704da444c9cf90190d1a4d3c88b86b11e7e4ae403e53a78982110295cc35f25714e1e9c38f3ea74b08ac84d539fa74a4dfe7be937f21c609b488991170a1a4e7a9d2d3a7274a41c29d3d11704da1cf488953a59e7e01549a7807b1e7e01541369113222e203c8a18229206e4e8e154928aa69f4dfc8718f3f006e432401a90190d564e849a790f8a7431274488537fa22e09b488986b11e7e016c9159239114600bc47a937f273f1cec87c538b82e201f29bfc26d22263cfc01a8037006640648648f9d0d5613b422b937b8b024414486911aa69f445c136873b2225484e34b935490371a74251891084db3cfc40d90e32426445c40d90e304da41c49a79335206d4d3e88b881b21c61aec79f822d2466406295bc04d228924460248910a55b22c4466481b903609b483891170a1a1cfc87c5207a7163cfa8e4c69d26e5145e28b9206916f1af4956481b84da41c488b8f3f1efa472484d881b22864e741199036902722dc409481ba392426c95b8f3f04da41c402a880f103601ec03b934f1eba02149bf937b1f394dfe9a78f5d08e63cfc9cf937f21914e7e95b869d009a08e422990190982099c04e534f88e63cfc9bd8f9d008a4d3c8649105092e1a749cf534fa6fe3cfa95bcf3f006a08e480c51c99e7e09b48389117269e3d748e4802f000600d401b901921921a7c8828195256e203c03f8473092e4e7e48890f8a56f3cfc14e8055256d472679f826d20e2445c02a91c91022203c8ce9143273a40dc116911fa23e40643d7938922354e7635e88f8a7130c1c9ce53778f5e447a9a7cf3f04da41c488b829d00aa00c4042937723933cfc03b8195220909b688b9389269e3d7411890370d7a09b49cf91c91ef94e7e79f939f21c614349c590f8a73f3cfc909c485220909b688b8231206e3cfc9a78f5d00624e2413690f9054e3df4286921321c54e6626093818d2e1102909d1170d7a16a69098f3e854f1af4018938084db445c11890370d7a08ec84d823720323cfc9a78f5d00624e2474a8e9327324e0c9ca807b243e3df48718811101e3fa403688c5233a450c8a6939b04264c9c2d485a50a2e432415082a70666180434e86031e9e3e7418281f303f209b434a888512521f429cec69503f14e662398f3f269e3d740189389222e01ec40888c527364e64864539b8d2e4a529ccc49f21c64e5e35d9395806248e29c9c4b90ded4e3e177835aa6fb4df487151afa35e0dba9c4cf3f00b208c481b5387832244129a7c23b21364e1c88b8231206e1af479f8059046e406401a9389271e084c1548f7d0a1a438c9a792c4a7234bd4407538f9e7e00d495d538d86be01da9a7cf3f269e11ec02490c8a7133cfc87c93892717125c8825389a22e08c481b8f3f046e406401a938301ae3df29c3c18f1e7d4e163d9911aa7071af402c9381855201ec90e8212a6ff1244882537d8a1a3df29bdd3751e7d4de604282a9018d4dde95b880ea6eb062c8825373893e114a9b7c6bb00b600c49b7922aa69f3cfc239848108f64d3a9b8c05522924dbe9078078a68b4d14838536780be4d9a9b6c03b04ce47ca9b5c041060a07e29b4c06306724c9a9b3c0852581496603386b70d1611e492c5365917a233a9b1c41106e54d86177840506b54d7e2f285b2a6bb055407c535b880244b282ec55120b94d662f7864ea6af010c34b9355060a226c40181f8a6ab159c22153538aba04f29a2c7470e7a4d1487c535190ee0dca9a7d0f921921a74488534d8b2211f4232534b87be106c9a4c3b3051d4d1e92587d48fff1ffc45053458a16445a9a1c23122254d0631d85aea67f0ce496c533d824a4cee1f293398c46448a99bc68d0db92276021844303f2157444e450580b24c9227fc4ff0bd2141299ac6c300ce0a6c8e0443f808210fa15bc2b70da24642999c18106e121e60328878a6630dfc20d532f87fe1072411c06122920a7441148f391ce23ca996c25f0d054ca62f785f70a514c8e3bb877508ad4c862fa85ff0a494c6e2c08456a6231164293530d8ce61c22985c4c10e1d4c0e3bb8582916b403445a8538887f159c21f5301880e0f12958d2bd0b1e4ac297ec06326154be618f85829adf1a2c6b752f7881619043f852f5a3f24032977c68b0db94ba68cc85d691d71bb447552d98d160852967c12101f14b3634486dca4d700f493552cb8d26110a964c74702a1499e3ee9266a58f1a7422952c18532471a959c3e122454ac645091990ba94a9619c92c2a547079c016529b8be2193a94cc6a3105545162c09144a52f35a46b58600a52b133c220529180be4ba2945c6b7042549be3678470a4d7133c8f4525f80c247128e0d1c12019495e3518452a4a317bc2fb8524a47f10141ac522d813e00b2914c7e90ca9477630e81b6a393021415491c7818e4a4410951c5a01a1b0c14c91c1914a215c10951bfa3ca18dc7b540139052004a8d1cad903922a4a8cfc7af0845456e36b8470a29b1b242384f8581861fda464d1e50c6e23227a7c431245124b602c928a9243121c94b491b834a453222ac6b708a9246635d92c8922f0164967491387b2456a488c4311f09243624192e0920b015497448fd8676243247dc059264123e602c92be91db018c98648eb88624a92474c06725f92386215929891bf019c98d48d983ba470209ac61f026907d60ee81f483e7) (ReplayFast.packedGroup 6 0x1aac889809b04da3a5474992cd22360c8c2c0820b269e09fc9c2824500d6486a9c2c20b017a04ea90dc08b0862079401680f302364d3c27b84e7243516a679f9113090e1ad42d4537f80d60ada9bbc3e7027d4dd60798136a5cb1a3401a8811101e46748a188d903f24a2c95cc3d1049621fa919cf3f22264ae487184870d6a48ca965c03524324df295cc09b0a3e09b2903c19500fd21fe35b805925164c9c17283f3055e219c43f511f8a3e438a882c037032a4b9495542b180664c9490b82b09fd306249624f858ada4b2a7bec037124119761af88f50af31adc36e409ba20a15e481b809b2192197479f8f7d00aa00dc03d835f11ea19ac8898811118a4aac9bb466b8d6e478232ec26d1e7e026c864847b21c61234335409b81364412152c68d006a1adc02a8811101e46748a188d903f22414945932705ca0f4414f82a50a2b21f442d8276813714547ae865d2226206c87c92070135197679f849b0137026c1418f3e813715e481b8f3f1efa0154407835f228623d404d91130d6e126c482865d264e41c49da8f852135026e40791f90a2a3d7404d804d0af240dc1368e951d261a7440d90f9240e4034871849f26e64c4c273851b24d119761af88f50af240dc79f86b709361b7228ac09b009a15e481b8f7d1e7e145488986b70cba451488d8689220a126c95c465d8af240dc79f851522261adc7be8473270e203c8a18055264e0d7c47a8f850cba426a7c2c579206e1adc04d804d06723fa436e80ef0d0a1a34344901922360c8c2c0820b269e449409f465d8af240dc79f8f7d0a2a444c35b9387101e450c47c93b720e1145679f80310af240dc882851521c61b0c2f1c4852471145634e809b009a4dcc25b809b0d3a013424f93130afe4dcc136809109a3142c280409b8af240dc79f8f7d00aa09b474a8e931f3a00cc9ba909b031201dc408880f102a178c462929f10ee3fa404d86590d861adc871911300e2441407690c90d3a127c937850b0a3614542d2860109a23d740718085018e083c11b836f060a4062268c04909ee114a076c03309224d5204dc579206e3cfc9ba909b1f3a00cc7be8055031201dc4079143257e41c404d91131022467411b911e813715e481b937521363cfc7be80551f3a00cc0c48077101e450c993833304260a9414f92bf20e20d7c47a881510ee20448ce91e320323e14864804f0d56026c87c849909a20dcc36e82fb0cba03b410544d19e7e3df47ce9375213615e481b80550066062403b880f22864c9c95f9071102246748f190191f0a432404d90f909320ccc10982a5053e0d7c47a86dd0d12103c0d7c87d123a1f2a04dc6ab009e3cfc0198055031201dc40a88771022209c40e80dd1eba06b404280990136098426081af08ae0d942684f85a6ea426c79f8f9d00663df402a818900ee0d7c47a85ce8bc7203c8a1881103be4da419c80eb0cc63e1410845cf89264bba0d7c04f035e4042268c55d022906be17d837281db3cfc7ce80330af240dc9ba909b1efa01540c48077102a4664408881d03be098413f8f5d010a027404c87f70982133c26284d1035e03b407f90c9110a3e8c2f184730c6218b42e7910483e70c140f953759f3a4e14889937520e215e481b86b71e7e00cc7be805526fe01ec9dbc35f11ea1b749dac68d046a40629d8c6ab27614dd62bc90371e7e00cc7be8055252221541af937500ed4e1679f93751e7e08e480c80331efa01549c293b38d2a0c2c03b884303f115e62bc9113276a3cfc0c793b2913b1a5c44e53b3a76e40647be85792766444a9dbc579045a444a9dac23321354ece79f803500aa01dc408919d27124dde9bb911aa74b205443b836ea68b23042cd4579a74a438c2bc9344a75f012422853a5a74a44129d4c48724714e9679f84870d6a3df402a92311e7e01ec03f8035032a4e9480c537d8d1a4db29a7c6ab009e115a9a1c3ff22d515e69a1826d1efa3cfc2bc934f0932121c87c850b21c54d3e79f80550452406488bc03500f5175601b807c8af315e411490188af309b479f8f7d00aa15e487185d5093219ae28590f88bab09b479f8f7d00aa1a3401a8811233a07e417d822f21364e2488d91e31f3a15e4871807308661b6c74a8e930a16146c28a866b220a06542ea926f095a0134353926908ae48843ad84f701c119ae335867b04da145428d850b0db63cfc74a8e93220a06542ea926f095a49a43bd45d584da142c87c881523322044462858d08d2175429a91e9256e43222bcc80f23f23cfc243900a84db09b42bc8f7c84db4ebc88b826d22261cec87c8f3f00aa016c9be457984da444c2bc90190d1a4ea49a78f5d222e1ac479f92b9a5724e1e018805500f515e68829387101e47e49d4826d2226445c9d9873b21f24ebc2bc8f7d2292438a9d7d387101e47e41369113222e1cec9d790f8a7674e1c1369113222e3cfc02d90e30e7615e487c5387a7523cfc9c3807ea75700c403d4579a756432424e8578a7570d7c47a911704da444c35891e08af309b4889911706be23d49d486b10d563e8c02784e909c64c4c36e826d22263a547498689223615e49d553b1809e4c4a9d7d3a9222e09b488986b10a1a48ac87153ad91ea0d7c03d53ab8a1218029bfd37f1e7d4ea679f826d26fe444a9cfc4e30c014d3e13691131e7e4d3c9bfc49b22094d3e79f934f00aa)))) (q (q (ReplayFast.packedGroup 6 0x7ec12b81a3034208f48b18129023201bca10c0a100592b7e0e4840f15be18cc5a6941d8fd24fda56fd14703464a1409481190bd2186c56f891d106a5072a0fc0cb233550764c5898f07de06840a181c501825074016923d0142466aa0ec06f28370b740fd823ca8170bbc19453ef83920c4c1878add2816157417d8313061e2b748f894052836179c2f285e90bd60b740d181a101de06cc9f7541b86260c3c9428adca82f1a8c98953fb914e249a189d405061e4f245d58312a79f45943e6431387ce07441f781c9149e4fec57181bb036a04c42f5860301f604940918117189a0f3c5fc87690f9a247449188352262218c435831308220d9460b82dd01be0304a0b887d062209249e7541787ce06941d182e3282e0f142028407179e314415586330fae08340e2877d02860d72189c3cf0f9a24a4406892310d6247c189841305c60b940f682c5182e0a24a0bc3b3247a055c10e8356a80b4f24a0281d1282e50661cd8ae2a82f0c3c1cd8bab23e1505637e940f882645443e7540d8ed2502e9f48b46a80b0c3c9e4839b15a14ffe89e84d6a7fb491c3eb53f5816a03a29f9c12d0b0d4f661f18add024a4ff2052c61d014920c637e84d6814b20c48918045014a045c016516d81f6042c59c83e727f9247e1ea891f0f992eae1f38baa97f718e432740f98aaa03e25d5c61d22552b769ec8b3903a22d2a527ca2503a2293a187c3df15ba0b7c187840322d90c3e5d58add061e4fcc628430f85be0f7c0e58609169a06e40588c4f036a03ec0928bfb07aa1da43e6892310d60c3c20d83b307fe0a2460c81ed05ca0c42187c36306fe0c3c1728c18a2bb0e540d04bf5a2ba1f225d5cadd27ea501416f900907be106c1d983ff17ea2edc5e781cb0c122c4c0dc912501622f2c5e481b505121bf407d812503da2eac17283d50ed24ffc3e74bf587be106c1d8863307fa1c7c3ec892f126644d4404940b03965034a078bf50df202c49a54bf597ea502aa09c15923212fd61ef841b0762402430491fd0f9e1d8c1ea940917ea14d43a494118db61ef40d092ff0489503e38f87d9125e44d45a286090dfa1f3c8fe83d50ec6501c591540d83960f7c20d83b3224a02d4304934b0df21f3c1ea91631645502e1ef841b0762502c6239125016a2d2c9a583db0c2e1be43e7540b8c261bf43e787c907b60f543b18b4b17f250260928328a80f07ec193540587322b729dcc3df05a24ee2a01c5510b6150062368682a7ff248c4358310a7fb02c40da53fb81622d2a9fcc39908454fde2a28654a7eb2b749f9c7ef07324fc616d8422a7df1514074529ba53614029f6c12d06514fae07d8328a7d3186494253e580d600b29efc71f1255311631b865095bf1f2c3e686fd0c1e311256ec2df27920f7c9f48ae303962a2c89580b1224a188456e8adf0dfa4f7c9f18ae4a7bf18b41ef83fd27be1f64497913523fa1da455f838d08360ecc8b153df8e2a1c7c9f38aaea7bb249c9edc8b30c8d4f260b681cd038e073c9ed93dd05be4f2489293e916954f269e48b4527be311a9e4d3c927ca0b7c9f4c7ef0cad4f9e06884e0a7cb2d2c89580b10c0618840da8c4d01f61bf49f2863307fa0b7c20d900907662f3c38f87d9125e44d43e783d522c62fe29f2c36307020e3460b8bf905ca0f543b4891f0f9d4f768f893dd0c3a30b29e4c2df279231449f1c40308431fac21053e180e2463a9e4c2df27922d349efc0b120e124ae49587d8a7bb4f6c89591f0a7b70f7c1f391f1a3e207240e38ad0a7b3072c0e48c2ca7af1bfc8ac93d5a4e609ca9e9c86705594ef63c082e527794f461ff8381083d4f3e0f68288923f247c18753cd87720a2a9e5c3b305154f2620187ed08414f1e0999122a78b45c43e653c3914e24d29e0c8bd0add4efe31a8650a77b492c3ed53bb85b24ee62008420a76f100415f53b58f021f5a907c7ef241d4e16172887ca55b4ab426b536d87a2183404b9233821606c2907c6190ca146be1ca82e10845230e4618934a27b221c493512b816206ea88dc2892227096c38450f9809a495a871c3ff06ea44aa864c3fd038a1f5c0a1877d06b5426e10b82b8a0e318748c050378c3a06ea7d5c3ff06fe107a75fcfab206e019c0328ebea06f3eac77080631d8d3eae02b805900b63eaa80cc059090a1b0c03e920f08c93e7634b936c9ebb4e2418391ae9e9f1a6c34e90c69e7f015403b4e9583124dac2d4c84300fd1486021938922fe4aaa0d9c045027e06940d986008a331a747a7426d80d244f204dd2330b52026c1368f3f1d2a3a4c29085191eba00bc01a8037006640648648f9d0d3e49a49894f5d9eba09b404d851f21c63cfc28990f90902444c03d4f5d84da026c919851f21c63cfc28990f90902146429091130b523a547498811101e23148ce91f9201a48ac81b865903ce01ac118822d046641c480c909b26da00d49c491f303f23d7488d8261060a022c7ce8045228a432422084c1017e06cc8b0860101e600b29bdc6c3042548ce37285a8a43748649b6511f8cb2084a889c26d0136444c79f45a9813609b479f85a92227016c88f45a9813609b42d4911e81e303c417c45a9a2261ad479f84870b5200bc01b90c900663e740188f5d245648cc80c86ab1e7e444c24386b5114a228c40c88f524360c6c9da937b270a4d3a9dacf3f02da01fa90dd2332032) (q (ReplayFast.packedGroup 6 0x2efc30481bb075e2fac614812301f60f6431681a50dfe1f3c48e8923124e22f4459854d282e15de29f91e68a9b30b4304911d0fe2431c21c85750aee15342a78645185643dc31e939ea18f13fc28190c70a5e12bca378646a28b4514a41853f09fd520e350870b0cf61dea160cb8107b21c0c16054678d52082a8eac2190479157e31d846f0a59130e3c8863d0fc50b0661686070c5a2e0456e84c30a6a4754a3f891d124a22a445884d709ba157c0488beb18510af616083b3057949ee31d81550b652fae0939154977f04940938c290ed22faa50fc3e528cd130e56e84c31852169609391788987130c2ae84b1185a181c260862d143e288c5c0870f0a6a4754a3f891d124a16ec898885f101230ac2d287d30f22520404d8bbf07f20b24125875110fa09cc35987570d1a49ea2d2cc2d0c5a30bc3f883fd0fae432c3be844f20061a9c3db44c38aba12bc6168607098218b45c08add0986132438791d528fe247449285bb0ace44c442f8c2b286a18ec5df80d1290230bc3f88b671ebe3e7c74b8f7f0e2a045c09281b3037e14b42d28feaa9031e447fb547f8c0e4f748ea542584e202941cd942503922e0494286030c36309c04b83d722b251f6493880b036251ee07d81a2a8f3092c13b5425814a09c4a109424a8ef4fec3e74bc98f3e2f22a3ac14328e703040e25471824e1612a37c55f115150a634f820a84cb099404d542596722c041e583ef0dfe50a4a1287cea8db18748a7546b816606daa34c2d701b20afaa31c0c1237d4f6620187ed27b150fe20082baa2e710048b9543d88de49e220fc399083d50de1cc943c883f1fbc20f4a9d8c660ff43c08a9ca7b30f741c5841ea5af0b241258701012e09da92ad3d912452f3638f8b669793056c1ad4b6787fa18cc3ec4b4b84e62a2e17e887c84e32a2c052944f073251343f5827116ce50dca31946907b2100416c8c4907562f24497913516952f2631983fd287d2d2e37f87cf22b218245a54b6787320f840dc943b18922f3c4ec89db17a22f2c5e4862d0c120ff429a8b6723aa247449382e1106a22cc20d8647076616ec0d081a3179a050c0ac80ef0246071401680c1013e12fc8cd4c4988020b6420d4271a89a1fac1cc827128760f840dc83f902da0b847ab841b076231245c88b93171e2e3431686090e3e1bf43ec892f226a1f24512876328122dca624d43b0e1e0fe420582c904964b5c6288c49183218248218ef500fe205443b837307b249543e752d784960b241fc86330e3e1f6437f892f28b2217429792d7122509c61fc944d0fd60e64a1b94630c661c7c164824b0fb224bc499885d10ce0ab4157820d01820f64170823d01be07b40488270a8d32f3c0e58b12a8cf04940da54658dfa14d449554639722072c5805437969a072c628536d880250da419c3d726da1da44198929286551861ff841aa8bf184c3e7545d84961452624cb9328761c04624545b869601bc8c7545985924f7aa2bc3dd083d491e0df8feaa267491c3ed4a9d829e1f6c89981c495170294545944d0fde1fac54e545590fa216c1394a9d87c2515454e8ae315ca0f6430486ff0c5a0ff41cb87cf123a0b84898841b0fb2100438f8aaea8ab0f840e78b9118a20f6437f83fd0c660e5c170841b08022f3c38f87d9125e217489a94350f9e024430181baa8a718746225451871a107a545ca8b289f1fbca26c2e10cad2a2ea268a8b03962b8aa26c1c7039e2d2aa25c7eb230d512626e85df0c8d511e1f080fb0369511629f80e4a887034484d5441842e0aeaa1fc7d90e2a034415f543d87c2107aa1dc0b3230550e629a8646a86f0b648b5543584960b2413b54338e06184c3e854318c264752a17c2e50ed2247aa16c20b0d521ef28c4c39b0342037c0d180ef00d203248c4542b871e068aa10c61d2509507e30e94058fd2194e31c8652a7b322f42b953c98286167a998c4bf283d493e1119264a2db0fc43eb45498a92493a7abc3ff2661302e12b8adf81a20ae2210c40307be0b7c2104a2587aa1da43e648699186167a189c37d08350c3e0fd82f1064902969e4830f280a0c4c5688adf07ce44940988c271852029461693d917d645b489580b10bd206d409181170ff221a2510c6fd0fa121a63b483d50c5a18340d08869185616ec2a78573117222f445489230fa2131c2658f5690d30f545128a21028605640ad802d247a302c8cd83f505ca03040e2883710d244d418887d103da1be414840a595be04c4614912507ce2894510861d014a448c0928beb284230aca11c159034150863b483d5184e18343188c450fd21f34617891d07fa44c43ec87d70e2a1c7c3c08bbf1816095c06a840504460b0a329c5450ca52b7e59c8adf15b950362a4861b0c9d4a6e0569420968b095c16980d10e62102415f4adf87b6185c56f87cf123a44c42a286550fd230bc1fe86330fb21c5438f91bf01a22efa56fc6f90dfa4a6c6134313861e072418991f115ba2b7c5a2940d16452d160e48add0ec60fbc1e79423168a1f3ca14c91d2262151432a87e9169a18cc3ec87150e3e2c4ca13c0d1237d2d16301860f0c262d1c5a2812d0a924d642c354238df21bf45a2929b8a92186c05a929aa7df1c7c3ec4adf83920c4c9f78b23061e2b748f883ef280a2b7ca1183cf0826222c89a87cd284b180c94254239316263c16282cb1626) (ReplayFast.packedGroup 6 0x1d471b805b08f601ea03ad0c71f3a212444c835f10824a7c03a93872736524467a4075891a01d4729850b0a1a3a2c67a8085053a031a863cf9d10920d7c03f8f3f08f61234a4941f3805e013c02690c71af2324c68f81f3292b5254734417180ae05c403b5495831601fc79f8485092e524e67a8e372923143472941f3999220448ce91f326fa07cc34a8e791bee1ecc747548d810a0272a45d48b01d11a4607486912917144c06f548989aa124c22054878932147c7195483a90638ac24b8e2ea90712042428e4aa54717b42fd810b0b0a2e52693c7690216349a90bc04d0b0e400a4d6c44112f7485c03d49759b0e1ebc6c046918d221ce464b4691877e0ed44ba82bf09a200bc4bd89ad0d221ce43a28ccd1cae143471d805b2436121473651f186964a3a8a2c50d1cad26b639c8d7c92eb13441d683bf051e25ec39c90c71afa1a44666802f0bfe17b40fb88451092207c1af8899135a013464b8d231372140472b84d312e926e62ff85f50bda17ec0c18f3f00ee33e402d850d1c7525d60d28974935b333401785ff0bda140c70d84d516d2110464b85ff0bea17b42fd847b091a027471d8e570186143467c497b89a20eb41df828f0bfe069c0d285ed035246ac02585030e72386c6668d2309aa09ac4bac1ad16051fd624d8e0e89a3069c0d484d1135a07948d587f5005a25d44bd826b290525ee2f685ff0a060efc0d283b519923a2c4dc82bb1b4a0a6c4ef809712f526e6116873d1cf125d61d683bf051e26b40d481a703ca00b4337820b034a0ed44ba912d039226e24d6c4d1075a0efc14781a7076a06a48a2948b218e52344d682bb03ce00b48f8948309aa52428f8ccc923e235e24d6d0c7034e06a44d6948725463a2c6bc829b1b4a079c8f8802ca54726b4a4685ff034e17d40d484d309aa522472b8523053610cc9518d98a913069c0d48543292200b433884532911524621894898e72386aa43ccc929071ce466650c7a906431c664548384ce09ac6bc539fa73e0a7414c8da8a73f17fc2fa85ed0bf6337c14d8cf8a28b0eb41df828f0bfe17b46e89145196913461d683bf051e17fc2f684d11ba232d43fa9145a912357413781a70352523426984d51b8a36f4218802d03ce19c422984a304811fd665a8dd1034e06a40f291ab005a36f421984d50d1e00f46e087f50882226c63b8819273d1fd623d8c7689a30eb41df828f0bfe069c1da85ed03524514a4187f5057213440f291ab005a140c21994871962329c65d8cbd00be471423d8c62a90f09aca4889ac89a30ed41d683bf051e45143fa82b9290617fc0d385ed0352521c13584d1135a00b421885032923523426a8d910532338aa43ccb1194e32bc14c8269135913461da83ad077e0a3c8a287f50572520c13584d104d626b433f86790ce21ccc16589b50a7e150ca46845309aa1fac71344d1875a0efc14794830fea451433885ff0bea17b42808525291a1344a4347f5a9060eb41df828f228a17fc2f685130a02147c28981a703525244135948d290e134c21891ab1b3238ac01681510d86019c33881f708a6210423987f4a923144c3a28cbea91f487403d548d834e06a44de89c10059521ea4384d3099a32eaa43ccbf09aa382aa41c3ad077e0a3c8a281a703523694a41802d03ca19c4a438e1709a238dc3618cc903ca35e401d86712916114c23992391925522e2ff85ed291314fc28044d18bfe17b4a4484d108a5522624f8240a90f0eb41df828f1b4a07946bc8cc904ce17fc2f684391f3a140c42089bd2286133c7299485a90a142c71b54858d86019ca425483875a0efc147914529063322a42d2bf0a2633d2a41cda5086638dc36184311c2e00f4649947988f648e28a2c1a70352079c0168431086645146648e171c6e00f48f88d79045a324c73c946f8926509635a9238a3e310c470b8697007a10cc71b8c9308f647c29cfc05b00f545162f685ff0862140c8a285ed0bfe10c428182690dfa27028f8c05b24354516218914504d6270426a8d65045a1d0c7095145995e08b43a18cc4a23b333439e8cb4935b069c0d489ad135600b2863c269195d1ffe2c787ff2579313610b83830489311e21b84330b611bce3e386f30c0130ae0f481e70571305e2a8858497f30c8ca334bbf84ba0afa2f8c431086a13ea1cfc6a7256e4c4c160c0b9037909ee2fb85f10b6509d613d839f04e909c6067846f0a4d029613880a523e21534a1082c096970b5c0734ae38a9e16fc2b94a4f85921c7c836454d839e074456842c1985a073457140a584e20294a128a4f15ba0b041f781d10a9a1d8c5c883cb059a2d2c04880b30156311c5df8bf9024a50cc494880d08260d8c0d14bbf9722311c3b182fb28ce1c0416683cb28662494494885f101a2e042098bcf06c60d9460b82d7042e08f25a5cb91059a1d8c1e58a4b0dfe1f2c48e89251252217c4068413143e2d2c5fc454d858207445c883ef15ba293c5df854d07960b341f786ff17d6313430787cf12522034209892510be24745258b4b9696092c5e782d72311309e31f87e2977f2e440598c470e02024416683cb0c261c3c3e789251252217c4068b8104f6104c5e781ed06c62efc5fc830705ae41ba5dfc12506552e061e582c728f1153650f8bf885832b745c082c1184e188c05981b717d6048c092914515ba30b40598623036e))) (q (ReplayFast.packedGroup 6 0x148a141c051050632a639e8c969047150c052457d810a208a141c28318fe01442be8747190d227e030889e8afb142c641851302e60184632428398c601440d381a90af900f602881a7035200f41418c6318fe15f68d58c6f26fa1cf48ce8c9711e206a40d391ab18de1a349388e42850701442be8cbb19521cf43a38e1b1c16389c141880f23f23a6474ec50b1c0d3a66809890d1c461e8c70f4ca9806223c447a919d06be4df403f807b1aca065402c8de5045636422bec05100ea0efc0d383ad034a06a48d582890afa32bc34680351d3223c447a919d06be07e403f82fb02da05fc0c58cad1952013493b4e998352069c8d58caf0d1a1cf49388747199a32f42858cbe8afb1a8c2be81a9034e46ac351873d0e8e35f40a88e5b89d64b722bec03104ce4df4965873d108a2124004805b103e0d7c04e84c10e8e1c342be86ed1c7500f6028803d00e936c672d86d10d9a36c272dce9d0daa36a20bac05b08c900f601e881106be231447a817523c100f6141803c8afb15f465f8e57270e147c675457d8a161434666938719ed00f62be8c63007a31ea723c50b190500f601e86b718e608ac637937d109222640ba403d807a1a2c0d381a50dba0a4c4788c69118a467422192ab1f3a157464d8c6f063e012c09f457d8d16069c0d2857d0dba0a4c47888f5118a46741af920718c631a401e8f9d08864aac637855d1936012c191813e8afb1ac435a8e47102215f49038e4399061d1c7214e47918a05d22bed207192d05d635b86b50d661ac434587470afa05d464b8c831c87142c6434175806e4b4422084c102ea390c74c850b1cb5390e3508e4325a63a72721c6a10eb21e8c7508db51c7f1bb491041759c8605d4723457d8866320c7218e4725a205d63d18e3e80a301d465a80511b9a37240ba8db918ee00c424d819500fe20441af88c5233a23d42be8431086636f46e086b523c115f6a498dbd0d164aac33591e1292e37646c586af0d623774350875903ce15f46ea5493834e06a48d594931aba00b434681e70dba1adc6c554a583ca079c11f54a38a8603a2a50c431086612a2a4ec469014905d61cd8dc900a2373403a81a702ea058c0b0833106960d3c6c5949d2942526c10a805918ed52762fd94a3250602920bacdc9034e06a469a949d02ea10c4a52802d03ce362a0bac1a70bda17ec0d48dbd25f2341c2c2856702ea25844ae802ca5f3069c0d285ed0bf604e497c8136a94b014410681a7035246ac12054a388e6123c24a949f9b7a3714a3cc6a328f1527669a8dc900a23734a4e8d8b293e528624d8c76a93f1adca4d86dd11ea0d7c63b817f00fd5276a4e8dc11b9a00bc69a85f50bf631dc24d817f293e36f4a5085b322b6150c25654a180fe204446292ab0f4e3762a4fc0570936526c017804f009a3574683932510220d7c8ce88f503f20c2c6ec94970f4e3772a4ec02f1a6a373435a848310f20194452881918ee05fc03c549b8d161a346de804f1ab952661af88f5292f1acc36e5495840e0a22a49c04f009a35748f18d06a8f313ac229545b8d321c22028ccb50352069c028945b005a10c46de803d0866370433e80750d320efc1d68dc908ee51e41448d5d0e1a1a5c26084411126226c8fc881918ee404ca488ddd0f5a36e2a48c05b28dd51e62198dc1086236f46e4803d08ee08b411c8d8b1b7231dc03384d128df065403e545b80ea07941d683bf051219fc9b7c6990e154c2e0e48a3889a31244408880f118a47e496890131bb21e946ee44cf8ce61c42028cc7700a21b1403a86990036007437686831b9213446de8491099e142c6e0946f00b61244408880f118a47e496892bd1bb21d646ee44cf9b9236f465a8dc523ee4c2c9b740519b9213446de8cb518ee12440288dc5099e4c2c683818b0d2210fa985c491005e012c6ae939b1136206403f807b02da06540bf80591b7234d4a2d8d8a80a313446de8dc918ee12440178075077e0eb4028804b0512357434b946f102223149858440a8df0a0c6e4405189a236f46e48c77092237540178d0700a2062c03f8811118a03b432c822d1b1624b4a3c82a91b821434670536f80a207f438644d180ea32d41df83ad009e0a2426850c78d86120491c44d1809a341c63b8dc90316431c26852a38b1e4062863cc770d3211cc223849f1b824dbc96e8dd489a331dc26885a989d61c3a268cdc91b8a0ac624b80a480eb134403a8dd1196a0ac46de804d1a0e31dc0278d5d005e37240c585a9090a125c6e08dc50a1a338402a81f7171f210c03b45a998ee01346838dc90316013c6ae85a903ed0ac603a8cb51ba2134434782b104de35740258c771a0e3724248818b01da1a468d6889a856317b42ff84390a0601d465a8dd109aa13441d683bf051e0ac4025869104022dd2348cd07034a2c0c21c92a2856301d465a8dd109a200bc63b8d5d09aa1a3c0fb8849113211040f9c4911b9101d63488c930d220eb41df828f09a207cc70b8cc9005e01d46bc804b171e39e4158946f1c6e147c39e8e8a85631a441d683bf051e13440f98e17005e332403a8d7900962e3c73c84931a3e33d402a82b11cd12e3e70b8b8f092239a25c7ce1700ea35e468f94951022203c46291f9171e38dc806822d1b492e3e68f8e17034a17b42fd8e690b0a10fc2b384cf1ca612845c78097168d01d67ce884906be) (q (ReplayFast.packedGroup 6 0x3324023852f0bfe06942f681a900da01c46498cf51a96478c70b84fb006e02fc13f8dd105321d1c03d8e79101e450c10982110d820ce474987ad1bed478e038806d1926014c6a59289041e36948f18e790d6e487c6fb82350e8e37428f1cd4b19ea36941df83b50776127c11b82391ba20ae46fb835705320ce45db420f9926083c0d381a90902123471b8e1700e646aa107c52f0bfe17d48f7820ea36305f403f420f80a233240d480470a5e069c8d581e5005a10cc052822d094d0146048820f19ea014494491b11b4a01ac1148074a3630144649820f19ea14bc04891b11cf2478c11b8074a3c70164106806d00d208e4a6751b1992600c402c807b10222314028820f19ea14bc2ff85ed012214040d381a90db649ac70b91ab1f4601b42554051992600c41078d7900a239e424c91b11b4a016439d807b25964b928d8cd791926014473c8499041e33d404881a70352079c0358075045e37dc0c7807f102223148ce926b23c6385c68f8431236101461078cf5012201446d2823100d600f2028cd7900a2385c8f59289a9ba324a8f5cc9300b200c403d880f23f202947a7c49f201a38da028cc9300621234028939b1ba2226c11888191b4a198e02c807a841f324c060852f0bfe02442fa820f0cc647ac01e46638cc637dc1078031034e0694a6e822904624e1c6bc8e7910221a34462919d03f24e6c9c491e305f6385c7478d1f009a160409f4663845e083ea6e9387243a021402a8da5252a352c0ef8031270e2044407835f118a46748fc814b11ea403414c8e371ba2083c99392890cc61b0473c87f7013603ac3d68d1f1bee3d3c11b8d789e9f14bc2ff85ed012214049cd93891c2e3d3c0269372841f0ce410783431bee026c3d68e79046a4cdc6bc52959b4a00c402a94dd270e204440788c523f2403471b929522864c9c198949ca52b196435b86c11cf23a4c7fa849f252a385aa6ec4971cd1527640791f9034e403471b8071293a05aa8e3c2a90d7a471a0a5c1df2286084c108866302961fcaa43c481290d536e6e28e57116e3662a6cc61707b61f3aa6bc17721f153566e684871b81534e0e38952a9a3217c44654cf9b4a352c71b8df71ca61b0c240921ea99b00f4a6680cf18c9004e0098112a99b030406f54cb8f2216baa64c17f0b224062a63c38702b652baa62c5ff0bea17b42fd8cbd04ce4a5aa61cda10e7a36a2a60ccf105323682a5fcd590532336aa5ecd59252235d2a5dc67f0e2152e622c8e42a96f0e3c11e54b58d3245d2a59c22d1b2901462468050a96352c4707848d1c9552c624884971c1552be3cc835aa95b06241828abea9531cfc64b54a780f6487445b403d807a03a2a49cd99091a364287cc059257622da2f1c07f03163672028cf9d22fe4e6a01ec03d0a1a037a01ec03d21f238cc01e90f9191e014473e86bb198a00c42f18e64a6fb32c46d48d950afa337a87cc1a9034e0eb41df90f90512079403a86990a7e07f4016867d0e1132ee018803719754b765c481cb15fd4b2635d9238a583017c96050f980ea14fc3874caf86122eba4c7c37b0651014603a86ed131e4dbc0284c63806a00c4657405180ea263c72d803d00a233146478e130062318c6ba8f9d0d2e21241af90f924364e1c02d937ca1f311ec87c4c6398c61a9496492dca6fb38cc28f8cf097f3012c5fc52c98a7602924c7c3bf075a0a244c78c630352069c8d5850b242312a405250f98a1638ca4f9c05b2422404a4c7c6c500ea1bb41d683bf0512318c2fa83b513e6263c3f1822d21f1263e2fd86c50352069c1d683bf051246ac03a86a503ca1bb42f683bb0f5e160c3b08683003a1ebc1df898ea1f30efc1da87331a4f144c15c49f3875a0efc1448c630352069c8d581e50bda17ec3d2858303fa00b44c7d163034e069409f86e5148a27cc693898e98c706a40d391ab0a1626e46418c7f08ee322a4dcc9b908f6124471749b99c0e1214707403d80ea0efc0d383ad035200f44dc8c631d4246ac1448e5a9d43142c7508493090e3a72750cc8308f231fa631c07513721bb401e8051077e069c1d681a91d321a8c8d582891d42318c6378c8704ce00ec9be847f108a320c40f851f18ca523426087109d4300f44dc8499090e38ac28f80e29d333a6424984991c153a66643848b18fd26e6964803d08e6014403a8e991d42126c2498cc300621cf46be8e1b26fa13ac87c88491a460d7c4dc4e99807a014465481a9034e46ac3fac4930fe924ee408807681ff5094141403d81fe014401e82b78e7a39b2141c73d1c7503fe14182b7294e3a6401881a9034e46ac03a86a503ca069437694931d3a10a434585130a16339c0428055270e2044462881d088611042ae84c10e1a09840fe81fb013200b409f8d1101fe042c49d87f6a9270a0c15b94a729263a660d481a7235632ec74c8ccd006e52a2a53c2b700a20a0c39e94a7195e333401a94a98a16509465e4e5b8d46396aa53c051050600f401894a900a2529c6b842b780a20adca55c747197d0ade2ff85ed0352069c15b91ab09fa01d435292d3259301443a3873d1cad0ade0288283007a524c15b94a725920142a54d425056f1b6c2ff85f50bda17ec94b92cb0e7a016402a80571c7636546738d3f056e0d2c12354a7a5961cf402a8e6d0a3e33b2a49c03128493a8664b8e998e7a0142721c5ff0bea) (ReplayFast.packedGroup 6 0x2fa725ce37034a06a466d80bf01b20a1c0a84e3789e613e47054df780a200bc01b80350e7a37da653c5ff034a17d42f685fb03524a5c6538e069bef06940d48e1b194e35f266dc1a50352338c6538cda998b0a0c02881a5035237dc658c02f006e00d46de8d5d194f13e42bec287017d0a960179238850700f42be806b19620a0ca618d8a850700f42be806b196201441528283194e3314018911c998b1adc01e805300f6203c8a1928b198a0a6c91c8dc0998b1adc91c8e3a994f00f40298dcd198a368473e8031294d0a0e1418ca71c6e38ca653c487194d32c62be8513007a15f403582a51962392c7198cc51b4200c48e14e4b854a15f46588e4b0d6a48e401894ab1969392e1528dc10e8e38aa658d4871c9e121c715457d854a00f402980511c961a942be8e331b82339c65e8085194e4e1c407929f018e0a747298e3a995b14fc3844ca7893238ac23984931af2381a2bec03d00a615f424386b5196201bc9ca86b5090e329c9188cac9963121c01e80531cd200c465a8ca7238a32c2734c6b5275115f60288dcd19e2331471b857d1cfa392c35282a51ca71bb42ff85f50e1214fc2924e4b854a00f4029805118c60a0c03d8811233a392c7294e5b84320ae2729ce331b82531446c8d689c97318c02882a50506509401e8241044201bc0298c6300a20a94141807b101e47e4408919d004237346ba8cc519e2351c7ce921b0afa238470986951cfa3a14475c8eb1d010a0e91194d51c6e38cc24c84931c56381c72d82829c6f121c2428e649c2f336c8a48d7c9bef53546e08dcd1baa1ac491c42a5807a01cc15282409ba31274a3c4cf79b9a124c6de47f58d7a22dc10982a919c10a9601e806d00e601c40298051054a142c6d287f51baa36f46c58ce11b9a32d424982a68feb1fd46e88cf70e7a33c26e8ccad101e450ca618905273a39f26d2c49d1af11fd602884731af21fd46a1ce1309223992152c03d1b4a0a946a184990936392a6a1ce4f092e3992152c06d00e201cc0298d43198a351c6788da129820a926a1c05300e601c40368747041f33ac6a18cbf1b3232b401880850532083a656c07f270e32b26d2c3b5007a01b41df8073057201c40288d8b19c2373465a8d351b8a00c424c9383270e375440786ed0d9e450c94e8ddd0e661f746f04d7989d63e8a6a5c7090a761492697d37d1b15347e1bd839302c933d623584a4999315a41848ac291431a8c2188d710936079c2ff81a70bea17b42fd81a9009a47ac016929700de1ad4697817f0b2221e44509199234a505c22b84eb095532b60bb8cac934b056c0ce4989931207240e889a4931326240e58a3c9927341c2b38dbc9127069c0d4867d0cfe00b22f8c6730e1501d60c8807c80a301d402885431ca50226239807a80eb01d405285f119ea01b404445f1814a01d40df8d4b00e202260448e36854b00c49c38085041f052c40741c1853205f419c8f3f243a084203ac0751cf2324c052849b1cd101d664980511ca601d440d8e17006e083c68f82a51af21a5c0e08da5046637dc0c4936b108221248fc835f1e7e33d428685131c6e3a2c02d86bb0be1070603a81c1041e347c1528d791ba2014472980591992224c8a188b7290a3a2a664c0511ca6206c70b86971e9d17c623d922a854b0144729881b1c2e00dc0d381a903ca011c1168239005a36946fb843300b20624152420f83820144729881b1c2e00dc1df81a7075a06940d48045041e0a2c0f2822d03f600b46d28137086601640b682a59c6e11ec962420f834a06a429f80be8383014406e8e5280eb01447298cc900ea070471b850d0a1633d474580851926015411891c71b490706052808999261214734405180a233240448049086217c467a820f1af2324c01a8055038247ac6d291ef1bee4a2403d8811101e0a948ce91431cf24e2491b8e8f0f4a3a4a8f7cc9329ba02242188051199201240e091eb1b4a324c8f785f119ea01541078d79006a01ec152823b1cf107062f881c0a3df17c429780e6a3d7069c0d481e700e600b20e0c5f50bfe14bc2924089841e35e470b8697008610a429785ed0bfe13ec2f88cf503ba014466481a50352324c246805500f6431c4088261118a467405f844303f201141e88d1f060204043fb808901ce0b140e08514a18f1a5c021921923e517c60288cc923de083c0288cc90a5e17fc1df83ad034a17b40d482c50516324c2f890c7017e13eca6e80a5093e49aa863c20f1af201446648c930092011470b8d1f091a1a5c0c1807f102223147a7c0ed1cd117c61078d7900a2332429783bf075a0b141458c930be2069c0d48e37090202947a78da503ce01ac0168049008a385c2538d1f0d2e3a541198df69e9f083c6bc8c93006a431a2f8c1a50bda06a400e85f1017d083e0288cc9034e06a40f28047041e36949448f4f235600b470b84331c6e324c8f1c03723853d3e944820f1b4a478c71b8f4f1a9647ac6498dd1201a229440c823500fe063c6fb4f4fa3c614bc2ff85f50a4a01446648f4f23df035c6e84f4f99264a248f78f4f014947be0bb807e9e9f083c6d2928923de203c8fc8f4f24d71d1c73c51efa3c6014c944820f00a23324023852f0bfe06942f681a909f602fc13f8dd123d6324ca6780a50472129a8f5d1e31c6e4a241078da500d2497c67a51e380a64a241078da500a2))))) (q (q (q (ReplayFast.packedGroup 6 0x8cc475805b19da33c40c48cf700fa228440791f91c2d33de70d937119c533c600a803d008a00bc9648d2299db4b246fd48a191420624675d293109123ae7038d111ad223ac6f442a5802a00f414188f90549336e0e58a888bc7005401e80490bc613cc056870e91f301444ba8080894f23e41418015007a014404084a7002a00f40248d911b2a11ec0178ca7a59236a24bac015094e00f247cc015007a012414189b900a2020425388f8920b1b0c8e048f9805e016403d880f228647e445b900d1c75178e2f1847b091a38aa2f1ce070902382a152c0d91c850a0e00a803d01020a0c10682b700b21b240238045009200bc00d801d00a21a64a5882a50bc6340403d90c71022203c13088c522864e0445b84c1263a348a2f1c04929620164023802f00a201ec408880f118a450c45b85e301da11046b88e6d0982431c130931c8bc7011c02886971afa129e34c86ed0e1202ec38542a5a96201640288d0f1aca383c152932521f24ecc4078e1b1c3e450c37686830eb2388c36088f90a3e338a141c0810506129c250c4a10149129e0408015007a011c14184a7009200bc2f18233120a062c03f8811118a46744ba8de5242635824bac015007a0124023802f194e35947c28974994f22849c48e1f0f5e389a482ce0f1ae237bc475c6971d29228634b936a8bc7020400a803d0506129c0228d170bc608cc68545e3802a00f402380451a02012468786971a2600bc0408051032a01fc40888c5233a4e048f984c104c24c7439f8d22894f0a0c00a803d008e0114024802f1b22340c6ac86970bc6204446293551b390ade00a803d008e069c2fa85fb236e08f41cd87ad070a05842d94283850612446ce849101020054239914d007a011c0228049077e0eb41da83bb2962142c28691951fde08cc3cc832506b633b46b88d171cda37bc0ad829d060a06245544283802a00f402280491a1e364414182a58316383a141c015007a011c0248d65008a343c040802f077e0ed4a5882330a1a46546f28ce31fde0c1479f8331274902060288283010211cc47b8cf7054a124c74c8ea119b50a96040828300a211cc47b8d42810302042538da111d638cc15b86c305490ade04084a71b4201641418dcd056e384c01b8051114201ec6ba88110d4a0a1c10588c5048a0c6c18e8d1b1f0a3a02475c283094e02046d08dcd00b20adc709803700f6203c8a188b71b0239f2253c0810506373415b8e13094e10cc8f58045008e346c6ba86971d2a23ac6f980571a8e47c40b6807f1cca204446280ec91d702041418dcd056e384c253843323d6011c6ba8697008a23ac68d44a7856e01440d281a91c6624146ba8287008e02fc27984a6920b016c15b8e131142011468d869700b623ae01b807b102223149aa8e6491430adc70988918d2e00dc0d281a900f6431c4088261118a4e9c05f42b780a2069c0d281a90862012427c88f7017e09841438d75006a0adc6d081e723d600b4719805300d601bc03d8cf11a8e2044407919d23f247cc8a488e10d2a39f47428db111d50ade01a805900f62044407919d228647cc45b86591cfa23e467880d901ff147c2554081850601440d281a901fe10cc65382b7005e00dc01a803323d638dc45080bf120a0a1c04042b7994e03fc14182b7112233ac219845923d6012474e8e0a91230a0c07f82b7086622448f580491b7a336e39e8e1a91230a0c07f8ca7056e014444889051cae1cf46e248919b7a364466d8059112201ea482c6a3274122466de939f19f10ade65380ff050601440d281a9056e224400a805300da2414279850b017e0984143807b218e3574a5f8cf8920b37144828d9891230adc65380ff112233ae2858d9900b234fc285851f120b33aca47890491230adc65380ff08660a0c4488d8b1b8a01646fb8047048137de02884f3034e06940d4802d017e079413090c71ab9224666d939f1122015403d8cf9901e450c94594c299b70304448c73d19b50ade14180ff086647ac0228ca7056e341c689873d0a16348a15bc0ff19f220444628891056e360628f850b01cd34fe2858dc4856f0adc6e44cf9830601fa66dc5ff0bea17b42fd914519f1329e6538283009214bc662c4ad0149329e65380ff08660a0c02881a7035247ac66284c109f234fc6c0807b1022203c46291431bee47a46b28d9103ca2414016806d19b536060d381a900a6016401681e51ab134fe07f843323d607b41204cc581fe10cc8f5828300a206940d480bf050e0902653c28300a21d1c65848a19aca343c352828704160c6c12240ff8506014407f8cc51a7e00bc01b80350066329c450852f1b0213e42534d81834a06a405f82871aca12ac47b48a180a206940d48e371c9602fc1438d651a021a8c22b85811ae222846c094bd242a243269fc7471a7e509402881a5035238ac27980d9017e339c130828700aa35a403d884311b1129e25380a49a7f014437680ad015e011c02280491c5e204403d807f00b6016402b816d1c0e34446b48d951a7e1a2c74a91f11bd138be028919d1c5e343c6b2868d03f21c3418586a11c3d38be46294251a2222447174cc580a206940d48dc100b632c403d881106be23148ce88f5198a37dc05f949b24e137de26084f309f237148f48dbc998b0144130828711b23572658c1a5035232c207fc283198a37dc07f4e4f84c2) (ReplayFast.packedGroup 6 0xa1c637882308e623dc63f8477091e07cc6418c8f108247ac8a18c73057222dc2928c9689430204a6680d9010212840368c83191601a4635806b18e61b0c0298c7700a2321c23e9335269a23a464b88a5193e215c366937b052a499c65144a18102322ca6680510bea17b406c8c870c9e19142508c7f0912029425284ad086613448f5822d046601146378c7b26ae31a2268c433191619140d381a5035215f401689a1038e072426889688afb31dc4ba94a889a3079451c84a7872a08f2250c1a7034a06a42188049235600b40f389a1047a07240e38a39072a25a2152c697054911860338904854b010c152428380ce2462107c0b50e1107ce021869723e50206028808103e6083c14189b9054e520a141c283007a01b406f4283886607cc8f5820f08e6014447b828300b20154a49850d19bd0a0e107847300a223dc141850d29610a0e107847300a223dc141850b29610a0e21981f323d6083c239805111ee020434c8461050601c44498cad2961118600180371b22338c8e38e1a850717fc2fa8529041e11cc02888f7086607cc8f58081050606940d484f3017e0a1c11e87b508c2124473a44619b22386ca6b8d3a841f020410784a100a202040f9820f0afa0a9c23082831c0e129c01e805300f6203c8a184d100d6365445b85131c7513462fa84610bda17fc2fd8051010207cc10782a71c0e129c65e82830afa00f4029807b102246747ce9297101e450c2688e3b0fea52ca253c051034a06a427980d9017e339c1438055112235a2107c5ff0bea129c29184a708c20144040820f0d321bb445084390eb122869208e06894f083c14181f3010201440d381a50bea17b40d4843323d64bec47c802d03ca22844bd84a71c16257470744a7886647ac0d481a7005a0794253803700f6203c8a188b70a3e23aa253c4a71b2125ee0f281a50bea17b402c8d991b3a257632781910c8a25a44d0823d03920e5451c48a1886607cc8f588a100b2015466f48a1876a10cc0f991eb077e0ae414181a9034e23e40168893041e020402892fb1142338c6c882990dca2762450c1e50102014497d843303e647ac141803700f6204440788c52286129c45084c127021104a5f911e91430204a2d8050894f06940d48d591142129c86348f9841e020402892fb086607cc8f58283077e06941da81a900a601c403682b90a4a4e7c47c8287047202fc260897b006e01ec408880f118a450c220895d0cb21ebc1098db492f734ec6c88e1b1bca1af490f495d806e110432c8693042636b2292c0210d9210cc34c852491f323ac39f8e0b29b600dca4748eb834a06a46be8e1b006a431c03d8261102202fc4629398914335646c8803512f64e02107c1f30506118401e88a1041d1346268803c841f014c0118e2b23d601c4036820e914300f4450806d01c5149637687330a4a1a0a450c03d08c20a0c040805109a21cfc71d4461850607cc040805108b2016c23080310afa228401e8c63197e08e46618cb7032a01fc40791f9257a334c363873f199a23ac66a48a180a202040f984610afa00d401b8699114205446b284f91ae2115c2ae81910c8a01fc97488149143014404081f308c215f422c81a503520a1c05f84f90eb31294052457d806a00dc0d281a9054e32ec6b284f30af9118602d81f3010201440d281a908c21d6445082a709e6036405f8261050e01ec40791f91c2e431c67191491c352286a5c875988c2014404086990dda1c2405a870a8d77008c9174461807a01440408459014a1aec3ac806900d6016c03d880f23f2016c8e184611a6216446ce47598d321bb42ff85f51a951aee02d807b101e47e48a1828301021d6445092390cb21aec666921b045a385a3acc03d00d61d62450c4591a5e4e7c9bd4759a386329a268c02100461a641df83b50dda1b1434185250e6613442898e5a8a4b17d41da83bb0bf61e243f187af0ec113462ff85f50a4a1cca141c05105061d62152c44122fe47ca141c4d100a207cc1418dc1054a02046e484a5114200f465a8031272e27cc6ea8ddd0d8a3784475c5ff0bea499c292c0d50a49228602881f305063704152805b034a06a465884f9017e09841438d5d00f620448ce92eb23e5134602881f3050637041528081054e36f46e480371b82016c268807a8eb307cc1418dc1054a0292153c4a328f10a96239847b0902527a141c1f300a20a0c6e48497092237146e88dbc85073724141806d19c210cc0f991eb1b1601641528cb5054e37542f1c50b01c50a9614180711a6a05fc1da843303e647ac1df806d057200846c5805901021b2402886990bea32c497d807d1b7a204440788c522864aac3fa8dd91baa1bb439986830eb21ebc3f14283886607cc8f58d8b00b2020402881a7034a06a401e802d112632c497d81e51b7a357434b82831bee37241528d3502fe01f440888c5233a4e048f984a78982393a152c1e5047a37246e285f50bda17ec15281970b0a324c327864514d50a966e481a70bda058c97c8c171a0e324c0c5895c85071a642468dc509e61c220f9c015007a01241418dbd03e6005401e80450506341c0238d5d009236f404082a5046636e49ab8dc8854b0a0c00a803d009236f40238d5d0d2e0114683802f1b16016403d8811118a03b46e44283802a00f40238045009200bc04080510506129c47c85e3054a)) (q (ReplayFast.packedGroup 6 0x4516350870aa25701bc15e511f83d2079c15d500d81a6403288ed2730f95431e352870a8fb71e043ed422585de1dd43b78224a1371f1c96a472f8e521cbc34150118c3e11142c1500d857a2efc111802c9f3b0114023832a9f0b187c8d442c18c460f941604f698ab218027a7c5290a4e12f4a0048698c5e1e0464985bf0a9e05244344df78ec637da750c3250d520ca274ec3d904ee49cc3e84e99864e0f140f6824904e528863098a20874b20e41d24e958b9610ec2b785e109ad3a4e35291748fab0fec43187d4855f0fec38f82ae9d1f0ccc43e4e5b8d8a396a745c157249d3a1636887329d03155c3c5876f1b1539f639882c29cf30bbc1ab4e6d87c604bc05b81b49cd324748988c929ccb1a841464e5b8d8e1f9a727c3331c9d395e23485238c76148a729c3b9051123e62ad8600802715a4009478f8c7e1e3c47c87e4862f0c5c1e24e4f87e60cec14f93469c973dc419c8f689c8f05f479c4e4385de1e4c1ac4e3b8dca090a71bc20914d538ce16d912c9c5f11cc36e4e2b8c5e33e2713c145068d04ce310813289a7184c26987ce9c47188c4154e1385de377445d87c51c25387e912876a9c370bc407783249c2f1e7c3f34e1385de22ec20287c70449383e3bb812d0655382e3ba82030655097e12f8d708def12f439286f69c0f11a42524dfb8efa4f226fbc1ed064d37ce3be8ff69bdf050c0cc4de982520c92673c4690a4d04563b78ce6822310ec26d4005822a00140884d6983d635a26f2c7c704b60f126eec3e304121dd419347d58faa0ab26ecc6ff049609ca0dec0bd037937562de915e9b9b154493e4dc9a26a1f3a6e2c71525d9034e06a80d29b83069c17891528dc31b843ba87bc840f081c094832a858304bc1604dbd83da0c926dcc11d025e00b26d8c3e307720c5c1444dad848636a697f81a09b431b943de4d6587720eac1df8d649b3b053c5794d9987720eac1934d958ce219bc1dc83ab04ba0ca4193804b023200b26c8cacf028e30826c5c2f30ec136064e389cb0d0535f637f8b989aeb184c30b8b52902f1e4440b4d71897a1bda6b4c2f100591e763ba87b8837b188c0de479b8f3a1e6a6b2d169265a0f126b0c3ed07d62ef23cbc61314b90cb63cb832c9abb012422b475d8eba1a0a6acc4450b110c5618a83c49a97183c8ab4133826606f26a3c31b05191cb639686828f371e6c3414d438dca12a269fc25b272534ee3c98ff69a6b14ec8ec4d3190be2e02470c3e511c134be37e945e9a4704b42c44d1b85de085c1ac42258d061e3411283588f2f0ee4148478d8f1a1e5c3414d1783f6091a689c63b0a5134461fd94589a1f0f6c9eb4d0b807e4eca44ec4791139208e01f8822838301640e04d0780b251ba681c485292127ce24289f29a03123c96c417388f205ca4c7c777131d0e7e353839e99f30fec9f74c87896e321a634c62918d117d665885f499ef1a24a4b45258d2a14925e4c407179133c62ac927a99db1544a384171806605c2673c3e52811338e1f194068a0b126c2824ce180b24e8a66fc05f257d09560f08254910310b444044b5885a12d2653c2cf194d326e3198c9a99270fdc6494cd38c6e19323c7c63f0f1d25ee30d897a999b010c9c04cc380ce4dea512c60f144932fe24892d0808301047c24cbd87b250ca65dc3e72255238631093c680cb01944704cb7a2ca47b265ac3e10371228635288a08bff1a9c2ff4cb1886647aa657c07322b532a60279010994f1024396821b1205327e7d188f70511263e1778133131d326e1fe87d6992f085c9324c938c5e4ed2647c639080e1f8a1cfc44f0c460e7a643d29909f931ee0588a1e98ef02cc5f54c738f260d6a326c61b0a7a19323ead1310faa0cfc43e4c6f87660e9c16e828a98d70f940dc4013810a00e40094c698b76457a632c4052135318e3bb93f298570aec15f808b27c929ae1f18a6a982f0f8c1c881fb14d74f34a03478f8e561e3c3f0497b896e14f428049758f221f824aec06b24a5168640385a0923301349349416920b188c0dd48f98e4a1a0a475c78f25e1228602382870415139627284f50c01227601b868b12421ad43459271006e23c447788c523f2110c2df8174912300d43468920904715a418581128feb01649454759918a467444e45ff809a4c6a2fac69d093e4dcc0399313229a15f630f84b720b9149618581f889a31a8c38544a18a7649e215bc339042907ce2758708817f072461a40818942039c2508081077e0ed40f982bf1c8e020415b8c8f09420ed40f98c2b017e322ca66845909061344024921089a3069c0d4802d2942029215bc05109420efc1da81f3057e1bb404094cd09e6516a0f9c4a10102322ca6681f3056e08b440d8c7f09a2142c64184771045134611994cd18ca31dc2ff85f5192e0a74651852d18f6206c63f8c8b075a17b41dd85fb086647ac02287af18d216141928c9b0ace32ba15bc08118ee323c6548081191e533402884f30942319464586ed0a16320c03084830d6a48ac45188f5121a4cac64d41f3817e02042508c65191631dc0288c7300be07cc64182b7191e120c8e242b78102014464580bf09423194639805f03e6320c63b94cd103631fc23b91c483e753342798c770a16325c39e8c8f0d320adc4498708817f0204a66805109e612846458c77077e06941da81a90046005402980bf04c2) (q (ReplayFast.packedGroup 6 0x1eb43d287a921424244371805b243640842eb855d0ad23e44026845726261304251908d2122191445a45d78f521eb402d921b2042175c97a88c68baf1ea43d6805b2436175c810521ba9aa1eb43d287a921421b94118822d20923fe434a803524363d5440d88f7211a1d1484e45d7a9aa1eb43d490912722016c0c885d70c8a423440d8f55006201e22e9c17f0b22174aa6ac7a90f5a41fc84887a521423c1c65f889b103200dca6a807b00b6015c8418fcd0dca3fd2a6bc05900e9489e3619226a9ab1eb43d4907f2122124478346618ed619849b45225a44a07e283cd08120f2124477e4eed9dd611dc7764f139df611dc77e4ed59e260c1c77d4ed39da611dc76a54cf88f63ffa9c0c3e12701533630f8582a98b53140ca849120fd531678b8f0708ee06047928ff51da1530e23d817d21be3fd47f04cb787920b3437f8cb6a983186489d4017802e00549cc414985ca0522a5fc54123c952f616d83df1ead52ee1668412a4ab0d94209524b8496492c67c51ef944a1da492a51a587fa0712721c37b1c85340e01a8d029aeb0fd48d2498f870647ba292c6091ae90efe1f2898e807f00fc292425f8e52097a1d6c3bf01021be41d6828ea8ef00d40a8484d80ce2132864c633219130ae88f8c2a829701740a54c29879e51da568d4bb1852172456854bb8b9a171c56a4e378d3638daa5cc69d093e4c4aa5bd461279a52ce786848b1e5d52c619392b706494ed60e893b4a62b056c98a54ab8c8226229f2c1d127c937261e78dc89c1f0e4c70754a98b82171c534500f8232403aa53c6a708ad528631d85b0a75317bc9d4549f80e211c2a4ec6d70d052e3627c8b8c865b0cb4228549b9116104aa37d4611e1a51bc79754938cd211c2a48c5f70bd2161aa45c3b1074e0c9aa43c125034552160798138a8f30794a3c445f8b1e117a099c3e502654b3e2aa92ce8ee30bcc3b85483892642c2a30d461217211ec86b547983d20a2aa38d4611e1a51be23c8f1aa8c3121c24990a4a8bf181c3028bd2a8b73fd43de500f8ab2403aa2ccfa3089e1fe4353832aa8af1a6c34f8326a8135024228543383f60e4412342018402013419553fd87ee4ff41a45425a84a2b542e18c38a84b17242dd8ad6865b013c196540987ca04bc02481b491f30bc41de82f311f1501e1f28d6906520c9c0f28db8a8034bfc2d7465b83ca196a9ebc1e527ad4fce229801b0d054fbe057802ca7db0bbc2038356a59f0bc4967535d8ce252ea807c2f126b9133e33484ce8ee31dc480753e5839626129f1c3a70fcd4f5e0f3823ca79b434487584871e4d4f260e881cb1675336e0e881cf19b53576351844e971b1a8c6ae431989aa2e3218ac31906294c063e182ef26010cb61f18049009a0cb29e3c06900d639e29dec1fb296d24160598904a76b073c4a953b3a26a50c29d4c5f70a593e2e7c48ef103123e2a7c4d0411dd2062c7c4459b8c52166a9d3ca9b28622b4a9d2c62119754e8e16e948a843f0e1c36f821ea73f007c00a813ea34b18c40a781c48edb1db48d2539d896e02d429f91ba926f0fb431982cd0792092c67c892f126e217496a880d0e5a0bf4209539b87aa36729ccd18d03454e5e0e38aa4a70733e46ced1711a5d0d768b887ce8447055c111835c843f087c1224d919b3a36423edc4030fb533b63108ceca70318840dd537d870a085c2318c64a6f71aa43bd537380de46429b8c3e127c536760a28d9c9c170e44705536b816e4d5e09181b48ebb45843ae8600884b18fc2858424a6ab082c02581a2a69b0e3c100823c81ab035415e523387a648ca9a3c39b034148ce3089232a66f1a843bd532d836a1da407d891ea5e3188c09192f0a3df054c8f7488f911e324a995c3cf06ca2894992d15124014c763bb93eca6370e345635231829e47a23edc38928ad06f61f381bc84c70fdc3ed4103820648c20d7c3d104c60c1c17e81aea5f71adc35e874aa5f3012c14452f1817206da976cbb306ca2ef2975c3cf0f9d4ba63c585570b5d4b96310905ca4131b4c90452d987ea0ff461252d584960f443fe4e2785ca0d9c71347d187aa1f42968c6a5048d4b2e89a87cb259321743fe830304e54afe8ba86ed24454a6612583d910ba1ff417e8dd89afb1bf46be5295870a0d62054c0a905211e6e203863f0f361c943f352938f224a9a945c7930fcd239e4738784a5130f7c9f1527d86ce0d1a93dc7eb27a149e61f993848f3718fc341879b0e561f9a3afc79f254d0be63af855905f149ae17b8358861b0b941864f6b8bca3daa933c2cf042e1014481513387ee44cc1a45265873608f2927c7690c1e041c48f524988020f7c167924286270ffc18947db8c5e1f6a920c38507be0b6ca30523988d212aa918c10716b148be1ea8d2ea4571e643df51eb87460b8c8f552238cd21cca0a4c14923d1487e17a835aa4331c7c83b52158c62318270bc4071c2d10761ff837d0839484e3648682a4231b9412251f1841a030415c4c27880e1e4c3f58c26a3df0bd464b51ed87e61c7c31793bca3d70d6410682aca3d30fdc3c092491925471e11182b8a38b1db480751c18e6e1f3a8d4c69b0ef51dce3b987c0a34b1dcc341518b886e10c42c1517f808e0114192472d879609ca393c7270e59457e377852ca2b70ca402583269bd308046f4513d89b644f4a1851578b8a30fa8a9c4452315) (ReplayFast.packedGroup 6 0x3fd407580790dc61b1c0c081bf092e05440f293b11f4608dc2ae906102d20c247cc857b007211c403685190a363de487e81c10d7a000c9604039886200e20dfc00f0f521e9400281ad002611cc7fa80eb00f23cb476e93b1046e157477c816906123af42bd81be80731e2c2d380390d0506fe28c851b0e7e3d0a0b4c33906de21cc0b4914311d906b688590ff092e3d12009c0790f5200142398ff501d60ce437183070d2a004c989855d02d20dbc0c08e4682d321d4439890722861982075cfdd1fc2125c768408589ce067c29b8ac6807312e49344013805e01342738f5c801f00143d48e771cc6125c6524005886211cc37186c70f52206c002850d0072003c1db83af0f8a0f043e38cff0a161a0c9f98ea303ca079c27582911b1236dc1618e9704de0aa44d5400f8072001428684731fea01e43d687a50f52003c7538d551cea33f40c080130bea36d46518339006207047ae8de1046e361a009ce751aaa060475385ed0bf60804026819f1a56161c664400f88e600142868ff500f21eb43d286c70f52003c00a8201009a013c009847109ce067c10687990f2208f416b82dd05c202142518fa7037e3db2042cabb15922aa40b48e4b00bb1c7c727400f8bea003a009c005007211cc2868ff5103601e43d687a50f520804026804f09ce067c02e8ee7207640cc7d88f6f1f0e3fc402b830901d607744a3801280bb08c406f4039800a14342398ff5103601e43d287a91eb6335c7b08f4d1e8e060402e8eaf00723d4c11685f51ea201346858f488073206c3d48f5b00f211cc0028ff51e9a060466a87a51ec2335c1068339001e00bc0278f5d1ea1003e2848ff50dc61eb43d286c70f524c4c22982a709d2138c934913b236e0084285808480170c1c9c4884710ee4d8a002c7a90f4a1b8c03c800b1036003c00281ad00b2095401892bb000a1ea440d82550f4a1b8c03c800f001600e401881ad00b2175c23993b109ca07de5c79388807300143d4881b04aa00c43d286e300f2003c00581ad0072130402c85d7089601dc4088815103a467443b938909ca08dc0fb88b726c60bec1058261291a09ac2428f7b0a264422135c5d30a263dda12acf5b090a3d620fbd065090a415a01cc5d708e6114c7d1802f09ca4e24424835f007106b68198485205900e6017805900ed001600787a90f4a175c37180790016206c23987ad1e723abc7928039046e13941838695007607e44228847103e20a40d6900308a6157402680051d7906b601d84c109d63d04137948d09c6328c6528eb1035a3af402693130a2249a20d6c569000b06b400240399dce1b0c7578f3908e608f477c8d7927623e8c7a0855d098213a4271826b04aa3b440fb8ebd112a44ec01c83090aaa099c198840d1d6201a40d18166881b337ca46881f10a1099e8ef901483ef328c65281f724d109562c888df0672214c43b9199266607442e841f79df203bc2d5841103ee01a40b58331104240520fbceaf1df21b0c9b38eb0801f1ea40fb80788017206c239822d046213942eb800b009a114c15384c1001e07de0c781931e71003e007803527122114424881f06be07dc02d807683ef00d482b8f5904ce47d403b400f9df23abc7a081f704ce00ec4228f5d103e0cc4a468eb126fe1ce47a1400b89ce128c12a800b1d7a3abc01c803f1eba211c0079350801700d4005938884ab3ce486f8f9b00b6342a007c3eb108e242441488410d2a08343be800b1df23af4757840d0ad2208c133876b001e03ac17586651da20d2497f886f052a09543fe400b90920d7c42388291a063e5c411800b1a15175e8858f45090a43a22e9d057205a43e487345538aa6174c86f848121dd174e242849721a9154e79c8f2d08fa3c92273c4e71e72063475e44e7832a06247cd44e59dba405c242900689470c141838fa0893f124401b903320ca07047f04171a15e124486f414b9ef612447b9411382263c5c79c84891e59044e0898497092242da089d0c3091a43ba04ec09d1e7211ec861409d88ee121478b40858c3e225489d85ef0bf2154c3ae939307720ecc1ab87e50f4101e603c847329aa1eb43d287a9214242443718085009a013c7c88ff91e0e00fc242884921060d7c7fa81711f9902162398e051e0e125c242908d21064e846e8850d1fea17d47aa909d1ee23f34810803100aa02140bf80771022203c8ce814b03ee0a6427240798f5a1ea478387a90f5a535484884a31f9a01e4841817f0f4a428437186e50bae174c8d688ca80f31ea43d68e0529aa1e9425190911f9a05fc24f88b50bea40848e484c100ae1b8c089908d274237442868f55213a3dc4018808500f2204440e809d04de09ac272cff9046e4122089c7a90d8e1e943d686e329aa128c24f90911f9a05fc45a91c90a5e044c9898e031c0a139427c84e7213a49a428d8737213d1396a6a86e3093e1ea43d287ad094642447e6817f116a4c4c36391c9022615ec30f80571c0638147aa882b0062139403c85a7101e11c494f806d0a363dc49bc909e822742447e6817f116a4c4c30f90a10bae015c2188e03033e3e4444a94912276256401980eb0bde11c403c920900da204499488270dda044c411939d05f632a47fc48b5a1420134027832b033e3e447fc830b157d175e2ae8569262601347c844a3a9aa1eb43d484a32106127c7fa44a3a9aa)))) (q (q (ReplayFast.packedGroup 6 0x22d611b8da300b209fc45a8cc680cb16ac01780651042231c39a8da6918f20843ae805925be21541af87351a9a05f448b82fb118e175470c48c7904232a413f8ccb116b00c403b48519b36364c6cb8da51b4d019601785ab0eba1acc41088511b4e34cc6d586870e82015c0be88c70dba23bc47a91f906be01942ea88b4918f124c24388b58a36365a428c8210d66016491b914311de21446a78d4d256a1d0424984870a363502410c7c71041214602c923710aa0d7c0be807f02fa016491b885506be175424d84871089146e36781bf0a3521167188e111cde1b3c0df475d846e324463a8c6d0eba208c64c86cf190a23a4414c4831919208e3e38735192a208614090c68ebb4a748a188ef0f8e1f140f281bf190235bc031848b190a322421986830d4a325439a808f8a163262017c5ab046e00bc0478c9118ea31b465086b725fa1b4c8a181bf11de32048f08c8c811f10cc3e385fd078617cc2f581e5011e368c6998db300ae05f43699209037e1aa46c98daf0baa367c3ae8810811f023c3698e871aa64bf40be885506be01fc24d8e728bab124c2ea408f80b210cc3e387c503ca06fc34186850d52023c41086b700b20adc36e8d3d1aa235143ae88f09043023c6a48e151d0605f401b807d103f2044733875d918a32fa047c08f0cc338542f7c4911ccd023e24d84931c2100be2d58237077a0edc1ab802f037e174475f8661011e324463a933f1901023e33085ef011d19863e287c31a92354c6a08d3d02e21e842c68465255e018a2f7c33902fa17bc46f92fd1c6917be3e287c310a62154943835f254201f42c680370f423892047cda31a66365c6c9817d0d163df2017c5ab046e1abc0178da318ea34cc6cb8487011e203c8fc88791b3d023e0be848700fd00be2d58237005e1b347438ca11aa6391424392fd02fa023c42a402f8d5e3afc2d58237077a0edc1ab86d9005e0ce46368d491a82121c32f85ee8b2347e4805402f8be617e42d886af264e450c477885310ee19a411b87c70eba17bc2c88295059e1c2c01786611922326440ac735192900be357802f19224ad464a402f8cd21abc0be892d005e0dba3aec6af1c6a1d749668e490f4639023aecc850ccb126c71845918d5e4c9c8a188ef046e16442f7466182fa121c1b7809d05f632a2017c2fb005e082a2f7cc6d1a92121c9668d570f4635422c8c59108e64a922c8c5ef0b22326473f85f5890e02922c8c7c30e3e308c2c88c188bdf2edc5dd85918b2217b67338487191916ae12286df0b55174e714847b194916ae0f283bd076e0d5c122869f0b561f1c3e281bf0ba61a0a2ebcd8f1a7237ac4748e008ba710cc2e886e50be617e421985b9077a0edc1ab87c31416292452987811c0236cc19c8d528ba317446468e3108f638422e8c5d11902121470445d188ee124464245ab8f8e1f142f987c30d8e1e8462386828b4f1d0c70c456999b6468c2a9c1cd038e2d0228dc50b1c19146639e8e588a131e542d744e98e8e38b223cc4e908f2120c70844e99c62123c70444e78e7a3a8a272c7391cf5138e36985ad0f41128e367840c893f37ac0338d8e881b1cf46d543098ec61be43e4426b8e8e397a12acdd70e76371a100c73b1b861b3c6eb41c18f8e1f140f281bf0d06385435480411d0506fe3e387c503ca10c43558682835b1d0c6d3419f8e864b3474841718d6a1adc6cb41698d9a1cca0a5c7471b35044e3a38e5881d7367c6e5929119dd027671a8e1508f63242042c68b0d123882031c68b08f249c201cc3e10369003e2b286930ed5002e25b91a0800b00dc34784428007001423980790f5a1ea400194c52186530c79c40038f5200140098113013a000c03c87a5001e002c118903309223b9a009c09d02e23c92005c7a90f4a01e40028003013a044c007850d0026067c7a28ef91dba010c0054013806e12440a5910b20663cfc1168811202e46749c4400fa19e40a478b90af045a14348008f73006a3cfc421938880071ea43d287ad00f200140078473002600e48678003046e0274a628f17200242bc01a8ff500c63d72001c00f216e11cc82980851ee6017c14c809d1e2e42bc7fa8fd306720704108800326310216286809d215d018e19c8fd280731ea43d28079000a003c0098473092211dc01c8ff51e4900e63d487a500f200143d6800f002611dc2488473010a00e411b8113298a3b447928ef90a1a0ce40318eb105320844429887706e2104477c40858f521e9403c8005001e004c2488f4480731ea43d28079000a003c00985650922021418380391da102163d48edc8027083423990c3221643bc04e8f3921be00dca618ff50a1a3f840a58339093e3d7411b9016801f14bc089400588e601e43d687a50f5200140078013010a442c819822d0aa63ce480b8ff501d617d40be8057009a342c7cd408582d211cc24b8553035a067c7fa80eb030202120cfc22d1dcd021624b84731dce3b7465785f5060e080402680851d7a067ca60924482d311cc87790ff205e08b42a98f2d28ee05447fa8195271203ac42480572719004e00287a90026154a01cc18102d1004e00287a90026398473a84971945004e3d487a5000a003c0d6801308e63fd4075807900723ce4877901702fa4ec411b855d20ca05a41848f9b0af6146428d873f221100e63d487a5000a003c0d6801308e6) (q (ReplayFast.packedGroup 6 0x3a1c96f885508b20d7c02c80ed04fe331c018851c81db3a1c65482fb031e245a002c5f3000a07942f587c70bfa0f0c0768e150862482471a84e301da38540df86cd1cfe17cc00281e50bd61f1c2fe83c30862482471a8059050634740198fe885070a0c6798069037e1abc07791ab01164e5466340ed800a10e401b86bd0bae399c6838811118a10fc73d868f0cd603b45fc8d1c887f1f1c140871117f2130421f8d1c8baf10e42eb86bd88e63fd404e45d79d0600dc2eb8cbf1ccd175e02c85d68cd700dc02c827f198e135422085d791362064108c18f00f9001602c87c50f8619a435286a9040a1aac1018e7b1d06385401b82111c6a02743618005264e0cc43d0858d1cce065480c42119c2a3a0c02c87c70f8a1f0c7fa85ad08e61e841988005264e084435e82950e6639fa002c037109e2154462835f0082001403e8d1d0aba173e0b6905e8a3b38d403d84e3890a399a230c6df03ca1a7c0b88237099e01943e387c5037e1a0c2308e09006e174427187a91c91138e6cb80591c8a523c96f44618be60edc3e183bd0bf2138c23d851d06b211843728a5314161e042d78a4888c336cc6ef83c1076e1b9423082bb1d3e0a6c4ed451d89c611ec2f585f90f521e943728583148a39dc2b28ea889c7138c71287a91c51138e6c992df10aa228c8098e10899f017c03281e519221a7c36f81bf190205c42678ca10f523292267cc8518ea0cec96184390ba105c63e387c50866484a02fc065005e1b6c12284cf02e231d46409259190a138c02f8c671046147c64c44e3a4b2321435b87c50f8614744779143246e4c9c650833109c514763358c8c82e3133c36d824502e2016c0b984870d6a173c191c48700b6197a0b8c4cf0db60914032802f03ca05c46c98e0900b20c8c96f914311de175c24c8e0d0a16387439a851c8baf1adc2e7d2b50a3b208470c43239c121f143e18e250a3a16b43698ff50d0a1e842398331042905c636d82450d16124c19188c511e21b742bc86b102e220846d58da70a161d046cd432380ca0c8c249868b0bae0d7c47a85790b9d175e03283230b9e01640c785d48b9f36bc65f8d9e8647124c34587c50d52173c35986dd11e223bc47a88c522860d7c96d92df0aba1dec1918d05031201fa2e7c6a909261a2c3e385fd0f8a0f0c2f985eb03ca173c219868324121abc36e88f111ea23141af92db0bae1574191877a8b9f124c34580371b2e15e447a835f0b9e38c22ebcdb31a5201640c485d48a3b1f1c2fe83c30be617ac7128e0908664822267c0650db609142eb86e710a200bc3ae80ef0a3a133c42686870d122084748484d8062121c2bc892111ea05b40ca835f109a4e1c0348cee90a31d742c088ca899f1b6c1228851037e1a1c3448cd11d2209fc27c84ce90a3019436d82450bae1b9c3ae851d090e496a28ec4871b3e06544288031196609fc5fc8daf0a3a2432428cd9f032a22d449082810d122fe46d7475d8eba3414019882111691d76463848700b606fc3ae92c5090e00cc68c8d15261234a4366873b1a491d76463885101ba1d72465c4590d56013c36d84572762151c25548c7832a062468c48b59b3e369c0ca86871241214624393068ebb00c40198caa8dcf175c36d824500ca31d40df8c8d09064c2465086cd0dcd175e0df86db048a175c64286cf0dcf208c64c45d78db6091403281bf087220842eb8d971c72016434387351c7a1b343738e448baf06fc35584310f8e17f41e185f30bd6079490486cf0bae3a7c39a809a8baf06fc36784390bae3a346d5868700b21b9e22a849b1089175e35584390e6a1cec4288e5525be4e8442a8ccb06be00c473585cf8936341a032c0651bce06fc2e78deb0d921b3c12285d71be9173e0328de7037e173c36f8df48b9f01946f381bf18fa363c02c86db090e091435788211bf2197c95a40659b1e01946f585cf1bea31f402c81728b9f31f40328deb08f6363c11b8dbb0dce1b142e746e79b76363c23085cfa66a37f2230c7c70f861ccc14a846080cb1f1c3e281e5086601946fa869f242501966c781e5005e31f402c80651c0210cc36d82450b9e1b3c2ebcdfd0e6a20846fc45cf8d161b0463e842900b2077c3e387c50f86079434186a50d5237e46ff85cf0ea623c447788e522861b9c1098dfd0b570a54399406588661f1c2fe87c5078617cc2f587c31fea16b4369920908e61e8434286e3066208546fa402f8b5608dc0178c7d1b1e37d469c80590d6e019470085d70eba379c97788f506be17540bf8df08ebb31f411b8df50bae01643e385fd078617cc2f581e508621aac9048deb0cbe17cc0f284310bd61f1c2fe83c30d5648246f58c7d046e37d42eb86b7116a37fc3ae8281256a37e245ac90d1be11d762f981e5086217ac3e385fd07861aac9048deb17f2343401994c91be1175e24984871bce37ac36981be80cb00bc63e8d8f00b234e42d582371bea4a7442a914306be23bc03285d7093637c22ebccf71bfe2fe46868033271501962d58237005e37d414080650e8237e2032c5ab046e00bc6fa8d8f1a724a7442788c518fa0a0413f8df9197201942eb84870eba37aa2ebc77d0bae1d7628d87351bf901960188687291100be2d58237005e1d740328da31a92016496f817d10aa0d7c45a8e15006e01da45ac2371b464b7c42a835f02fa22d465482fb122d) (ReplayFast.packedGroup 6 0x17ac0f2805f0e8e1acc6e18ddf1ba610cc352920880bf00340028229045a1f146e78e351cf61cfc21986a51c7e39fa019c7450e82373a017c00d000a08a411687c70f8a07946488c79190a10cc36b86830d4a1d0c64a400d805e00141168c91045231e4019805f11de47e435a87c70e8632543528709010a1304640800d2015017e93880630d0a02146404033800a08b40178829192100be002822d005e138c002822d005e08ac6fa8033114a20649038e66806700cc0df86af25e500ce22c805b005e00141168e15006e00cc40791f9102223147338cbf20263a0c74387a31d1100ce002822d0a3900be00282290f8e1f1435a8487005e10c4355922106461f1c95a803300be1cf472c81f31d19017e3e38dd303e6371a019c7470e76375a017c48700b60014115802f1bce018c01b93ac805f016c0b9802f032a3842017c4870d6a016c91d4005800a08d4017805f1b1a31d40198d9300ca365c44e8d9e80cb367c21987c70bfa0f0c2f985eb03ca01946d992090d4a06b2032c4930d1600dc3e286b3292e0a4c4788d05118a0c6c08992ab0aba4dec6d7403380be001411a8d8d005e00cc6cb84a3037d00ce02f8005046a3634017814b00be00bc63a8d9f090e016c0328031006632cc68284ed0bfe36bc32f890c80cb017c002802f046a363463a8d9f037e27cc6d986cd0819017e017805f03823214414805f005e019447781c1190a019c2c841c180be001411a8c79005e019447791432522319c28f805f1932001411a8c790e7a00ba042c7c70e8e1d0c64481f31929019602f806519021aac002823518f200bc35b87c7010a4ad464a87470e1213ac644408580be01946408005046a31e401784730109062e6448495191902163a38743191235e464a4065800a08d402f8c79005e1adc34580630dba3214245873d011e322202fc02f00ca017c24380590b6d017e032914311de21541af884f118a00bc002823500be021410081be810b084402fc05f031602146df8dcb197e376a042c0850af2126c249873d1089062e3e2831d0d521dec2ae87b11c52044e345849325b5017e297843900be044c0c5405f887214bc02f811382261ec40e0405f8d6e09fc02f826b093a370a13fce2f1af109ae02f849d0e8638e202fc6ab07820ebc2f585f9276224442c3828f00bd08061358747040109ae6e38e2d0d9e1462108c2110932124c7064211842236fc075c7471c19019602c802f000a08d4032849b0926121c07541c189ce146c724418b8d0e1a247488e5d1b4a3902075cdcb116e2112032c02f000a01940c587b11c5200dc075418b805e01940e088f506be062c108c0370cc5062e02c8005046a00bc032818b11de22dc9488e1d19ca147c97a8e08838302142bc418b8d6e01646df80370d1603ac6ed86dd0d1623c447a88c506be4b6c02085d50aba34240b6804b063604f407781771a6d03ae34587c5063a1aa43bd855d088645dc2bc4065805e001411a87c70bfa0f0c2f985eb03ca10c4355806501d6062c9048ddf19ee376c3d88de2831703ac02c8dc325c2376c98f81138d561f1418e877b0b0234242828dca81d723d41af807f0322372a032c059005e22dc032811300ca00bc0df8059000a1b34075931f275609ac0c5874319ee070410888a10e8e3302108c7471ca9070635587c7063a07ec7488cd109f21c420c5c02f00b2019432f80eb837e1b3c274406580b222dc0179291037e019447788f506be4eac07586cf0316144c674418b805e016432f806481d71aac66793a125ea38f2032c059116e06fc3558431005e001411c82350f8e17f41e185f30bd6079403286cd241238f4737890d0f4e3a6a032c74300b222dc94881bf0d561f1c07586cf00ca07cc04d40eb837e1b646d28e8c80cb33dc0df804f00b21b648d385130aba33ec2c08cd901d633a40c587fe80bf0c6c654402f800a08e46d18c91046a0e4402f8d4900ca03b470a8ca9005e138c71a40ed8bde3242032c3910472324402c82351b9e1f1c3e281e500ca385401b807b1022203c4629143116e39fc0768e3508661b3c34186850d4a110473d84cd0a163942076d4c91ccd0196654802f1c6a23a40328e8680bf00141c8839b0472368c64882351b9e017c70a803701da17bc3318433192201643e387c503ca204440788c5228622dc73f86cf0d06070434282051a3a4b6c077935281db324470a8da31c6a02748f1405f9952017c032c7ab1d11017e6d1802f1c6a3a1c02f8cc7006227cc733405f805e38d4355804f086201640f2805f122213b47338473269e15740c887fe80bf373c728848124be33cc034808b005a03bc68e8033238500be0df8dcf0d9e39fc0178cc7050e1392017c1bf0d9e39fc6e783c1075e02441478da50e7e3942002c3b7077a00bc032805f099e11841228da3000a0d6474380ed1c6a0a04027827f0506084468e427f9d0e4b7c42a835f00b209fc66380311cce065403b428188660014743833b0f8e17f43e285eb0f86079470a843f03fe0a0413f82cf0d0639ec2818cc70d9e13545dc8e7f0e3e307221fc0371d0e4b7c42a835f00b20a0c68e81890bde01f2141cbf90f7908460c488fb122e3a0c17d946681db019402f84611b46133c0178245000a3a1c96f885506be016422c80ed1c2a027401b821081db118402f84cf005e01941228da3000a))) (q (ReplayFast.packedGroup 6 0x1ebc85690ab084e10d4220819f0e12003c85444278ea612442428433086217042e388fd204608b47fd80350d2a4e241838e1e850310c4219800d04d609fe3da801284d75184242849b0922429a133c47709063c3a100c5830c4204da0b9c17304fd00362198431001a0804a38843f1e5d08062198431001a099c23b848f087e3c72007c6fd14c1003613382110cfa19bc219800f0b1a003423b85c10882067c53087090dfa3c7a006c00f0cee10cc011843128e23cbc1358281066200340cf801300061ed41008f370f020cec5398ee31fee4642006c26b042219f433787091e62003433e866f0e1210dc21885830c423cc437e8a6103962652140c26b0cfa19bc1408a13033e284438486fd1e610a06218843328e23cbc0018431086651c479783851e0209ac1338f350d26003c78d845d08b63cdc3a982810fa61e144878915120e215c3b59237060e3b8c1168ed8850310cc1c287bb1e36003c79b859704d609fc29782110502067c5378a730fe218241ff864711b6237489891351c5602144f089c3042e0b5493382571a4d0a061c287bb04220a0417087f085033bc419186770cfa1ccc799866f0e721c24798426b886210cca388f2f04fe14bc0078267042210ec135828114c22994314800323a63cdc46d87812262284471589df081b0b5c191c0d126f90a0629f827e84d7099c21d827f042209ac29f8a6084d7099c79a856b0ac215b421d866f086210cca388f2f0d26003c78d845b04fe14bc13585d10cfa18a4009800323a61ed41008f3711b623743a988a9226a0a043848769010a27dc4e082dd182d0a0675c855d084e00ac00e863f22c213bc31184f11e6204e409f8ead0dd205b417d8087096a220443d88d106e6075c49c400f84ce003c13f8323050229a421d853f14b50a060078431086651c47978433086e18ec14043238cde003c218843328e23cbc33e8437033e160c2f287091e620c8c2d787a91e71003e13382110cfa19bc2198477001e11040cf870906463c7a007c43304ce11dc2478f1d1e4210c421b800f0b061794140c0030b5d003e219826708ee123c78e8565042229bc2e6896107364c5477e8a13001e28c4170840c801f10cc23b848f1e3a10c41b280031e461d4c19d800f1dc208b476942678862099c14082e11dd51106a548a770b7a29ba140c4311e1a10cc78484831e1e0a0421fc7af002510d6219843726810a0616284311e1a10cc78484831e1e099c1cb8211050216f42e38a77081b18ec2198437262e16ba140c2c50cde10c478684331e12120c7878267072e19f421b84230f523c54140819f0b061c242f28f110b5e163c191c6fd14b50a062188f0d042210cc21b8a6f268252a2133c4311e1a10cc78484831e1e08440018f150b1e0c6c2e6828108623c341338eeb0866004c78484831e1e1ed42088200863710cc21b934114ed06b631e81ac84cf10c478684331e12120c78782371da608c476f823b1df6064c00980030f5e3c5476a833b04cd0a062188a3d12ae17042e38a35146233b4a55421188620c6c108848508ee10cc2e8817318fe0a0218ec48f1e39084618d8173086210cc2e8821119060a02108c31b02e610c421985d11372124410890ae863710c421985d104d609fc140c211002509fe219843104fe3c3478d84751e4d09fe219843104fe120424690a484ff10cc21890b108f64342135c433086226e46454211886a10dc324864b0c0105ce0b9843308620814784847d1e15081624484771e3105ce2488172840310cc2188f131e01070630b93ff29b106fe4048748835b10cc21b94ca833f187c8c54173886610c424b84852145003e34a8043244a003a03dc055093201ea0a5c057006a05f403e40ed9f26062483d408587b21bfc30487ce80cb1bb4911870880bf010c22140418c9e1fc2019d2ab22ee4782017c7c70f860acc742400d8dfa295a002c005045a00bc00686d7037e00cc0768493091e3232019cc811c2a126c708400d805e0034002822d190a199471a402f806600340178e2d000a08a46e1822d1c6a1f1c3a18e390d4a32b2017c1e5000a018c3528033045208b40178dcf1ba6371c39a850b1bad00be0f2800500c61a94019822d02960214002822d045600bc01981e500c61a94354804100be08141018065006e3a0c6a48057103e01ea032c06502973944089c7431ca901962f585f90b060194042c7430e7a142c7464065806e37d47418e6700ca1a44955406582da417c463405f808200340028229045a07947048e151b7e018c35285a6808300340028229045a1f1c3e281e508621aac91080631c7a38d439e8dc2806700340028229045a079401986a900c6019471a4033805e0014115822d03ca010401986d700c606fc342805f0e8238546a48037099a015c4d6405f8a5e12b4a2d403380821be4019802f001a00141158229045a37ac71a8dc3010a067a020c033005e0034002822b03ca017c02086ab00c637ac72092cd010b23d41af818f00fd010602f8033005e00141158229010a1a9410282031bf238646e98e91033e23c447a88c506be044c02091b100fe157469085cf1a99021602f800d000a08a40f2806300cb1d1c6e140638f8e1f14219949c80bf0034002822d0f8e1f140f28e351cf610cc36b86a50d0500ce002822d045200cc006800504521f1c2fe83c30be6) (q (ReplayFast.packedGroup 6 0x9a61108eab194a381473b819502d200146c481e71b6e0cec48b8a09060a124469692b71c5108860068e05000a36243e387c5075e0ef436386e30f4a000c3418ea9064e0c1c4f8416984d205a41108e49195e0edc1de94af1fea1efa134c16903ce088472480631c0a00146c48ca5006a1a6c34e8ea91c524e244248899197e39da110c00d02d2079c70280051b121f1c1e087c5075e0ef41108e890d961a0c34d869d0d32515c1188ea90ba63a5c6f1828b060e09a45b94221800a36246528e05031e22420b4c3311c0a00146c48ca5076e0ef46db835906ae3fd411040539c0a00146c48ca5076e0ef4029833102d236dc1ab80710443392480a85b710a905a610e80539c0a32943e387c50be617e4029807300de39246ab817d02d23aac2dc833d0b32305411085d3090e1aec34e8e8882d301cc7248ca5000a36243e387c50daa1aec37188911d11014e0068053004238143e385fd078617cc2f58db70b4e3aac0b48e4900e248246ab8e770dc61f0435383391d12340471441698b4e3aac6db8e050f8e1f0c36185cf10aa330c9b482951aae01a467f82a902d23a8a2e7ce05000a362465285b786be340c73b45a79b6e014c702923710aa228c2db80710b4e39222dbce05000a362465280351b6e014c91b885506be355c0be80768b4f32948098e768b2f1d1c73144658d9a1f143e187a10b1a119424180031d11164675187351d2d140e4788578863338a474b80051b120f042fe83af0bd6335c148850304de0c622c0c5011232479a2b6c00d051e0a2c04591968ad70034202825705de22ec6e081a9075a45fc01693c7238d0ee61dc83ab064913e627c92dd03922c222b0c00d01464fba28ec00d015648b2282d4250a09146e00686a51c7d146600c928c8a0b30ec61f85bf15b102fe9e480bf16a513e60e581d115fd10ce0e581cf150110c61bc9360801b10cc2188d43001913be45e88ae89db1df463444eb84ae0b4c15f40ed8a6e03b467c44e987b606c2273c3fb27bd13361ff84cc86eb0dd48da44e58c5633e226ac3df22e5133e0588288899b0dd49c744b585aa110a251c3fb249511e606882bc88c33a5c1348de288b30f0422c401d803a1c22083c60f0a9e041c8f7432387ba0c8a22ec20b048d116e1ec835d86ba2d9a22cc0050515027623c809c88870f8420d4441879e34ba21bc403086d10fe3f591ae886f1faca1b44358eee348a213d3a5027a06d21b9cd47269504ce059813286e314fc074436d84960b24687432386ea4cba18dc62328d50a0669786fd124a22c426d427f85de101c63942118732068a100c3cf279d06b61ea91651449067e2038e4282e718ac8b640eda396191a011c2d122f90076892870a801b0034052400f8c3a1942006c427086210cc006826b0502067c22087af0f520c6c3e98023045a003c00e830721b611ec85f401d884e00342198431299e4012007c00f086210cc006826b0502067c22087af0f520c6c3e98023046203b43f5822d035a0074108841113de521c4c440ed884e003421984310057413c23d9054803b109c0b9852f086200742c4832b01da25844a489650c1e289431493dc8047109c0068433086200ac86e90db20561d4c96f833b0d82008a015c47b218242fc81286bf0ea64b7c19d802391ce214a00ec2010fa6067c213800d0056008c2188d99003a11ec86090bf1ffe1afc3a980352712210497387830f0a166419881671f9d007610082fb084e10cc218800d137200ac011801d214a437486d9005006e1a4c3a99389108e24243b5855d02720f94980816704fe05f419e894e863710c4219800d04d611043d487af0502067c213821106360dc401b847b21ba436c1b6902b045a0c8c802436d8866436c96f833b11f6214c7ca887704020bec1b6840b0fe10806015801d086210dc1004371886210cc006826b0f521ebc0cf84270056008c85290c1217e0dc47ff822d204a23f42c6859902c63f3a100c20102790dc621384310866003413587af217e067c108803506474e24183884710ee1fc4205818f06e50c6e22082110fe205b42188433001a09ac22087a90f5e0a040cf842708160c6c198837110ea21cc8ce9143064600dc23d90dd21b64b7c9c4902b045a4012191c4330862429485f9015204a08b47ff803527110c6e14081a1086210cc006826b08821ea40158023086a05aa076c00d033e06242138433086203b423d8f9484ff109c006843308623f5423d8fce801f10c4219800d04d6003c13f819f884e00342198431210211ec83d400f884e10c4219800d04d6003c23d819f21820c6c1188237204a3ffc96f8035109e46749c4843f217d0c6e213800d001e11ec218819f218208440b9904f0882110c51e831b059a0b2c4e589e706462d1450c878114fd110e218904f218219bc33e87eb14fe110c85e87390e3e10d485d89e714ee1c2c3c092671431110e53f867d0cee1ccc21a851314ee4df43c08a18888310c42198012833f00342188433000609aa007c431086600341358003086210cc006826b084e003c21f90da801f10cc21390dd042205cc3b1866f0cfa10cc007819f14de1da450084410e16272c37f90d888830d8c33b84330046338c42c82ef2322286419d902a801f19f433784330e12003c86c4427886210cc006826b042219f4337848509220a0483c80130006) (ReplayFast.packedGroup 6 0x17c033404180660b14017803f000a1eac03c804118e23284642868d0d66010c9388c8d11de163c8fc91fa808300bc01982c500f20104052407987820edc8ca8078808720a464240418936121c7184033805e017c01f80410086363463c87ab0066377c1e085f3076e17e46e5849b292e23bc8fc90131b8632bc2d9919506963fba021c005041a0902020c03f005e01040198043014a052c24d8487006a124c7188e110a1639bc0b38ce10a1a33ba0b3c84f233a47cc39a82610b5239aa0a5c7c7191a120c2478c851902142c64c8735192a1a8c0f9407b80b2445a021c0a5008608bc6cf4043893608bc63a4041800a35cc0528005093631c2017c03f02d200bc019c7b1029500be0ba803f006600bc02f8041008605a40c4818b00b20d8c002807b0af223c447788f5233a450c1af87f507e61eac6c2803503f2236403e82e525aa21bc1a3817f1ce501ee0b4803f006600bc02f80410086062c281819702ce05a401f8033005e017c020818b0d6e077c8ce807b11c9065e01f8033005e017c020804302d205d40c580590d6e001c9d686dc82cf00fc019802f00be0104021816902ea06240c5833f06821adc1b187c30ea61dfc36e88ef0f620e5c8a18e9b185e1fd415083cf240a104a03dc03f006600bc02f8041008605a40ba818903160cfc1a08363000a1f0c03d8241083230bc1e784131112059c5c982cf17a2094c43e4167849e21f203dc6b7000a1b7447788f522860d7c3fa872104a639646bf803503f2236403d81668317366c39d8daa831305d40b48043007e017c019802f008200140c48d7f1b561a3402c8214831305d40b48043007e00140cb8059031606243d58d84832f05a4017873b1b35062e358800500b24c9c8a188ef19ee06243d88d8283131a3410a417582d200fc02f8033005e0104644873b193105a602f8c9100be010c7338e510be617ac327864503225062021c05f022639447338497192101060208dcf1b8e010c0208dc71b9e00146af868d1b1a1adc38a86dd11ea0d7c477914311e246746e780051abe1a346c68c79006a1fd403d88d9257207e20b3c3d910fd052e002868d0d12360a089c18b0932126c726402f8066017c089802f1b9e371c02180a4822700cc02f811304aa373a089c041007d03ae9d9888a8087126463c40418be617ac3e18419008100ce02f8033008603ac72887451cf503ae0218747022501e603986d700f1010e16280430f8e1342021c00507820ebc14488f708b100ce02f80331c2a394405284891ccd00ce019803f0e8e383400281510f8e3224249804304c21c3c8a284c11cba333446288f119ee1eac72f4043892600140a880430f8e0a9446c84c110921c2444c86a11cba32fc7264079870a4642033c2c5000a0902019c05f006603ac70a403380be00fc01987430e8a3942019ce551cf6122c3d8800d1cf600143e387c50d5a3a4401986af0d6e1a0c0f38da6806700146bd8043006639aa02fc7b5007d014e2f585f90d3a485c229403f80be392401f8e77090a329201fc03f1d12017c724805300ce1eb4755858f1ced019e01f8e8900be392402980791d46052c4528857046636dc03388b70476378a0a5d227046636da03cc03f1d12017c72480530d8a1f1c3e182331b6e1b0c0339227114a215c2d58212807f017c72480051b121a3473b8483007e117c755403f80f23a8c02f8e491cee014c24186b5000a362434687a70dba3aa447888ef233a47e401f8879229234b46ab8cff032e03bc1a7806902ce16340ba8ca480f3017c7248e7709061ad402987c50f8601e46db86d102960d343d387a1194a3aa42c68175255e24320a5c00d0f8a1f1c02f8e491cee01e46db92210da2079c24186db00a60d8c2f985f91d5616bc2c787b70eea1d8c3b686a717ee312c71485630ace247c1728385182901e624180051b121a34033807908ce3aaa03cc067000a362424186b50d1a15e410a88ef066247e4232405f9cee01e475585f3076e0ef42fc81691c52017c6ab85b30b2632bc6db8361068630542488ca480bf003403880791d5605a402f8e890d921f1c3e286e302961a0a02fc0051b1238a434b804300a61f14359848f00660a4c8f08ea91a5a23c418f80ef032e23143ac805f008a157499b831882d305a43648e89031201e40b486d70d9236dc1348ca482d301e475581691d1200146c4868d0442525c478919d00a6329401a88d904d236dc0f38063045e1a8c2304269800a36247558e890d1a525c01a88f506be535a110c1691d12062624d8ca482d3003403c87c70f8a17cc2fc869d0d761a0c23885b3029700a4029839b070a058203cc05306c6052c03c8e88829732940298e771fea355c0bf80051b1200d424d805700fa0d7c47a868d0af21b746db86b11d4608bc28585971bc5014e0028d891c0a3294029816904423a24346818904d239247fa8e771aae126c02b814b056e0d7c6db88f524a61b7412386b105663a8a134c0051b1222440ca8e76831300146c482211d121a340b480531c0a329475586b3067209a47248487112249c40b6817d031223bc6ab8d2d23f203bc416817486730884182c005048509a611087b91d1205a400281e700c63fbc350824705661642110c2210f7600341108eab194a381473b8195000a362401a87c70f8a1a6c134868302e21b2c72492a31b6d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x163c20b840300be07549fc81cf12d9075602f858f082e07549fc84010b2f073c4a141d58b1e18b467c805f0b1e07549fc81cf128907564979135082e0ffc2cb89b128624fe4506894b287607544c04597925e105c1f482e525aa4fe40e7894080bf105c2c786090802100c316805f139a26bc4d583d519f224bc89a87cf1a5e26f4a1d81cb093d017e33f86710e1619e420b87df0b1e1004201805f1406274437f8a4e80bf1d8c20b840107fe100c1f4805f0b230f6450d89e905ca021420ac24b2405017e3168417082a0fa433f8681010a247489887d70efa017c3de458f830e105c20083ff0806271c53d8a1513c627f431982e507aa128a2c5c389294915e637f86fd1379105e32b9243082e4f5a253c1e703ca129a2b1d3e5261626820ecc56303b207544c245639342074c51c4187a89e122a0c2c185030e06440c98eb6830b158c78081851d71158e0c781831f1d146e28d856302ee060c7c045638a363ae40b78eca8a4318dc907451b830e06440bd8eb28a07063c0bb8fc68917508424581c7039a2612245c48b12a650840e4893c89c71ec4268c7af0cb512d633f8671224a0f9c38494788943079c0f5923e893f1bfc4b8448b8736068c942801b0052186430e813e890f1524942861d1321119e162846587364f5a230c6352819117e30c940488b30e146d042db85b60a2221ac15b0b15106631e9292877b006c01481eb03ca0c9c192877702710ede2bd8516875f0b9493e436183fa08f2102c26b296e08141abc2671e110d3e31d846909410d2e21a8fa31c1d0d0e3078882856f1fa431c87910526501432a85e7056d0d063068e94867f0b1c90043398c1a10ec26f42d588020b54896431f88020e5c25a4319804a007c0ef4307a5921f42182c46929410b0e12b82b922ce146c14442b78a1616ba159c6390fda100c3f142a581a22d2a150c43b09ad0a4e31e87e0850b1874329427d8e561c9402b426d84fa0a141e24269a7121d4c42092e70f0d095631f91d6844b494494142218116011400642158f26323a05cc447017213f2109d091221a0cec81941f78a9e18a42ce41f382a6055c2b0400d801a09b200bc00d002d077e0069406832f00346b4418b801a4e620c4c00d1b7105d6006876c82e300343cd4169801a40320b3c00d04490546006872e82970034393411f801a3d3a089c00d0f1d034e00680d281b700346b2409d801a384a047c00d185501f600688ea80f300343c64077801a463203ac00d023d018e006929a80b700348c44059801a48f202bc00d0d0500b6006802c80a718f44ba40438a9e00ce30791ee805f0294019802f0086126c2478c80808738442498c8c805f00cc01781e700a6015c03186a31cd6044c285804280af1b6c2f68e3080a7126c2418c850936014c047811280a7079c03186a309362052021c7351cdd00be01986db005e0c1201fd171193500d637f86fd16e900ce019803f00ee00bc01a823100861ebc64e404398ea00146388c7d0f8e1f141d783b7077a1d8c183832700861ea46504043801a1df419d835913d6010a01ac03300ee00fc0178231000a00d46b9805900ae014c6c14059800a356c6b183c1076e0ef424b8491090a05446b38d6b0a1a142c34e87a902e233741618d7f06b23614154833b13a5014e0028d5b00b2358c2fe85f30bd617e48828d670d3a014c94b93090f523612029c0051ab6358c1db83bd0f5205c41ac8d850676282201ac03300ee00fc0178231006a014c02b87a9013a016c7398e0100fa36ca02dc03500b61ea404e83bd076e0d6400283af064e01d46f88d9f060e0cec5f34075800a0ef41d7832700ea065403c8307122d02766ff8e711b5e3a94683921d25bd01e66d783070a4227c46c9869d02e101d601a8dff1b1e016403c881100e901e634a87c7233a47cc130936f0dfe37e202dc03500f237c47388e312712016c0c78cea80f300d403c8deb1b1e127c0c892c480f300d403c8e411b2e01f69c488431a0d01e601a805b1a062044407919d23f24e2495e87a91d49015e01987af007d014e0198077007e00bc11880530f5e00d402b8df11ce238c49c4805b031e2e3a02bc035090a39046f58d972712065402c8b8e80a700cc03b803f005e1b243d782310f8e1f143d486e30d7645342c6805700a601f403c8df080fb1ebc24b807d0a7e37b203ec19500fa14fc6cd407d80fa14fc72e407d80b200d40fb405780ae01e42488e211c4a23f46c940799ce239cc47e8d9e80ef00cc3e2802f0f8e017e00693d70085015e6f88de7092231f2021c6df25c500ce002802f007e090c0528c910066017c33081e700c637d46a4817d00ae00146bb80350d4e07dc741403383ce32440198ff500c6399c05284911c2a1a9c3de4033800a35dc64880351bea38d402d805f006605b403e8811101e46748fc93891d06399c3d192bd1d0d00ce02f8c91008600ca02fce3509c63242021c0051aee37d41d783bd00864adc1938e83060e2afc0ca8e66808700146bb8df5075e0ef419294ad1a3900ce04e80a4805f00fc02f802f006632440028d770f8600d40218dcf08321fc473387ab0c823a1c0c880671c6a142c73f86b9045e368c02c8077101e450c10982a901b633ca033c05b090a4ac2021c2c500ce1eac74380791c6a399c0028d77006a27ca020c433272e2c22019c0330082) (ReplayFast.packedGroup 6 0x1d4434786db0736196a113d4210fe108161e78579058a1a4c10286db0dca198405287cf226e1d44299853714b90816349868309c618fc1f783cf0af20b1400d80290cb60d8c1cd83910f56104c445888d10121a4404882050fce0e9c0dd8227036908162bc82c50ce2006c38a874d0a5e038428f84ab08a608140e88a4a8d271a0c3f484e28d2344d442e83cf1a5e26f45c089dc89c707ac0f2826507ca0e4427183268d070b740b982c50d060b5c33e468fa76a28e2335c0d10cd51a2e51c853514511a1e338867f0e1a15e474b468583a2278a341c9b5130a025c51440eb87de074420980eb14b91a060e889c68cfb27544da8a2904960f643819275286119de33f86790ce21a040e881c90cee3604a108970890f07440e4848714b919de1e582c507de03ac209466f87b250c438193d484df3abc1378f408cd7079c0f484091cf9199689884e48cc71f0c20391688cc318243cb465f8c124f74512465785ca1ff2329ce8f12390a461f382908bfb05d42fe464b80ee463a324c5510c7611b428440d5843203522fec62100ea44ea1a8c35306a20f122f9c57d195d17be37187728bdb1c0c89e45d78f76000c3e045d585ba4fd22e9c2d304ae31922e8c63d0ba105a6202816882cf0dec0b341f78b7607da136c00504d902e631180b884cf1214133414986ce05222e8c15b0ebd169e20285a68b2f0b242cb431980320c621bac3ff06e909fe1bd827e8b9f18cc8d240db8766036a10ac7e9042916de3828d3e8b570f4496441af84de06ba1d0c3a123d516a6164929880b70b5c02d4169a23e05a20b3c40502cd047e31d811e865b357419643bb877623e22d3c2d72885166634c92d08b2f0f646ec409d86f602722c8c8e12811163e34c8e36862b001418a458b87264c722b9c3f51c4d13c61c3922a89a30e3c6f440db8782036a267c53f0afa4c840d481a708de1584016844b23ed128625b853f1a25127e2a883048917100c3f584c288cf05cc4ea420f87be083a21ac6131b92222a1dec3e7099d083e33f867103d20794144820f28f10d1e1729230867b05cca698984844b11a4112421393aa1c7c51f413982722612100c7670eca199a0fac5330149077e1c981a083b30ddc68d417b83ce07a4162817a83ab15148df4173839204e609c81cd127904e60ea8139130205cc001821282e7196c0b9899707261e9c3d5833d12f905ce3be83eb079e102c0f28e0f091625f44d0836505ca119c2098889226221b40b98347134e1e440a7899a83ab04e44c083eb079e102c0f281d51c1e122c4be89a106ca18242338413111644d4975846505ba127a0eac6710d02077c3bd839309a207644d3813913020f3c4cb860f03be1d8c3e686710d021dec1c981e903ca1efc0fa82c503aa0f8c8938289171a0804109c6e5131508060f38213123a44c4649899b0b8e26842088655277e41fc278843b132107d609c8981079e265c30787630f9a247433886810ef60e4c1f581f50401077e4cb81391302077c19e897d07261eea19ec3650ed20e6c85041df8736076420581df04cb122c3f841df83b2269c4cb860f027226041f583cf0cfe19c40f581e5064e0f8c0ea81df13421ef438586db093e4bac04d891d124a24a441a9131101220345b38751082618cc38a852f067a518c0e241dfa5ee07664cb840b03b21d8c3b4897d07261eec3f493e5134107664cb860f0ce21a040ef877b0726077c09c898107d60f3c3e6891d09a207641c981f5827226041f583cf0cfe19c40f393d705ae0b744bb89710e16127c1258e8f2071077e1cd813913020fac1e7867f0ce2079c0f587cd123a07641b2897d19c625c40ef870b093e40d20efc67f0ce20794199833b203a21f4385826483b3080416293d682730f3c20581e703ca0e1c21a899b07de07444d0848b03b2383c09c899683b3079c1c38435133607ac31881e509160f8c0cf8e0f064a0c9c4d3899701f61d8c307854f0f9a24744918835226222f464d8b670ae61c542de859313160714060854b237d04e6318860f027207444d041d5858a009a09cc1e7070e102c245819f134e04e448e913119361df42508cf912ed04e624f92ea804f1194013805f0272122c0ea41d78f5e1ec4a5241d583b224f40eb89688273009c1c894a503be19fc33883bd0e160e9c17d81e7003600a40f2858b0f5e1ea419591b5027215740ea904520863fcc82386950ea61dac48588030dfe07d20eac67f0ce21c2c02f81e703aa418c04d901f03260cec4a5458b8cfe19c41de870b074e017c0f380210052412483981d51cf246d43cc816283ab1bfc0ea41df877a0e9c02f81e703d205ee56f8186804f017c00d80210052009c2c5839107ca52940ef89050f5e1e942c78187094205849ae8411213a42447e686ff02f625022c7d35d20ca412483981930dfe25022c5c05f091607340e88968894f0b9492744178c561f620eac9b512820da44d84187830e26ac16689d4830f0b2416589b480bf07ac0f28417074e017c1c68327233e162a02fc1d500be105c20083ff08060fa40c385910c66129c16489af138e0f5467c86092789129e20b840113c6129c2cb41d580be105c20083ff08060fa433f8679030e0e5c39994a50db61b942c8858f1356278c4ec860903a9164653d8a030b2227322c7d4a50e3e41dc3d7907483ab14dc37f8bf480bf)) (q (ReplayFast.packedGroup 6 0x22f44fd810b0ae10ace2fe86310cfe0acc3418431028e25ba218c2910bfa19fc15986310d06053c50e83ff02861484308868106fe3eac1d4843106b51a0e29086110ac10ace31885210c220a4421882b28cff148425a85bd014917f625a80a50cfe1a0c31785210c22071c33b88b903560a44214842f0b7a192c33085710286053c3be80fb0bfa0e640cc467f8d02334c34286830a4212d43438a43132616f430e867e8d0f1a0c317867d0b091a16340860318891a0e31986810cfa0704669858514b11a063f782908cfb0a443f7867c8cff0a442908429085e4acc07d85710cee22e233ec52f0ca917f61488521127e253408584cd128d10c63be8660852317f433e8a41038228cc317829112aa148425a8a230b7a10bc216860f0686198c32586610c4e24bc4f681430efa281c67c843113ad19f6290860f038217f451984b5144616f43188561029e08545034677885e10b431788a88a7b183c2b842918a4207042fe82911465148629085fd0a7a290422f8a2e8a43148433b467999a6298a330c42f0856198233bc53d14e21fb431c81c114ce498429786510c36295431885848a7b17f4a278a2f0c6e07042fe8a330c5e1c4c29785850a7a28aa338c6130ac1192e317856089df183426c84ef0ae11616214842f085a184c2c2448794aa32d44ad41c1a842070213bc429085a184c9ff9430838315242fe84b504ee07044c342778a9209dc2438a63135212d432544878fda4fda13bc549090e09da0e0ca23038228aa13bc63304ee24bc41b83fd0c6618d42a292850bce1f5c5b3877d0e2a16cca3a91be8b0b1bf49564561885e10ac2b041a9896e41742a881a9034e16140ac846f2805161602d8021089616122fed421250a186c2fe466b8cd6172c2e28a668cd7257c2de89628cc710a42178a250ed24832330c2772689196e31988a88ca7114422780152925193e9b285708ad710a4216856a8c4f10bc21686268c97070452846278c5e4f0c64941c18dfa07022fec487079e12d4214842d039226344c98d2f0dfa14cc9ff41c1885210b429981c08af311a494187a9095515b62a592288ad70f3c30986fd27fe34ba2b1c2ef06f22f222b0c277118216722a0c9251162137a148c631085e10b42df834305211476234930f1cad03960b980e48523230414844bd8f224a0a25ac4b50a9218dc25e44e3885210bc2168613115222ac267c6fd09bd12f62a584bd085e10b432786030c3a22a4267891d24c211944c344bd8a96195431386310c9e179c2f484bd0a9618cc9308a40897b15043f684bd1465133e9308a2a897f264c8088998897b395c3ee9282896b07242a0842f085a52fc2a486550c0618744c987e913521bf43198c28890f185c309899288cb1bf4a6c433d8342066c1bf8a2f024e261a157d3c1119d0a46217842b028e167213ec6490c7618840d285510b5e4a0c237802f20ba12f425f801a84ef10b4217888284cb1d3c47f8b6680db01b48a64227822e05ca110c6df03f6449c2c78a6b04b61dbc0134213879652ea107c3e7037507ce20482d3120506fe0df892483d71bb48af41e79c3e07e200dc01b0bf9079600d864a83af006c267418b803608820c4c01b03e5061e00d827c82f7006c2b54175803615b20b9c01b0a3905c600d8560801b006c00640178036005a0b3c01b0315054600d81888297006c0ba411f803605c2089c01b02cd034e00d8150813b006c0a5407d8036047a03cc01b022501de00d80d280eb006c04e4063803601f202fc01b00f1016e00d807680af006c03a402d8036018a014c01b00b5009e00d8056804300b400dc01b0a8a079c010801b0c3a2fea00dc01b03ce017c0b9401b80361192010c1e700be006c0f581e5004209941f2839103ae0c9a010c6710cfe006c0f384b50e16017c0108029004e26d437f9073030e05ec232840512a6058450281451fd508162a380e883d318748f2405f803612d402f41e78036079c232833c83cf006c107805e82e71a3c9da81cd12d104e61f2890481d7092c157401b8272006c170867f0ce20b74385846719a6158a00dc2e1027205cca2982d7058a19fc33881e70e1207a42bc90390036024406b867d1efe0f3c3428681053e09dc330885f124a4baa00dc13905c205cc00d83c7074e19c433f870903d2514c16282050c7e1f94075871514521a2c8e840eb85c204e40b986710cfe1c240f4857903ca406c7af801b07ca514c1f781d101d61a040d789fc81d705cc338867f0e1207a433b8486803719c433f870903ce07a42bc90390d0e06941629169206e06ec1f486030c420b5c102866301d6006c33884572196079c0f28a29145a1a3c21d839b1c760292075c3cf0d0a1a040e892eb049603ac3298a14840b15e4338867f0e1219e4399911904261a1438f81d114f507a60f481e501620a420b9c2e10d0504e616e82d702720814338867f0e16119c0b9413985c20814338867f0e16119c09c89b50dfe089ca6c44678a7e02cc711422792522034492880905c219c433f870b040a14fc16281e703ca089c4da89ab079e48041b182430db61d2c38a871f139a18fc982868101ae25ea113c6710cfe1c2c170820507b2089c492885f012202cca1a8466844f0b84102853f12f620ac3118562840b0b8416e8683044e19ac1628579040a26d451483d91a5e249440487e90d16) (q (ReplayFast.packedGroup 6 0x449499e89b713da22a41ec8769123a1f32053c27714c6290431192f123064acc053811707320a16a11802084ef107c21b8a790b7629c2008c007052200441bf84b50b76170c31586090c8a0a140e88276850b0a142434277945e28ac0988277136d12d62e1862b0c12256c322828486ff00442dd85c3287602cc0e88a2f17d62552008c37f002229621bfc64506fd107e51985bb145d0a46148862b0c1210bc216841f037237341e3876327f61f3220fc291000e107c31586090c8a12d426684df824a403c50f819b02b205ca266c62b0c1210bc21688a9123a28940e889ec896b10bc216943b084a22a4214842d11562474512883113e910961c59486883f18ac3048007085210bc216864503a228bc45488ab287620c452a4291839e0a42157c7d70fb21df438a851c84ef1c0c13b4291855e0a444ad837f8c560ace3048285885210b4142842f085a22a2157c2910a6a256a148d43b077d0a164558830800f0a14159837f000e0a440e782af06361824315842f085a0744454891d083e0f1c1f383e10f9e26dc3818a2a883f1824216842f0c56220c4978b670e2a22a446d8647123a0c6c89181b50bd202c420f8085137d107e29794310a62395c4dd42af8c5603ec15784250a7a107a212c127077d107e0e88a2e855f03ec304862b085e10b4a1d88a90a7a236ca1c848685230a444fd82af14ce07440e78a33196a258a148c62b00222964304842f085a073c4548963123a31eca1889c480230744a1d8a32800f0dfc15981c109be25ac0038a3b0382148452f81c30022043c2668beb14d9043e0e080910162158425a4011838204940938424800f0704159837f09be25ac0088007081632d4536863303b650ec41e841f104e0a44087456b8286173a26fc1c1039a28ec2b589c9038210a4217842d0c6650ec52f81c30e0622a445584df0122460401c862101f6107a2b5c1c1039a28ec8928633274a02c4a23841f838210a4217842d14da107c327453d885e10b43079365085210bc29e45618e0627221bfc2b3050a07041bf85610ad629d42458a3a8ad715ac5198437039e258a2b5c48b0c1210bc216862d1152236c48e8647010a14d44db9125145515860e084290856074453a856114be15ac37e852f0a66293425e84690bee155c29190a521b21a8c0c34561838214842a0c1cd12d514860e08c77267a10921bfc2b306fe298c0e08a7d0c1210a4217842d0a42290431688cd119e22c445e8541230200e431080fb0ae229c22a0c1c114fa1824214842d012202c426f8703139d14860e081d114f9138ea1882c726490dfe0e08a7d056650ec0e88a40856707044d1860905650d6e38a80d109410ace0e089a3056618ac217842d0a42261c1fe88a7115224d449381cf11b61f6449f864706b625e49b6897f07aa47021adc1c109ca268a159c285133a26a4290848b130d0a161598541130e138c0e089a30c520a141bf89a90cee192c3308399123a050c0a7877d13060ffc1ad83a90382268c7ab82df010a25ca1bfc2b30a82261c20184e30382268c31482850ac2050c0a7898306fe19843be835b07521fac7d545618566138c0e089a30c5215822a0c2b30a4307040e889a289c70acc0e08609134512d6214842d0a824baa212c4e314d90ace2128285056632d40988beb096a070e0e08609038512d604881c1085210bc21684b514be272431884ef8e0622a445584de896b0244217842d0c52074445488ab0969055e0a9815702e5107e0e0841f14da183452f44e3855e27fa266c1c1085210bc50f81b513fe0f9c3b489c90ade482c65e4431924a50c2159c285084a0aca20fc6050c0e2952159c631038210a4217842d083e453c50f8c7b0c06024445486610ac222ac48e877d0286053c21884b503a227241598a5e896b10a421689b7056628aa218c4cd141e50c44d9441f8c6210a4217842d0862182420f88a907c222e448e84b50ae20a4407d89f5036a024427144b582da27e49178486886307042184425850a07043118c772876453c2128631086329b414889fe884b18a420fc1d1145e0a444f642af8c1e198a148c429085e10b43078769055d0a160e0828512d624fc30481c112d618a4217842b05221df420f859a852307044b5842b085e0a442cd88c10c5210b44414291852225340e0896b0c5210bc215841f029e1672148c29112de07044b581d112aa0f8493d441f885e10b444188c0852307044b58429085e10ac3c0894d0522257c331894707ca0dec20f814303ee230404185710ade03ec3b1940a883f07044b584cd077f07444aa4291838225ac1df894707aa18a4217842d07fa229c33b8935124e236c3ec87cf0e6e191a142c14705220a12159c70309bd0a4631486090ac10a160e089a3039a18c40a38a3b07c20704482867114bd070e3098a5e8383070415985fd0d0219f41488521038626a430e90712566024407d8679085210bc21684ee83870a448e7863903820acc340867d0856195414286510c36144c21289931eea070c2c241c1856617f43408521096a07042de8a51050a26320e0c2b30bfa1a040e08a79050a2672159c5fd0d020a44290855d038212d41598a4714f218e420184310cd619449ec841f0c3627ec1ef8a5910662712218c2b303820a442fe8a790a421844340867d085210bc2168cd314b21bf426b88af0fb6) (ReplayFast.packedGroup 6 0x17e2393c4bd15a11b36a3f871115a21c5425e84690a861b32388c3d905924742386c02d22c51c1e1ea93828e0b0f6c9c146f38e2a12bc29446e98a861a4e349879504491b9e2a18e568abf033c2af46dd85921d3236cce810eea009a254cca909511b5e3d585b48dab1eac2d942f98f560be2369cfef29423fbca00469388d24c8434946bd8f2a1b62145cfa3193e0a2a349c4690c76339c35e92510d251b362fb8522860b083c18246c58dda1b143994315872a0912144c31505111b1e0be8fd88d8718f470b40118c76004235ec4691ad905d62cc92d280b301640ba46bb969a171c5ad46b9834617fc25441a98352052c3dd46b780d609120c6cf8b1f1206540c68eb48d6b19a498646b1808a4be2357cef103023b02354d05b0d4e43c439e90f48d4f1ce43a190f28d4b069c42546a3a2360a32350c1fb1b32458a34dcab30b8e2aba34bd41723cd1a4e37987328bf3179c33e93e10b5d11be14786a505110f163ad91a8816f154405b42f985f218ec94180f5005e0f1217cc5f905f20f1207ac2f90b5e16cc23780f48d233fbc3d486cb26e616d2347c49b091e3c2a302c5512605113e94791da865b113c353832c88931de422445b78aa216bc03892a689ff3a047058186889b182c3028b3c815305540ac820f00b202a205dc6790176143428f84ff0b6e1134013468b834e3da2343c69d08ad008e2348e571c0e008c25540bd817a06f2342c6690d071dec3de46818dfa4baa33fc069231d02f60d28623017a12dc2c0415f86f6101c3cf83e7034a39b4980938f04b2057c0ae80208cfb179c9af46798e0e1c140134317800a0c5a33bc46d0f2a16d2338c5cd0b92313a224c4492999196e2ab8760859f0e3c16781fb23a9083e0ac865a816f0f9c2f38559041e448c05b813c8cd730c45128bec8ccf029429b91d28ccb05648ae46638aa2187c63146618a62474a32dc155004119463b1948a8c9f0a2414686992225192e1ea8d9d09c9166e332891c894f0d9c25343cd803e005409e41f1879a0f2459441ef83de07c42cd4643880a5102313c66d2309188638f824b0faa2472132c71f04c918462ff84ac8bfb0f9c9b545efa4e6244a2cec4e522e228922cdc4cd0a11161637e86ff172d158609180b70071150607991b28a7b183c97544d98ed6242426c42018f8a46f2003c0070401148600387fa8a3b001c3f94509800e2352277c0070ccd136600388d2899f001c47144cd800e200225fc0070fed12d630787690fa1121e1ec8d4a885f1fe48ee42f7a26a16ac8ff42c388061faca28426da2ce0a2416182f704d910b63159464885745648a8821288530b2c9928d2e883f1fac9fc43bf87fe0df422143af8fde334a1bfc7e9230d0956168935a83870f3c16591d0838305cc9ab41b78386009a011c69d030d001e00381cb004501e612a85ef00f106a63ca878b004d043e29f9304804707040d480070c2e07040db8a7d06fe25ac3198007085e10b408788a7123a24d41cc8cf922b2008a1bfc1c7000d043e0e081b7021e29f219ec2d718990ace25b8d348387155c6c541b78382029c0d4ca3b0392001a011c9c920122792008c61f0351001e0e080111346001c217842d004629b430781b714ea16fc318896b115224740e18a7d0c4e289450b89ff05230e1ca4341c3838200444d1802314da001c0db8a750b7e25ac21b8a3b085a10bc30786311152247451292eb13fe1bf437f812514be06f44e441b7838200440db896b038629f424581cd147502e631180b8838700440e08007004629b40db896b0b962934217842d0c660ff41a1892f055e14bc29d858514bd06de0e08011004629b430789a3085210b40db8a7d021e22ac48e8a2513fe4cf450f8a5f0122133a0dbc1c10022008c536860f091628ec0db89ff052203eca40839b13ca0b2c99589a5142d06de0e0801109be268a05cc547034a12dc31d834f0172180406580cf0ab200820b4c63b08da14242da94752751043e217842d0cb5008e0e080111346188401192b3147606dc18d8a5f0386043a011c0230122070400889a3024e25ac3108429085e10b40e68a3b014e32ec0598a7d1392297c0e1863309dd029e3f5944c8047070400889a30c42008c8c08a3a8047070400889a3024e1502008c6090022008c4d4863f014e001c0e889870806122c1cc87eb23ae267403c85bb0bde2662011c0a70022001c011899d0b762664315842f085a0ff4313888303a2260c4978987070e0cf43ec8cf9002e054c38a897905b205a2011c62b002210a4217842d07fa220c454892f11561f6467c897906b6264c29a84d909ae074404886f90e02261c0118972837315441a784b722a6062c8ec40a78022001c49f85cd0b92170c4c68999133a154405384bd1351029e008893f002218ac00385c91332170c4ce85510b9a2634217842d0c7611a42a1928328061df43cc814313060fdc157892f126221c41d7897f0eee12fc30388828023001c00880a703720f84214842b0c8a073c4b7848b0fd6258c9e885c1014a25340b2814f1fa63f5c24e8fdc8373073c1df40a780221824003842f085a190c9fd82b30c12029c65a81b9024e0f1c3e687631b9a07445158a331ab2170451140a78566074405342b38c8a190c1594291885210bc3b48a2504ef482c2ba40a784ee029c3168609085e10b42458a2f1456)))) (q (q (ReplayFast.packedGroup 6 0xd74a188715124a3dac29488b1297e12bc19c4389885e2ab454d86fd0e1e0f64a1889251162187430986370a8a0e2406894bf0e260d740528ad50e2a14cc21d8529095e135a237c007085e11bc30986fd03922a0c22dc3cf0c6e15141bf80d10e262a54547863306ba1c547b5852924fe12bc22d8a9088df5084003445b8a9e30a2217c42f0c261bf438f846f08b62a6a237c71f0dfa184c237442f8e1e1bf42178a9b15b60f64a0f8a89012e50d4221c85f124a4562217c3cf085e0724a0e8a94885f1bf41c4c61d0c6e1514a5f8bfb0e2602942df8533050242d4048842e867f16ac445430985960b2454d4301a9a20cfa100c1fb071238cc6378309291505060b28fc0800f05040038aeb04020c7c5498b4501a22bdc27087150f2a2d9a100cab70282001c16f8aeb04022bdc31986fd0c264e0c67c83d507b624bc5638a93226a02c43e48763071a1a82100c1410842001e5528aeb000e2a4c04b83d70c2a1e2c57b820102820b64200870101a20ff4697835d123a2494493871510be202c15f81b104920eac43e827918920c0498d40078282102c0d581db107e08043c682d90802110c3c58af715d62a9438089670e1e184c1ec835d0f360e343d8871b0e2e2b1c003906e8f170804a25814084032a9455b8aeb0e0205040538af70e3e184c22d41418ad208043c5814084032b6455b814115d6080457b85690e3e32ec30186fd08df0f3c1ae4201956e15a456c83cf05962bac3c78929101a480448e8863028206941f380b119761794100836302822b64567836505ba2b1c35081fb0eea1a8a100c363079e0fb416584070f261f9c38a83a1110a0924392872b0402009c16e846e82832b645758aa50e020b340a087c10e1e1fc416b90728f83050456c8aa5059a2bac380876fa9023fdc19787930e1e364416b8fb882832adc56c8aa507962bac2b481410f6e2bda0a0caa5156e092c56c83ed07960b3457587010f1e1c3c33784e3123a21f40f6836305fa0b8c56383e5064e1dd43b787b9159e0cdc04d87a30282018a3dcc793023d1ede31993828f5b2a1c3c08a908b0f18642c3430d8ed20c323d3c2d718c91e9685990eb09223ca21abd46f04d60d5a3cdc2c9063e2ada3cbc39726951e568b884648f1f110456c478d87c24eea3b2cdf318d11d6646e9135245d10761ef82df0fd61072352c2dd01bd0ee605882dd06ee07ec8b183b904b2054410e941a827b1a9409e43bf85c20efa0bdc3e10ec901962e68065039e0744569407580ea0f0c0bd455fa26a0212032c55f063e01922afc55f0b9b0194a4081d10c5a073c03286410b9a336c3ac8adb0fe21bf43c58a9b0e1e51fc04290fb123a44c464d877d0a8609f4568478b85a602c43bdc0d101bd1dae2a1854c8b9b01940e7831f05b21004320876b0dfa17340208085123a44c45b3871501a20afc1d5839718911ce61f380b105a6459c38483e704ae02c423746dd84ae0ef219cc339014909b60688405034a0f9c12b80b105a609b4275417b86f605ea112c543044919c638a80d10e851736040840107be095c12a93b920120c4c17c415f8a6a51fa032c15f091601922afc1cf03962a321b9c7010a6a1dec430943480cb0dcc2af8065039e2ac22afc373039e2bb2032c1cf06e6072c546815f09ca24bc89a8085153e4e945738a2500ca2b021b9c55f06e6073c55c43738abe073c0e58a8307fa14d43158373152e0214a3f891d2262326c3be827d0ebe1732328c54321f50dce0e7855f02be072c54185350c564e94559837300ca173432f8aa88abf073c2af85350c5a19440af86dd154e092c1648711010a51fc38a892510be244c048938123021ce433846dd839e157c29a862d02be19449d28af106e60194338865f1591157e1fd862b039e1944303815f0a6a139438f892f126624d489a880911661b74323855f0e1e1bf49c1842d23fa0f541628763153244b4470838d1542522c2e38565269e02942a190b48abf18ac27289351166073c328815f274a0dcc05293830cc201941ea8ac286e7150c16f80b101d101960588039197617a416f8e6d071a0dcc08e844300ca0ecc998855f00411dee30388b3110e5122328c15f039e19043b5862b07f61dec29a86fd179a1c7c21693831a2224bc16283d5008244d454281fb23fa0e24328912c8ef718ac38247798e3e0b24216477383962a123b6c5c70cbd1dae0e58a948ecf150c91c476585be0c4a3b0c09127011d7e2a182ae8e8b0b8418946cd80de0582353c1fb005a1b3234dc2e12259173634d85cd0b922f2a338c67115ca171c57845bf95ca10ec578415f83a2057a0e0c019038108861c8822086431d143534317834a4b92187c321062d0b461f1830e81d70b2407541078b7e041a161c3dd0585076620281d88513402412b840105a20eb41ef828882f70f8c0bd45b9a31e16e23aec3ed07e22f620afc1cf02bd1d6e31d846925d21e44987802282bf057c3acc53515a51d3ea188b7c8e87150c67347398a8617a472b46dd8e021b720afc1d102bd1cd60da85f903751cce172932c8e5f0f3c9c1433f87960cfa271c3cf09c5057e0e78cdb15a62ab41fc862d02be2b6c37e871f2706344421683c707aa2a6c1628abd03f60e44393c0b10d9b1a8c73286a082bf18b431d879104fa2b543668a9b07ce32ec05885e7036a1c9c32f8abd02be) (q (ReplayFast.packedGroup 6 0x46416846ef8e5e2c6a352c0a1041e0682131c63307f6053c3c08263226624cc1d193d28d0714bc06080e68ceb150c073467387e2223a2ccc38702ae0682214c1c9166a2cac5ae825185ca0d94918410981a2150c5a540fd84ea1d440f68ae080c7056c0d04059800e016462184290dde2d1431f82dd073607fc03181c32836345c3848fef0dbe1d2a031c00700b210a416e8c43168a1bbc1cd81ff18222f1c5f985990d4a018c91780fd187e1bec33a86490dbe1a0a07ec3d50dfa184c51b8733012202c45a082e507f22474493883510fa202c6ba82510362031414b80fd021212fc77a41ff8dc607fc12345998c7e2d14377839b05ba30442cc87090ce61bec61f8733050e08f47f7874ba322033c0f5473387aa096406f80c1019e35d40b38837187644d43b48a208df70e6c16e8b450f2233c40d08159232200b41b086f784b2083a377c4070c7e184c1c1879301fe4e8c271809116820f6ca3e84648ddb035c06e8f6a8d4b096c37b442998862e2438086130d4a10a45a081e307b23fdc8c387ab28fa1f3a35bcbeb024e06760ab819c8d4b2f1c3528c1107e62e2412583d90c261c043e7891d124a217ca1a809103c6287c9c28bf28d4b2e245e3824b05920f643098701080e0fe431f8793070e03fc38a87cf123a0cd643181dd874221f202cc00703ba1bf402c41c387260b740e1405980b20cd2296c2d3042e263c2e983830df50cd618681c916c10c361f385fd016206d412c81170042033c3524059968a016207fc4072515016618680590596184c19a852d177a4e941f38c7b01622f7497687331765016616e81c90736410c2078d2f124a202407f8059166a0d9459581c38442345a02cc2dd19760f9c2fe80b10bca0a3c06f81b50eae0ecc08b8e5b0d6e016207fc2dd0736410c2078d2f124a2024203879309c62c6c31f87e70e2a070c3a5852f0a661b6c07380ff0149138e65d80b10bca4e8c3f3430d85ba0f3c697892310d6138c165839b066a1664384825b0a5a2ef41e793a518f60ef45ee92ed176607b4186433585ba101c3c983350a5b072458d44e3879e34bc49288090c260fbc16e940f06c6138c2cc87090ce61bb43778757050e08f48c88fef0c7e033c296475781be03a429787510db6091435b919089c70f3c697892510120b7420387930c7e1f9c38a93a30e960a1c5704335997602c42f280df01d2144c3f341dd800e1c3c6be81dd0fe22e941669073066a0b5c5f24335879e34bc492885f123a0fb412584e3286a165c43e8091012e0bf45b08a1f181107760ee8335230d1cb616b839b0cb341cc28ec41121390cd619a800703ba10a427c4335800e077419a82cd1afa1c3c16b839b2086072428e83650c230e6c16b840901a21cc47fb825f0852039c350946901aa1e8c0318d951655147659a842987360b5c06887310d42035411381a2866b34ec0eecd7d0e1e001c21481dd066a0e6c266909c866b077421480070e1e35f41e7861325d61844492892910be0e6c84e8d6103920cd432c84f8866b092ca1a888501221cb419a833706663fac04d92ff207107762148d61000e35f40ee8b6f0796184c9758929101a1154266c4cd25d9142626981a2899b07241298b1a8223024408880a483bb10a46b080070e1e35f430881c903ba2c245bc8253824a45e20eec2cb0c2607241e792eb12522034900892510be24741298863049650d42cb887d0122025404981dd0e5a0cdc17582ed0666026c15682ab0f521e8c38e80c50a3a1334420850927121a34888472d97d2287c59a470d8f5236b2308c2cb1ac20f2430992eb124a24a442f880d24020d945bf9435035e165a214c1c91afa1c3c3c9809b0662001c214861325d62474492885f0e1a1cb41f684e306de21d4439919d25ce1842396c3871636521c5d9470d870e2c2432cd48716f118461e7824b1702165c43e809503f21d5c32c878488ab084c20982cb16dd10d650f815704fd10a61e480070f26101c214843516de0b3430992eb124a20246e2861322721d2c29785330db62f3c22a9178886b001c3c9809b080e371416583c9070e10d430991390a5e14cc5c891790dca11563088458886b0b2c1f783c9049610d4432890124da0ab41d0874d0e960314a2a85330d1a115221ac3c910ba1ff417e872c88530fbc2148b6f086a084a214c3c908511bee06680c906c20082379c393228d0b3e1698257059d1bae2a192348d430b5c06f461d8a8633d2088c533022112fe25f893a8b7f030406580cf038a13866f784d3823204a401044d18a860382167c2cf0e19096612c933089631344010425389621c6437d82530dd5078e5c48097168107860f081e310f90ce61ea83db1509001e19c944f000d131626984c527f5135e381845b286111be734943088b734c4492437f9516247219cc00706722eac1bf8ad31512184c37e83db283a2b6c319835d27061c54556842f81a207521bfcbab085e0f3c5d586130dfa34bc48e9131283a072454a845b179a0dfa217c1c915190dfe0e48a8286030c04a1a4339800e0ce45698a9f079e1bfc0e48a8d0c3a10bc55886370a8a0dfc068871324fe2bb45738ae90c66183c2a7835d0de630a2217c6ff0c6e15143898bfb15ce2bb430783898e3e0d7219cc007085e1bf42378a9b155a0e24544809707b2184c31b854506fe03443898adb15aa) (ReplayFast.packedGroup 6 0x90e02a831b01f624141d383a905ae0fbc1e482c5048608bc5128923117a183c3b4836b25da2adca638be10a9e00cc2ba85bd08720294150c54722f5090e1f783c9048608be12586ff045d01ee13983ef079206b4209888b048601ec37f824b05ed090e5ee81cd048509ce1f783c909f209cc37f81c91636092c117c22f05fa06bc22a427387de0f24209888b0dfe10ac27182f6848731dc55b407b973a073403d423b8c4602e2117d45505fe4474139407b98ee2a9202ac2e100aa13ac16b807b00aa0b1416e823b06d62e2461a8bc7188608bc1e8943104960fec1bf423b9afa08ec5cc8c35079e2f5c3ae82a104960bdc445423b9afa0f5430987cf123a24a4898880d05422f1c11acbcd188508be5c48717186906ee11881ba823f01ac29340f5803200540b5407b80f61faca26807b80aa0b743408d7d023e0b746be868100aa03d403d8235008e0f34a3387930f7901ee16e8d7d0d02015407a80dd00f60f3418b8243014901ee34082dd1afa01540b680f501ba08bc1c2807b1afa1d6c397407b8e5a01ea118c2310d1e1e92118c489092a125c78740f580aa15cc37e80f50d02047e11d86e30462047c1e6c3cd07e1047e203879324d6047a07ac2dd01e915ce0e68c348a0f3ca49e684831e3106eea598f2681eb015407a8d7d02da0b143b740f581ea35f402a8681037614bc31f83f1079a03fc38a84eb06d62e2461a8711178d0fc67818191211d06ee07a8681062e06ea1e6c58107e22fca18bc4731afa015418b84eb031e0dac3458f2a862f424c84484991e0506ee052805501ea090c0dd416380e2058a121c7930f7a12b42ff8184837702940dd8ca922f506ee1218fef095503d6340822f046a1c6c6be805502da1f4c1c281bb0f621eac04d831708e618fc39980f50cb6154c13e8735074e1f9c28581870dae1ab49478450862f05b403d858d062e0f3488181911e790f3635987530ae633da18bcf3b032244020ddcd7d00aa05b43e1865d014a18fc399805309861e442858507074e154c0da831703760f342f385b88e6705b46c881651d9a3f8c24d8fde8cbb05b4239807b09861e4431e83a70e6a154a03dcd9102ca3eb47d28ecd1fc601ec346865c8e3708d41178d7d00aa05b434083850e361ec43d5809b0e5e11cc3ad8d9102ca3eb47d28ecd1fce3f8c03d869529311c6e6be805502da1a0438d872f814a1cbc0e6868a8e370e143ad871a8e5f3cac878849b21d91cb66c881651fb63f8c24c8ecc8e3736440b28fea8e2f2f1c125866e8ddf2e842de8b9c8d1730d42998c2c8d030b743874611a2ae30b209bc015026d16061b4836b17d115ce47987828aaf054c8a5452d85960ab2290c06f0341147616f8f568a2b2204290405b8146016a17ac0c9177d03e617a811b01f113f6654824689df1a2c0b844eb839a2fca271c24b16350c36068863b06191386270818f02f23b3a270cf0502ee3f2a26ecc9b126221c42b944db89c2173a031c38700c5133661a83d787ae4b5a22ac2c928b910f629f80e9246a05c221ac54701c510a631f84b70a7e160427e8601056615021f8c36718210d0636f8026861b12dc25086010aae034a185c44b09f90c062a380e08543104c90083f117c906762038863117e0ab410693ed1bf646d2098cb4b09e61a82087c6332429035e31f80d101ad02e631d80b3034a12dc29f80b90b01035e398810e81ab14cc15040778a660d0202cc3cb06010156003805500b2035462d80d70262306c0ce8bd700ee02fa098c0d7026214b45eb4131979a24bc05f91350262289462940d580b2035c02c80d5183606745a28bd6833b30d4165932b18a604c405f40d797fe31ec05f40d5817e101c3c984e280b330d45cc870f1afa0b3402c8c5b0fe241cc06b8c1b01aa0b5c5eb40d7986a2e641669073017e0b5c5cc8c3517ae24dc1c1819d17fd016661a8b99017e0fbc6be870f00b2306c06a8bd71732035c0d586110e59035e16683cf06ca10ac65b81ad08262d4c629888b17d6049c42e809104ea0c2c16b8f8c81ab30d416683ef049602fc0638bff229e287c30180910bde4baa063c3cf06ca0bdca4d40599a76101c61a8b991afa2f5c05f83870f2610d45ff8dc504960b341f783cf05ee219444583a108aa14540d7945480ab01643e980d7000e0c34697891d22621bf430987f10c660d749c18715178e326c068877d00aa0b4c27582bd074e10146088c93187e33c41cd80d50f7e00b4116864e80ab035c02c8633000e0c349c187d30dfa184c1ae8d2f123a44c464d87170e361c5449288b10fe21c3c5e380d11efe28dc16b81090d422d2c7a082bd185a02442978055042e137426d8c11096610f43bf80c7104a13ba186c3d507b60f645f98b4118f62e2208cc20f0335035e02c800701ae0c34214838f023110a603b86130d0224748988c9b0efa1bf41e7835d0e2a14b4169842901a2103e06a86a119e200b203bc3e70bfa02c40da86a1022e01da186c7d30fe21c3c6be872c81af0164003863301ae0c340e486ee859f0b7406f825902af033c01040d78c661f4c3f8870f1afa035c1cd909d081e4e0c26640d78c66072437783f10706427428e840f20e60674167806327062f8439780d702ae491c7bf472f96de184c7af8beb035e2f7480d854f195230a426490ca859f4e0c5d9419d943e04940ce4119859e))) (q (ReplayFast.packedGroup 6 0x9ae002832684cf51bc1ab826b04ce0c7210dc21b0dbe09122fbc48121ad16e607384f301bd10ae169825707c652520a8c135079a17dc0e582c3039e054454a8e2b125e44d4304808504022a020a8c5f707f20b0c0e788e1287618240a885bb08562b9c7158779125e16e455041518bee073c30482c30c520544a1c88db226238ac46e91352876182416188e10402177a0a8d43b0c120f743148aed1c5624bc49a9135116602143238a9f0a6e0b7c05880a504b21bac0a881b48bef073c314858d0c82336c27188e10c120744569850515aa153c0e888e115aa0f9429a815f0c8e2a6c46e80b1010606d407d857104b210ec0a8854d019e13422f7c66d0cd21e822efc62915da10ac0af8aa68617187c25b80cf019605c418580208a571f0c31f852a8b9b1b94123451d839e072c5484135815602a41e681cf039604d416f851d18f645ac2018b5f09ca24bc89a8609040114a605a94448a3b0b7c1ee8a91287602c40da8db1071a0e2e6ee81fb0d4504d60e781cb071610945838609058604d21c5c3f915462a44a1d8ae90ef20b0c57a413587122d7a075c2f70a5102ae05483cd01d613042e6838b07ba147426085cd071602ac0e5848b0c5a181c37985df16162c1437e84e5125e24d489a88b30f9219843b181350149177e29a84c10b9a02ac0e583f90c5a1de416485c9014a159c23481350db61ae22bec24b0891147628e82df27e2506c3488d16889350c41ec8703089103ae05483cd01d6072c245857d0bbe2d545e6892f226a182404282011605177e1c580aa8b9314045ad45c381960032055c125143e027c055820f033103ae05483cd039e0194a1d81cb01d62a3c0dc83b50d3503ae0e780652876072c2458a95179a24d4459893310ce18b433380650a7e50ec0e781cb152a0d3c06080eb08660b7c9fa457da01e0b8421e4567900a02122b2c18b0341148e04884bd84960b242f7808488932474492887d10be0b8c6de8278888f073c57442818c46119c0598696815302a41e68447050209ee0e8827a850318b40e88c330b7a182429a8c7b143e31ac37e8b87012230e412582c907b251fc14085651d39111e05481d1027209ee0e58b3e815307440544209a3a6177c06a40a9879a190431683f90152019480783930396137c05f827b1686115438f842d07c60b14104427b8c82019426f80bf0dfa0e4c7408563004602941a59459167a140421d85c709f242ec35a86fa8413506c29086a6840f159c2f6413588d2150c34984a5019e032c9a784d3065502a631686410396138c09c853f201e198c59e80bb014a14dc28085c709f243bc05487f0817714fc22340a99d020e4c80781350a7e0f8c05d872b0e4a061c36c86790412081c054827a817702d412c84b70a7e12841388523004211b405d41358f221f0c31d8e810eee1544324857d026a16dc2248893004d0e2637f83d90711008e25e85430bee008a2dec1cf15ad111e234834f094a033c06584468b0318ec29f943c879b0abc0e88ba9079a072c5868cb5175e16045d885bb28762eb4a2f83e10c5a14d421b8bb50c8e236c8988c93174e14740af8b628b030abc0e88ba903962c341e683990b0202c42b086f70341160615783cd03962c340e88ba9086e2ed41fe943b175a32d45d7862d16c650c4280891d014a13ee898875e855f0f3427d83dd0586072c1578c7b24820b7c58e8b0f22d60ec42c58b170b022c641bfcc930f02053c1bf45818b020aba2dcd135040116061c981a3034204a410786a504b115ce05a9162855f13ec16181cb0c5a18241c986f304a62be458e8b1707b21bfc04283fd0a020d7448e80a50e2a20d489888bf0342150c0a182af038a2c64060931103ed14062e383f089f718b40e881cb162231ac63d933d09be2f0c5b28bc1060e2f1213dc3930f2216d43de827b0cfa140427d8f9d2971111e22380208a771a1c25543f18c12021429b93dc879b0f340e78aa8817302e40de43cd8a76073c316857300ca2ac455a86070a6a072c1618a83157223841e6947f0c8e2a5c46d817b22620fc22b9c1cf039650ec541453b839e074455644eb8df24e72271c1390ad1127e1668af8877718941dd445587f62bfc3bc8b3a8887236c46e9131226a324c3a78c0c837315f4017853b0372127a215c5c30b762bc2214cb290b762c9a1f8cc9315550f361e685c30b922f6a090d2cf024203dc44a43cd956616ec55a437f918631a2183c5bb02bd0bfe5858c9315f90bf65678af70f022bca15dc3d107f208ba11ac633029e1e049fe40db872a0c5411e86e326a9015606d82ba80670b8416e82d700662e2437f8bf3058a2f1c12583f9062e24bc11a805500660b145e383f917122fcc25b853f05fe03041ea82fd0f860c1c5a081a50c460c6c31f842908ce02e43008c77022e189c2ad431787aa4b2a183c24b0dfe0f5430b915904862474432887d0c7e49b4172871501fe304217fc05500662fcc1ea8b89178e038417ec6ff012202cca1a844316810bde25b861f237649748f342a1880e1e4c1c3827382a6487a121c3d5226a0c1a019c0550066072459580b309d6241418d8ac70756045c091807b8a7e4cc40ab80e08067015416282dd05ae09cc482831b07520e9c07d807b06ca0dac1218b7f154a31dca638b9d174228943b4860f0a9e248c01988bd0dde15d45c884390541) (q (ReplayFast.packedGroup 6 0x31241c48bd4821300a4a1d860907c2042421b839918aa31241c48bd2821300a421b8029077e00a41f0943b073231240848bb907123072084c37f040e2f62057c02906020424093843f0c12072c3168399015e2d3c5ad8389088607dc58b40af8732289448e8835044a068c07d81a10086050c0a98b5116be173c09f80c1015d08963168442821300a421f810884132c9c2808b228213182401483010212072c3168399164a2cb459383890a020f3459181f785b2089410241098602072c084412780520c04088c39903464e7c0d0810d81de05aa084cb2d164e2ca41bf8b1e80530744014862d02220dcc0848119170a2e0c1808b71144a249c4598661014a190438786fd0a6a11a2084c02903a218b41b98b830c0e0c045b881110a6a48bc49388b30c8e169432e40618a621704a3f402982220dcc084811903a20184381870f0602190429a9431124a249c45888b30052049c0864029a86224741ec8bef268e45e40318159181e089c1fa82e5005221f41258bc2821b11a40524109822216940e881f7021a30e43168501097a02940848bc4821b07440308629021a12f40af8bc30b82166a0fbc1d100c21c0c1b9870f060202440fb8c3917e218b43b485010a6a02942a184d1294643dc06882c5178a0aec87d87b1211107de04881d100c21c0c1b9870f06021904314810d17de0f44a18853502be24742e08835014a0824268863f294603041628d7523a209ac607410d8c520c1c030c30103a20dcc0888061021a018c606410d82320fd45f682e507a219ac48e887d04962f049a3802922f20564113406183a20dcc088830117da30cc0308c0d089a0e1c6188101a8f6010a030c1d106e6044418085a51866053c5f682e507ea18241e8862d144e30c433580430a9e2474493810d0202229c41a88bf10fa07140fb824d049e018428a44698412008e31e846925d2008a104c7f10ca1049e2988607041104660938ced22aa012404f811888ab0fac92a444d870e1ada212c39b09fa12b21b9c11100f724141d5831b022e4bc4059807a84f714fc18541118396074408880d116220fe43168aff0182157c41b81c502864d1a07cc15301f109ae38a80fe844b06240d0414b8e2a0bd2088c1d10602190427c827303960f44212864502222c441fc824b04d64f2422a8b430c7e0214388891d0e2a21f417280ff165d04462128111290204241b9827a8223190411284250222042405285c104f61c3c3f8864904be052c1cd85d6844b0894212c64109f218b4212826b83a2072c32084f904d6148a1b9c5c101490896088859f005e02942e0801104f504460e582250c8213e40e8844d02220e245884111844a074459e862b0c8213e4226826b279204442e3859a822314d4380864711ba22b40884225860209cc32084f903a2113431681cb167a2d0c2e48b1107f217849e483730b8e16ec052822504f50dce29a824b05920f441b986470122237426885ab014917860e881cb0b92190427c85238a462c422e4c1d103962d0c59e862d060209cc06b93c90a6a197c2dd85c8844b1e4411245238a7e148a2d5c701010622b406a843b0bc216ac2b741118d42042408845c9a90209ea291c52301c1167e2a38b4a84e707440e58b2084470e1c111840504e600822bec6fd1705112e095844b0b110fc62e083f089db0e641708da901b5010e2dd804289bf16ec32f449f8596127a180c609010d02be057830085ff0bfc58344498196134c8bc444387e20292212c15f27910abe07680a484d714fc5a541d98252068a0cec26b1d31021e31681cb039e07440ce808715362a2409c88e100ca2b4ca12815e810f094c0e881cb033a1bcc59e83930c8213e40ec862d010a140448e80a5117e06840a1808709da1d9459f4087872607440e5819d0de62cf432084f90c5a068c07d81d905f60abc09a83f90592021c1038b2e833b0b0c0ec40878496153c2dd8501010a12f40af891d12462494454819d117a217c04387190ae2165c44088971999081e3168501010a12f4052891d012220d433684d083b307440e782fb084a172409c88e1040e054456d8ad500ca4e9c2de891d06fe22fc565837b03b1081e2e488e1084a04e40e884490522137c1038b851862303c2378c38840f1724212844909be0a4450f8091024a04e40e8857d0c5a19043f8870f040e110c2dd837f0c8e14d4606420798661c0c0af8535040e3e7a2becb7d06fe2e1a224ca1f01220e4c09288e102720f940e8862d171630dc61e829109be50c46098c41123a249c1fa814f0b76153c41a88bf116615f422481c503ee167c330824d0d7e227a2e4c42503a2072c17d864109f22d0c2e48389055d05c607380cd02e203a22e4c1d10396109432085690de62cf427c862d0a02166e08480a4884b0bec1ee838d0b9210941ee82fb071a166c2e4cc4902a1166e0e582fb26da1bcc157859b160a0e245ad459b85f64db415781350de60f743a281cb0cce1724042859b166d17262dd81cb0c5a0dfc2e480a5010a12f40af891d01222d5441a83010cdb03046ba466796160dfc57e4555834e1554295425d85ae0e3c1778217131e3a2c9a68021019209743d34663973e16ec5d1465d970a16ec5c344ed9d021e4440b86e10139076617781d909da325a312c069225513b60a184ec86af097406484bb0146466a18ec0d1069d) (ReplayFast.packedGroup 6 0x77c3258b1083bf0ff49cd822e8297074411293c90c5a01d459f800300f22c84054814b041e077a03acb430a6a181c03a8b1109ca24bc49a91351166191c2dd8b3d0de648bc13940758a6a181c5a1800305a6034403a82730eb2191c2e08675167101d600182d300ea0e4c597837f049908be068800305a61f5c20b877d0e2a103a112c22503a208bc001912502a22cf43168265167209640118b3e84cb14dc3b64259800644940a88b3d144a248c45e891d106a1da4316853f0c1202d42a785bb04ca15bc32f84390a6e2ce4268851f094908be001912503a208941178609164202a40018079224a02d41c9826b0a6e096459c426b800644940a88b3d0b7618b429f80b50c8e236c41a93a304cb18fc98280ff018235d459741518a7e02d40a8827b01c1096626881a3019e134a127c3930b7609368a38b3c845f0894113cb450005089600191250c1202d429f822503a22c445a184e50e3e24bc89a822707aa28941ae84eb1679089e0019125168602d429f822516222c8405482270de62cf2113c4e5126a20e4001807906fe16ec597815f06f2134406080cf09b508961698ed680c318a403042098a7e0a02103c0650b79035630680d483ef0fb429641e78c1e50ba0b9c3c908a905c6032844682a3187c2aa414b815a10aa09ac3e1189102ae2c680aa821f033c2c041098c5a043a080c2d30db903b6304800681b70f345d940a185f6054204fc2fb026901e6050825880b717942fc40358d2a079a014cb170b8e2c4a008cb4307922c7459b82cb08a9000e0148035013e000c0148035196a004402d8301039618b457d8b0316161bf41ea835d27061c5457c80d101b5016e3058607160500460e58003005200d465a805b005e2c040088079160d016e1cc844503460acc30e805a80f316340018029006a32d41cc8079161614fc304862d0a6e1704076864715f2236c16c913102e203e417f4079880601e206dc40105b2464c8b940038052000c1808108800700a421f81cb006a00a41ca830105c2036c9a3806f02ce45e4106810107560f1c1d383a9014a082412386db0dc61b7c00191c5004e07dc8c88063072a059c1708cb50a6e052c1038173059209920b9c17316310826654813f045a3fd41334207a68e050c316808502e624745af883510da15440318b3707ea0b940e2887d06920304125877d01be039c58e9469232a143c2d7414b965a182437f838906ba052c1e6410985c21b9408441f78e520bd20b9c62907e105a689f802082a70c2c07340eb8c7e12dc30f853f0aaa0c2c075413f845a0a0a08dc267014904068b991af05c20e543a280db268e45e4037812b023605ac8c886910cd2117204fc403073201e63f58078806b027c01a862d06022ddc01483d5020250ec5ca83e1073210dc6248b9f27062daa080c09f006a072c5824035813e18b4080802907320f84624943b006a04fc0a985350cbe171c052862d006a00a41cc83e1189250ec0a985350cbe16ec1fe83d5144a4e0c48e84fb16d9054e2ce8b68827f027c316810100520e641f08c49287600d421b8b9b0a6a197c3b686631726068c37481a10246170a01ac301005210dc5bd83fd07c20e64316943b189200d45ba83cd0a6a139438f8933126a10b440488b3058a1d2433086db16e604262a184248203072c014813f0916027c084839902022c1a09fc029013e04241cc862d03962c2c512891d226233e45b3813f15f1049e1d593b682130c040e58afa815f15940d1409f8052042421b809f0c5a0e640a981a10286068c08b943b0c120f8462481f707a202bc37f808506ba247438a88350b9e150c06084d10a4e11ac0b940af87a21c3c62a8bdf0dfe082204fc0af0b760424014839902a6068c0918117287618241f08c49086e05a41e88225024e0a1404f91810bd21bfc103835c824f02bc0848029287618240a985bb086e0f841cc8c490346045c09181690e1e049c2c287690a6a150c87b90fb0f5e529c256422580520e640d18123022e50ec38783e118920c04112828500c6027c8c085e70bca1b4c17080da844b1bfc1e8802907c20e646248437024e2f8c104c53505920fe411785432111081e38a86e682d300a41cc8301006a0f3431681690c8a34420b4cc07050a032c37441538052042421b8301015e50ec1f083991892054c316870f0c1207dc1e880a5040e0ff410486ff010a0d7448e8715106a44c464d877d02d20efc17080db28264d1a104c5c107122f6a103c53707a231545ef86ff010a092c16483f9125222142b3822f0cde0c0c2479099073e41f20fbc301006a2ff460183cd0a6a34420a9c5c7014904fe16c8c490e2a0eac0fb41118e2a07da084c207021202bc014830103960e641128b570b8202145a3891d0222068c41a81a10286054c09f80450412309c5ad42258732171c2dd8a251692247408881a3106a06840a18153027e01146138b5f0413173c06084d0821300a418081090916072c1ec86090c5a2cb410486ff07120d7433883cc82130c0405781cb085102be0148225021202bc1808399077e46bc17080db22f213b43488283048d0896057820780520c040318399235e0b8406d934722f2055409f80450096037c12380d10d2107de06893b682bf18ac157410987c245ca057c0af0c5a057a057c029015e1824084812787c250ec21b839918b2))))) (q (q (q (ReplayFast.packedGroup 6 0x1da40419135068615d426384b480c31bfc2be40438006317c9c18c52800707440e5800302ae05a4043804302e2018406183008087073c0218a9507aa01840438609010a147405e8a810dfe0d6c1ae40bd810a147417d808705b2018420080b507be095c80493b924820eb417c408580862a541fe862b07aa021c16c86090b1a02f454086ff010a0d7448e871522621f5c06881270f5902f6804924106c602f2043c1cf010d028616f8796810f02845418087067201840218a950c560fec3048cf90e3e0e24497835d08661be405a82df07be4d2c14783810492195c543416982d2055e03080b302ae14fc06880e082af055c03091250006069c30481cf155a0e2454d41a78086073c56d40bd839e0d1c54340658372069c1e1827b03ad010e02180a70c82000c2718060808707440018043014e073c55e40578c4606f40d280b50f8618fc29f84b703be476405e40438086029c0b4404383a20184021806500371e4431e81a50f8615447c285af097212ec2db801b00ae1b3c9f19338817308ec18d406580861e4431e806100060bec03286230166069423381df0aee4ce492e93e280cb010c03086230f8602e2021c061016603ac0308003014e0c6c07d81cf00ca010c56b41df8aee15042954171839e1dca0abd43b00c10536482856881d7054407540eda6ea160a061c0b50511021e050877280cb074456a406180c2029c030862d000601940e7808702e2147457a831f01422ad43838ac4810f0184043831f010e000c0e780ed0c5a02840618ac115920f341fe8535179a1de449a8a9911664e9432385bb1585030e00181cf01da01840618ab115da0f541c4821d153e490456640c3810e01840e780030186053455c8aa70bbe1d8425e414d8c5a073c00183d5029a4e0c54b846f155505361df80608187021c03081cf000649049d280b1018600e407d814d00862bc20a6c1cf01da18b47158535126a055c9ed40878396000c0e780ed00c218b454a8a8d029a077c5428255010d077e16c86fd245e0f5448e835d22621c546498a8701a2049e0938312829b028454183392705030e55c8aab06fe2aca030c0c3000601940e7864103a215a456982070a6a053420481df15361c0438780610a9a34ec0b28acb029e150c7ed41df834a000c12b80b107ce04040ef81b5061e2af20a6c003039e074456985350c0e081c3208569018602845568abd07f2077c1848a9b07a2092c380863f1a5e1c44121891d0e2a240407f80ab1595030e0e780030c8207442b48ad3040e2b6c06185350fe21bf40a6870f153643ec030876a829b000c10381cf274a09b4565837f15a9030e00181cf03a22b6c32085690006073c0508abd155a0ff45698607040e254431683d503be2a6c9d3824b0e062474492835d106a44c443e885f0e461c8464d82e905ce030c0e28593029a1654a3f88a9098a12cc0f782788187092c06180c5053a07bc33741df800602c41f393a5036a2b5407d804282d3000c66d415787aa073c0ab85bb27062aca0abc1cf09be2b9a0aac3990cea02bca5140d5a26a20bc1ed94d903621be4048934a8177035405d402983fe17348bd81fd08ad000e0e58002804b009401440d580320352014c38f09a60b4200bc34b0659000e00b800307be0b7c01480b1036a158404fc0df022e01d603c81568053077c04f8003002e52f416f841f005218b403a8707166d01d604f8003002e0b7c20f80290c5a0e6429a860707aa1bf49179383123a24944938809116602ac3238b5f00f24d1c0aa815900ea059c35d40298006005c16f83df0732106c1f4841f0a6a181c04f8169297a2c3c58e922f0c56247449391311166324c3eb864700f22c643be863b19e201d401485b702cd077e04f8003002e52f416f8399083e077c1138b3716621c7c05a860907aa4d2c37c835c844f000c00b809f07320b7c20f81df00f208943048b5507aa1c7c10e835d16a21be48ae934b015a083a112c53f0ba9087638f82e523da08d414f8a9c83bf000c00b82df07be0e6420d83b5083e027c0b494bd161e2c7458a860907aa18ac05a820526962c4c37c82650f9e2c5c48e91310372324c58c409f813e14d40b483cd0006005c16f8399083e077c59686fd179a1c7c4978933226a20248fe87490ec650420efc003002e0b7c1ef839908360ec49fc815f99c61ebc68b409f82d20f340018017297a0f7c16f8399083e106c1d881df163e2cdc598809f0b1602d43048b33040a16ec0af41df82d2005c00183df05be0e6420f841b0762077c0f2c0b506e1077e5aa8b25013e162c1bf8b4e82d3000c26a801681ab156418240a985ba0ef200bc017000617f405883e7036a045c167800280eb528c375802c802f07440ef8b11015218b411293c90a6a01d4303800307aa1bf4917891d124a249c40488b30c8e01e431f8017167e1e4401180a50cc22cf420c85d10b6e07948bc40178b762cf40558b2f070e0a8400b8168815720d41fc82e51aea21f414b82a30e9902a600181d116420f8c1128075168a02a405580790c7e093c06a8b2f05de0a840cf821d096103569e486fd0726000c1f1862d0a6a181c320864711b6237441a88ad010644d46ba91fd01821d8c16e8675014a0d2c59e854f01aa10ec257857107764faa0efc22700e9052e1e7941480eb074411293c902962d0c3168075167e) (ReplayFast.packedGroup 6 0x87c39d9092843f1cdc84342099f8a3bfc0bf90848407070c23f8f2e8387059c0db849508fa3c720dbc499092e17da0cfc19f0fe1069e160820882cf141c9e6849b090a434a0afc5e726b1056e0e681c7167504a6a368139000d036616581d303ad02b6056822f05960c6a06ac30b05920c7a056c2c9059a073a015c02b1dda3bc2015c02b0922121482540ab8dfe0f641f582cd06d2503a014c21f01561fa458586330fde2bfc1e792850a8a15243018b030dfa4e0c1ae802915f102ae9fb821e813f121c13940858cd217c203cc6ff1605010e18284a701b5009608e933a802f080c0db401380860e6c112807901560b7404f80130256021c10e828904d60a045a281090c2a0f6c0e586fd010a0d74168871502ce18940d0401385ba027c0558043073608941f180d503f6345c9de858f195e2b743278017038602b4384802501b207ac31f87f1002500960739235004a01d206ac39b044a01e48a385430346134c094846b0a7633d2055c39b03420e6c03c820f0156076401940ab80f20e6c0ac820f015a056c11280df01a2068c025828d0d6a46441b0404380860b7c1ef839b08360ecc03c934722f21ac4107404385be0f7c1cd841b0806027c62494bd044a042402182ff05e60c0c382830480870b7c1ef839b0836100c08481550762108c04f8c49044a0e940558297193624bc89a839f05be326c4988807125e0f7c20d83b30516053c0528dd5226a0b7c292804307b60f5410081ee8087149489a83df0836100c3e680430ec6162407d80d5270607c2055c207050a069c0dd846507b614cc37e891d124a2024055815f04c90a5e3c082a30e0a0a5a1d2c1b903a21e040eb81dd037200fc232409f8bfa02c41f3809f03690c8619086a90e7e1d1c887439f8546119414b43958752394a17ec3ef04d30f3ca07400186761d4c13487870002168a001c00305f9040e001810286ff000c3084033800600ca003c003000d078e00181e280cf000c03343738006154a1a5c0031b210d1e00192d88687000c6be433f80064bb2196c00318410c7e0018aa48637000c5b7430b80062ada184c0030a710c1e0018c5c860b000c5de430380062cd2180c00317d10bfe0018c1a85f3000c60842f380063092174c00318a50b9e0018aee85a7000c60f42d1800630ea167c00317b90ace0018c5e855f000c5d042a380062d7214bc00318ad0a260018c3e850b000c630428380062b62140c003186909ee0018b7884f3000c5ff427780062b1a139c003180109b60018c0484d7000c5f94265800630220edc00303b509660018af284a3000c567424f80062bda126c0031525090e0018b7e8463000c5cc422f80062e22113c0031739087e0018b08843b000c5a0420780062d820ffc003133d07c60018b5283df000c59541df80062d620eec00317ad075e0018b1a83a3000c5f041cf80062f1a0e5c003188506ee0018c5a8373000c5f241ad80062e920d3c00318a105c600a801f084d05461d3934882633e8c2f993b0810f000c0958bf316820f4c61f8033178e0fe409881511712092c0b88c11010e49e4060885b01ce14fc266417180062e2412583f907a61e4c20383870c7e03fc38a82c90dfe456418b891d10ca07720a8c003178e30fc0198bf3039630440a883d308ca1bf448e8925106a20246ba8683015505461128c348263000c0958bc7187e18c45a0861717e60f4c621871f19f24e0c1c4835d125e30d45c486f9226a28949ce8c3a810b185c042412b800605c40d38003035a05c4098803302a210240e4800307de2d7459a836505ca06e427c8257018624742208a2516a62d641cd8357016a068c0d086a102560032061c14f018506e60a782e506ca0b3437f80c70426092444480c3906a21b40614151800605c40d683ef026206e40e48b3516360d941658150835b000c0b881a702620a840b8863f1a7603fc0dd81b882a3000c1e78413035a222c5ac913502a211045a941cb8c7e03fc15081bba746450401641b980060fbc0e48b1b1612127c37f82bb0367092c109833f196d04c600181710262069e0e48b2a8263000c0b88033026207240d34131870e000c3f881c916ba2d8431781b3163603442e9800302622c220d9c00316c20f3c3f882cb270641245a982bb036504c616686ff20e604c438741b38a7e175427c41a780062d745b08251166905c6a0e8011802207240b883cb165a0b3437f8545250a180c1f7940f05760a9458e4171a50a180c2a283cb0dfe1f3c1ae891d0e2a20d48df80c10ad64d1a008c1c9002207c40b8854916a105c65af86330a8a4a1430186fd27060d7458c80298e2a509a008c54902e218c40d3801116aa2c5467c892f226a28949f48b4e802318c40d383c90c26004457c8b1d08821bf448e835d22621c546498b0f0c6e151494283870e2600a2008c545079218c49c18441161624a44068637250a004438985e70bd217ac8bc82dd0aae06cc0744029a49a0b74014821f228211c20d3cb2d164a0f3c9c186130dfa2c341ae8715085d05c62a282a4810b042c2a78a25123a249c454880b010a48ca0b4c00316f228945ce415780062de40d68b9c824f06ec11881270f4a123485c41278932520a08fcfef023e464208ac39305e60452061cd75017b47c41a2408787aa0b941d28d74810b183c3b484c9099609dc25a40838c1e)) (q (ReplayFast.packedGroup 6 0x540e0400b809a114c989857b005e002a06ec6130989031e1f580c6813f1eac386407d8a7e054a00fc01f026d01de24480a4802f0adc00b4067874a0f4202bd42d048d006e1cf8282802f520400d8013002d008e307861703bd005e011801b002e122c01680570ad100b60e680068047006c00b80330c7a122c3c8826b00260a0c01186c3005a0b443b48a251246249445e88b1038e087402b82810dfa01dc05280b7250500b695385510b6e05742d7802d0a3e178a011c48b0506005c3c8839f04fa15a200dc48b0036073c117801704d600cc3c880ad0dfe0aec03e816d0736008c82190411dd2019c05284910d86497481e407d8036122c05681cf045e1bfc1fc824b002e09ac18b886505761e44141809f05f20e7c172806504fa01f4145409f89160a0c00b826b0f22101c36183850e2a15a41d0827d249e0b4200dc09f0036036e0e6831e8037027c06d801707de0b1c12580dd06621bfc0638277074a006a06ec01701b6027c16380dd060209441b5801a81bb0fbc06d809f04960b1c3c884070d860e1406e86ff0216216c48e8597122647fc01d81cd1eb9042e38a83cf0669027e24580ad073605b400b80330f22027c13d806300ce0d94121409f81b6027c16380170216046615d81b28217018c180409f81b6092c163839b02da005c1e780330c7a1e44198806706ca027c08c81c903dd027e1cd809f1fde1b4c97485b5261e179c2fd8159021646443488684813f0e6c019823d013e1bfc0f693d480cf41048238ee900ce40fc7f7823d242232a405284912079036e06d81cd0615036e00b80db067e0c6c1e783ef09160df405686ff281d037600b80db003609dc0d9831e80370fbc245809d0826222c89a801701ba09ec13c809f00360a5a06ec48b013a104c44591350882005c0d981d302ae00a400d823081b70ef406d40178722005a029c441068614f417440178f220374149863d0fce0e9c00b83b106521ebc75083250766520415b80531d02122c2b4933b023a009c6b881fb0e1d0476361846d0cee058435e40dd802e13fa03ec3db082a4562029d42b002f008ca408016805706041044017825a0adc2458569002e04b429f802b0f22070c02d8cbb0e1e05f2015c02b0f2246e415b80a509161fe402980ad0e1e0d0c828906709263bd2029c48b056e04b42b483e5005602c46d8838a8057005c15b812d091614fc00380dd06e61e448dc81c3023a04bc02d891a802f1e440c682b7025a014c0528e810c7a122c3c887c30f5e04c43f386c307620e9c1d983b52916016ca2b807d0cfe10649d88ce30c0a3a04a2b807d22b602b436f8017046e00ac6b885170e1e08eca4241319d0204c2096ce810f2204b40d181310c7a1f9c13883b1074e134ca2b80cb00f9068e3c8818d8f7a4adc093412d856e004c09680a51d0218f43c8853f0ff21c3c0be87bd0eea061c3f383b31ae2009c236826682fb3a0431e879102621f9c1d883a70766515c6b8834082631b8c0c340539d021e4402984c307620e9c0c394570f3902362e580a48117152c0d081a30ada059c256934f009a17fc22b87bd0b5a17bc1aa8e3a80e70ebc003404f80e600140278cb10262127411480e680e70344039407f86421aa420783ba80e70d4c0398b8d000a013c6588229026208149a74073800a013c1168cb1045204c41158353269e01cc260849d08e6147c10f83210d52105c0be807e80e73fbc1a9934f098200140278cb102621274239822b045208b415a808d00e6147c20d84f506421aa420b818d00ff0c24409807e80e7013c6588353269e0014098822900e600840458204811b013c355800501de00340468351061e4ddc1054353800a013c6588353076e08ac002804f196204c42228104883703dc28b4353800a013c6588131088a08ac2bf8104856b0ad41a98fee882f3bbc779873b1ded103e354873b0e8241b20cdc18b030904160d18185000d03ce07980f7033604120bec6af032a05f47da4181830206543634127824e33120c0cf2703023b22201c16506963eda1fec16506963ee2161c2c300650d66037835887e30deca5843e986f6044c19543d184a20d9413b41678956059c05241b784d60a240db81ca879b10ec05241b38dfe06ca1e4c6330e3e2f3425182c91266219c1d043c599a6001a085c7bb078a1efa082c51b000d040e081824d04ee042c1734103820604140f743c3838e2cfa0b0c63d00de1b4c07b8160877b073418581c903ae11341678a25123a20d417d803307de452c03185990286074406f863128e50df630b81d70c1e184c1678c7703b9080e0a1915c83c7078c140409d879e0f6411740558812027402a41c387ca069417793010f3e1b0c23186d10dea1b6400b8326836f052417c416782ce070c0db82031e3505de0bb8eba84f309eca18827885b30df420082d908360eac2d3403f849a0c7c127803f22b10eee833873720d10eb60e381ee869b0904123834d12b90006360800082ff05fc7ea908102fa3c6a0bfc3ad1f8605fc77e43ad8302065476343a586d20dac180439f84d60b4425382f886c3129c18142df8616010c1674105820a09ca160c6ff0c421f3a14bc6ff03a6075c0f7836b03670fb40d9428b843a0f3c29281d703e207bc16583ed0dfa0daca0741bf837e5362112c2dd22dd087e843821f212e1d0484a421fa10e) (q (ReplayFast.packedGroup 6 0xf5467c83f3125e24c449a87fd10e220e41a2829f0b9d030e06183b1040e074c18180bd03ae0fcc1c68423179a24c489888710286004c12681af068a08340fd8ce30f5e08fa0a1c3a7076200a40d181d48187030c89681ee8187030c1268207017a075c0e9830305f60f54078819d0f6e07c2061c0bd03ae004c8b58029030e07ba05ec1d306061004170817302862474494883510da0b540f782e507ea221412480c3040e07141268367035e02f42e740c382e6074c18182d503de0b940a1892907ea2214124891d05c210043f5801708460a8c1b180c2838b05cc0e9830305aa07bc172814312520fd44428249123a44c441a82e1080218cc3ec8715057e030410181c482e70f540d1825503dd050e0e98303028600a400993b9049a09543f581ef01e2081c917817303e1050e37f8d2f0f961f3c0f887630bb2176c01182e126b60a5417081d3060607bc1ab8143040e107c0ce824c8287074c18182e5081605cc12681db0732112c41d81a12286050c10782a319261e0411a8931198616820e9c1d305b2075a0e9c03303a607640f0c187005107661ef80330625061e12582c90dfe0fe40c341d58dfe216c48e85971bee1f2a0c3c317125e2f340c341d3a1c607ba033c067022a0a0a0e1c2c9058106c6a1d80b10c9d06be0a28302834f386c366419d8ad2071c0b98187814e081a0b9c1490207019415140f18ad203c41d68103038e077a081c1c706c103c60818119049a0944173827707ee185c1e982e503ce1da4512891d1246249c43e886b1016092418881b103da06bc048831f07be0b6a063c67b01e23792039d05320ae04cc77c403f9e5a04cc86a4003800601cc12c8007018e00fc1288c93126a20e46ba80c105c214a201fd241000701cc003831f2876093430b80c700060b641c4830a800701cc06387d3000e50ec001803e827b1f4c08c412584ae101445d813c8233049406387e90789031e0928187063e031c053830b05060b1c0b9811904ed05ce00381c902720932063c007014e0a0c0e4824d02720c7c16686ff0066102400b825904ee031c69d8250818f0fbc1728365018e05cc12480c31111061e092814d800e108414181c9049a0f9c0a64125849e1524003411580ce0be41b3826a8227142c15e40e181c20ac403b8eea81c33bbc052904c81bb3be4158906081171b9404540c5a84200ca01ac24b0e3e2d9c497913510ba0fec1ec8389062e165c48987fd0f96183c01d8755006902ae38f8262813f027c055829d05323eba055cf6305363d9a04fcfa91f760aa47b240538ee20ca4a428d8a80a31bfc49b403385ae038416e834300a2069c20580530066027c14880e1058a02fc0b6811506620bec03181c9012b183c17e836f10ea4674975892510be0f2c0eb82a309ae165c2a78631012a07e406e8f5d0d1a2fd204fc05101c200b2028c2dd03860b7407083430066014c0d3860f07b21f3c492885f00a20a4404f80ab2869027e019805300a20a4416e80e10686069c30783d90f9e249c405892510be1c3c16282e1039e078c10e81b104ea03ec0f6825f07d1014616e80e10686069c30783d90f9e249442f870f00a200cc02982ef058a027c17081cf0ad210141f2909b06f6044c0ce409f85ba03841a181a70c1e0f643e7892510be50d404f80ab85c2078a04fc03307ca0b740708343034e183c1ec87cf124a217c2cb81ed000e248c45e805307120b8417781cb06ee005c19381870649014e17080e1034e157401982dd022a02ac1fc8125013e084c445913500a5027e16282dd0066069c07082e1022a02ac092809387961c3c1a1824b07f20a542ae860f0392014c0ea81cd123a2494048800710c6078443e885f143e165c18181f103da00ec17583370666024c04d82ab013e031425f826e824b1c3c1a182810c1e0e241ec87cf0396249442f83d7286a08740488a1f024a001a0c3c0fb0ec62b8c144412585f205142ae8017024902ae08a82e1034e00cc16b81cf060a183c0e480ab03ae094c18541258a0a05947ef411585ba076417082dd045e0f3c07082310066074c3db81cd035a0c7c8a78125143e045470581870dd9082642f843083ab116c3e740e185ba082407086ff03870b8411740e18412075416e81c30346069c30787cf123a44c4070822f179a0b0c0d640e183aa069c30782dd0386068c3e7892510be50d404882e1006615a429f80e1019e1122104c1c305ba102c0e986ff0ad207542058033071e0b740e181a3034e183c3e7891d124a13e441a913110be50d4102c09107da2f340e48207002e14fc15180e10c6216fa0ecc2d7063507560ea81c303920b5c0eb41d585c20b740e181a3034e183c019822f039e087437f835722b22474898856901a2035c0e58c9b06ba1df438a84a10512324c1c982f903b2088a0e1c1390065069e01982e1034e070c16881390319070e17081c30065074e0e48028834f0b8416b803305ba069c0e1c8e103831bcc2b441a7844e0b3c16882e9031a135c0e68091143e001a0d1c3db07b200a20c6c1c903bd060693780cb03a9029624880a482fb124c0524171891e02920b0c48d014905762e280a482b312140524157890602920a9c481014904de23e80a4826711ec052413188ee0292097c475014904b624d80a482570bbc1f8411d87ce05c2085c133034d0136205812a802b) (ReplayFast.packedGroup 6 0x4cc0a14179800201da024c0010091017606083d305ca47a43c08c9327fa24bc106805d226a0ae48ac831a82ef00e49c0905e82e708f4122804b285104de0c8850281bb419482980a51df101de06e9064807f0ac409b80771e110046008803e81db4b1c076858882df1c3c0c34049809203a20b1c1c9039d017e12d805f08c5030e84180c320fd05760ee83cd059d022e0bf808b0056054c0bc8f0082b70b44083826a80e71044039408d811a05741834147828e41040c88ee8828f063c0c98ef08277071c011413389ee13ba094c00101d1048e86690e702663d0a081d08f20fa0294781403f807e42da07bc3a7279503160c9906280f314fc0ee407180e242c47858159214501c603880a502664342038cf1902623c9a019d48b0d3500a61ea87b6801f0f643db4001800200a400782e1018a07341e1400f80664a1416e80710e1e00cca108545001e000417085e70c3201e407b810303ea056a081c00105c2040c87640f7806615142bc407980e200cca10807880e31184019400f806618d4038800f0c9a00cc32a800105c200cc2a580f70207023408140f785ba1c3c03c910680e300cc30c93be80c3321c186402985ba00a40c0870f0002051c2c680330246152c09481cd03220184766816d0a32347c954807102c6498c07b86e5024e4c8c1958587269d04a62c680290002051c0c0812305ba1c3c0008129027605cc7ef413b82da347c0389263030904a6019854b2551048e0c080290002051c2c6816d00660574091817702ce022c0b28d1f05de08dc32a81850f5e1ea4931948b06b1048e01985450246049c364949f1f9e3f640b08eca8247048c019408b9faa3f640a98eca8053031417082d7058a000416e81cd0b1a04a40c180291622022c5a14129800205b401986390fd20854094864d02ca04ec0b74183838e00020c0c549006504a622f803281171bfc01a40018066152400040698236495c0ab4011802204bc0a98f1680233c940b090ae8003000400880330252001c1c19147011600cca15914109a60e0c8a3806303021a0403c8188802300cc0008215000e0004034803305c2018ca10801080d30e0c019806927d2022c019406980660e0c0cc80690a8a060a0ccc0330706018c8a093e9229a041434080610311055e0cc819d02ae17d4798419d9e3e04b486c41999e7644040ac90e082474fa432940698066186494280328003001c1cd8001000e067403440f581ea048c0cc419d83420414038810c831b3d048728133219501a600080070066068408280ef02d601a40bb88c8800300040034171831a3cc478881711e7506360c690bb025a43120c6c17d014a44020c4c7f9030d00060bb8000830f061c78f8f3102623c420c3c187217605648544187814a04cc86c400185ba00cc38781050c6a163416b928103d219540af86d301161fe40c182370f521ebc03c809b00023cac87680a5216900060c381891dca3b6c0008f3c8313058415890ba830f3c0c0b0907c80f30b7403c4183820a1fe4093407980c2072403c41778a8a00ca0b7c2dd0e1e05bc0b9c1cd00c101e6014870100f1018617082dd00c105be0b9818302de3b320b9c1771f05050e0a190c321de058479c4143828642dc1588f16828701dc0528f2c8207071c0e68b3c81fb4ebc07440e185c24d0a066c0e1209e41640b08ef081930c8c2b440c382663c1a05ec0130ad101661a1870f015a41ca028c5690046014469d81cf00b20a0404ac465124a217c00983d7045d01661508033087901460e48022809f071c1414023804600a400980588047013c0f780230606016412e804f03de008c18180590066075c02881f1012714fc91a80930196039a049c4d301260624074409386f20662028c0bd00a2081c10e83cb0f6d016605e856880a3008c18180511a76075a028c0510066013c0f78023060602f413f856903120dc2028c04f03de1bfc05e821d058e0a54011830303e207042b4837303be158c04a404f817a08740118303009e1e6400b820700a210340eb404f85f602f410e804d039a093201dc167009e049a011c0bd043a00ec1b281ef06d209341b186ff059a0cc41e580330de6008c3e7892510be202402c81d701260334064850881272d2c06f852f012203f202cc6ff07961bcc01187cf124a217c48e9131106a09840c68363059a2e04102809280771bfc05e821d059a0fac1e581ff042609a4444888b0bb21494011860f10c6217489a87cb007601640eb81b30496165c43e81f70d2a0bb438c871d09b1016605e821d07d6084c4449131018602f410e82cd0796016440b80bd043a073412680bd043a1bcc0264059817a08741038673020500ee0ff80bd043a00ec0eb86ff07d6084c4449131059a09a42ec805901871c543ec8731040d01660ff80bd043a00ec0eb820d006611e201dc2cd0dfe0fac109888d10124bec1e5888b226a1f2c42e82690bba222402c81b30496165c01d887d0d2a0bb40fc8841099e1c6446b40bd85c2029c0618363040e02f40eb8bcd125e44c489a817303de44b41d8814319c608043bb802282e7074c18180bd03ae0fcc1b385a9049a004c01440c3840e074c18180bd03ae030c1ce82e503de0e348968bcd0f6e0ecc89881f10ae6050a061c0c303de02f40eb8173002607820b9c0c303de081c31981d3060602f40eb824d035e)))) (q (q (ReplayFast.packedGroup 6 0x14c01e8033000a00341168233001601141f28139034e001c1a1870f007a002c00b801986960062029c03d0066001400686e30d9600045a28fef232201ac06f80b504421c2431f81ea8067003411682330002108c3d78032803b3b0c0ac801c807b000401e90e3007a003410b800b000201540648053077202b202ac03d05de003411682330f5e44a401b4053807a0034116800b000215a41f286e50256037201ec00d042e00f402980ad0016000402a801f8ad2007c02c4055801a08cc00580010fe2051c09e4053801a08b4029803d008b002c2b4403d807a0efc09d403da89a1ea41df83ff001a085c119800b02320c2c19c83c924820102005c045070e018c006805b0dca32bc371806b000245e4057803d01d2004c29f85110016015202dc04500c6003400080e701be206c3728caf002614fc02ac34302dd011600686cb0002015402d87af0f5245e49a386e301de01bc0b59191080245cc1d483ab0cb601cc02280d3011d01ce00686cb268e01bc8c880010ef5016e8d78055801a016c10c8055268e04348bc405f8486053c157405b801a08cc36585212321015600b800480a700041f380b1224a193a01bc0510fe100ae1ff912f1ead00767e387b51fc100667f58ecd0f6a3f240ca8fde801b003400c87b52899006600c800d00021ed400e8059015a007c1cd8568803f000477c80b301d2037c286854720ae0564832401d801a006400f80bd0d3208e400e401f8002007c05882390519007e1b1800103ca008c00f83ef017e058c1658076803f008c0e78281012a15a200cc00d0002006411c801f01ee302a00fc00d003e0e6c1cb831f039a08ba00fc00d0032000437f801f20e63d04166839b072e441c0c88282803f1ed400640198d32000411c80190812007c65381f300aa4b4c05a83950f6a1ecc8e6401f80020214313805480331a640008019296a1c2c378943f0055006600c83970009006612b85a6801b006400f8001047a003434c86df006e0a1c3bd403780023a4c86386270de20154015c6430009006600f8001047a003400c80050dca00ac14388a10e1e04e4049856880571b143f8800101d2037c2868d790246030c03981cf0e3e072a00cc01f001a00aca0d8699002e0064384867b00261ee40a6806702ca0d2c09b8ec28057007c000800d0e1e02b43728371000213cc47b80cc804f13e41b68162803f000411e800d003e3a4c86386f1287e1c3ca1d8023000216e474984230df21b6c3d786e5004e06fc29780e911ee02bc06680d503361382013c0010e1e16e4a1d853f087a03a447b88a1015e03341ee90e305e2048406a873f0652113c015401f8002108c11e800d00260a1c0fe92410dca1ea407480df054e143429f80750a22001c08280f301de16cc09b807c803b007412d80a8801b000411e8001003e07940064019a24a005c0438568801b1b9400f801902721a7c000853f01d2039c02380a3015e0344067843d032e15a421183dd21c644b43d483b30f5e1b7c19480530242003401393b127264484066851f00b60354046808a8033007c34f80010416006421e401f800200dc211801f06861ea404d810502e61b9417d82d506ea3e8c081805f01720cec7729031014a409a05cc24305920c1202fd01f1dea031448b4037803e0d0c00080370f521fc4082801702e61b9436f819f1f46061ca4f8ff7268e02b41fe40378db6007c1a18001017640e48398f410cb2063c140822f0dca50c47d181f5124a432c404803721f21d2200fc69f00021b7c372822103fa3e8c02f924100264d2c211800701621ea43d780f1020a03b493b801f00b604dc238807d869605fc76281311d95017e36f80bd00020f9c0588cbb01d2037c0a8828f0bca144c12d805f004e00143c487e6805f4e94016c28302b60a2200dc0f900f900163f88004802309047f78166800b004400d802d0ad202d429f8467037a00bc11d83c1000a02a2017c001069605940308fdd0e7e1d1c7f68fe51dae1b12016c02d045e00440e5801b00021bfc040856908ce00bc95f81cf015a4862017c0d100220a0c29f80010c4602cc21a8c87005e042c18681b6805b006c00880b9005a0b3406d402d8a7e00046f18de100c215a4311802c8173006c0088001015a378c03080b90ad10186000834b028100b60598060803700b400d40bb8e1e0d0c84e401b81760274008800700020be40e58281045e051430987030e1e016400d835d20e63fac06883910e2a1cf42b482bd222a0f9411681a6817700b41408011000e000400d839103f60f8c05d83db0e4e008a05dc1cb0f6e073c08085688037072c17c801104d6006c0db84dd038e1df413e8022805b004401640778c26052a008c0e300ee1fc405d801300020e6c2e68247195e1b2c371810f0a7e01ec00884f90dfe044c8ba908b1dae047a089cf4121f6054c872410f8e1e0d0c7a090e502b2441a071c0770002499203bc7f101760004071839b048a1fc400980010dca01dc29f870f068601647d1818d01a2044a03bc6e50026000415280ad00ed038e00980cb045a00ea065c5430a7e32bc38783431f46063205dc01300021fc405d870f068601641cd825f220e3d0410d80cb0dca1d9a065c12d014a445486586e30352400a05dc0130a7e038c0568179069e032c05d40e3821e12dc29f863b0002034418e802f01c6) (q (ReplayFast.packedGroup 6 0xb407d817b0026002c00780430802031c39c4013801a000c136832d094e0c1a007c00902120034001800b0a9e003c5e68869125e0c0404182fe801f00240068003020e0992005c009001a000c159827302920b4a004c00d000e000c0b68009083a014400b93a5039a00b2004c00700024a240038b450006005c00481cd00160034003800302da00ba005c00302da008c06c804e8013000c0b6800d022a05941a5800b000201842018fb30f621eac7de8fbf0d121acc2b480011f6a001c0018009274a0232004c001000e02c47a581ab04c238bc76088f111ea00c440e835f01320024044400d87220004003800b1a2d001e001816d000e1be41a184670dfe0102003c0070a7e0a940074007801e0a940098007001e100438780010016150c00a800d075646540ab401580260e5c003400d9892003a003c70f000e002c00082810fe2072c04e861320e6003488a4013801e001c001816d0016000439880d71fee1c3c03f85432896005c3c9832f06fe0d2c7ef400f8026001c001816d0002003c05681cf0dfe020400a801b003215a200dc0070006005c31f824b07f21bfc04e816d00021c3c14083fd1a5e101c3c980ff123a1c54431887d055a0b8c1069294803318fc003801705121f0c00186230166119c25b80eb0c02189c0ad80250ab50056056800302da00043f8801e801f000c09d8013000250ec1f083430e1e0c4c007801526e206e200ac1dd28622474898883500060c140a2861307b205b4005800106ba11bc2e78c9b0e2a0744060877d0e8609f40ae82df0b22414439e90c4801f0004a1d870f0686004c16490730fd6003c01a81ba801f0004a1d83430e1e004c16490730fd60f841898015001e0bca00ac00128760d0c387801305920f84189800302da08240a28fb9251e0054164824b000605b40bb809112250056000943b06861c3c001838d018a410a009c00302da0c6c0208003000e08bc1f080010626090c0a2943b0462184c1a18013014e06b43db8bcd07aa24bc49a827b226a20e41c687c90b9e1d8c0608319246a0392009c5430a5e001c117943b0462184c387834307c2000c0b680010626090c0a280a7035a18cc3db84e7179a0f54497893504f60e5c89a883911c216443e485cf044e1d8c14c83cd0632409c3668fd0800f0734001c00b00020054009800705060064001831f059a04643e987f120ee41ac39d853f20c1000e0098007224a000a00cc013000e000c89287150026005414183cf0006001c05983ef063e0b3437f81190c660d74495860f0a5e0bdc1734013800601ec1cd800300160004123801311c24d3c00c40138002002c123801319520066000800b048a006c009870f00fe0d0c0018015003a0cf410c80050032102407a82f50042045c8bc401d802a02b42a180268037004c38a80150016000400d839b048e091400e81ed007614bc1a1874d1202217404e91d10462165c0ee401b802a002c00d80ac803b0054005801b867a1cc40024015800650ec1f08007002a32d400983430e1e007400d4027801600048338ef502fa414200ec0032876001c00081548037002c22881708007002c0008003003a0e1c00d803709e2004c1228247019600ea00dc3870046002c00082d900c6107c009801b037206b41b681ed048d006e30b80011eae0f1c1d480e100260b641ff83870016006c18d91590dfe24741ae883522621c5464d90c902aa1df4060802b195e149c2978079012e17b421c811a803700041c48bcd0f6e24bc1189135003605a200ec0030046046430b856907fe0b641c0830b0712089418f400d8e7a0d72001c00d003a046400187d300090076011800b00020e6c1228247041a07b401d801d004e107c00983db006602e401e82c9035a1edc29f8230807b074418d81b908de01e2019c03303a20c6c18281b9046a0e8c687403386da090c0d680ab055d009e00e80010736002c12381ed010e50cc0138022803b008c00e803d008a0134009801d0512053c13582e507ea0004005839b048a0834123822f00664562022c023003a00f40e4801d0002002ca19861707360a241179159123a249c41a880b1aea0304350809128f613a201ec02303920be200ec0010736107c0098c49078e0eac30b801d048600f4179401d80020e6c20f861718920eac1e38013003a0abc142803d8dfe04441ae401d8002002c1cd8245041a107c9b68c49075610040098247003a06b41328347029e45641728033923a20d44368d75069203043be86a1008e015a00ec001192618bc4978935226a20e48ac805f04f601746ba400d8046003400e8019802e00141cc80010026002c1088665268e00640198247009604fc92985ad26da0d5c2548068803b005c002801306861bfc00e835700670e64005800104224d1c123804b041d007600b8005002606b41cc800b06362f3449791351ffa1d8c3de80190cca494a00cc00b00020c52006c0230232094400c800d063d006630b83db000e1bfc0e1835d06b60c2a006c61707b6046400b8005001a1be41ae87150e3e4f9c185400d800e02d400b80a10009002e005803d006600740068007000650ec03280f0801b007401e800d045a08cc00586cb000204eca1d83e1026a06c421191910d220d0c387806f0031007601e8005001600cc033800d04661b9400b8caf0696059400e8fc28067) (ReplayFast.packedGroup 3 0x1c001816d038e490401193a505bd00260038005001a000c0b680092876002c92080f0801701940054009800a00240038003001e008c0bd93a500260f5400a87b705e6129c159401580060bfc25382e880270014003800f004602c401c800902f6000c0b6800d023a463c65d85e5001602dc000830104ca05145e68935289a20e42d886d50b9e3fbc9a580c102ea027a007c1c70005001600181cd000a001c001816d0ad24494004800d039609ac1408029039d0016003800302da15a41f380b1036a32ec2f581a5274a0024002810100960492005c003039a0034003800302da071c01181a507ce02c49d28905036a))) (q (ReplayFast.packedGroup 2 0x243d487b50b66062c082401d800a049a00cc071007e01c400c8f0d025e3c6a00dc00100da039a00cc07102a60584852400382be000a00bd40d00050056942800280271c4c001400f8c6a000a006c6370005002e32a80028013186c00140078a92000a002c5450007000c0029249000d000e00680050012) (q (ReplayFast.packedGroup 1 0x3400984570d3a529c9a7800101ce03441a684590021000e0068003000a0004009801701f9000e0028001003a002c001801901ce04a400d8015001e) (ReplayFast.packedGroup 0 0x1800522f6001402480070006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38120 : (runProg 6 (evenMask 217) (s38120,get4 s38120 0) p38120).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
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
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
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
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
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
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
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
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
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
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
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
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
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
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h56 h62 h64 h68 h72 h79 h80 h84 h103 h108 h124 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s38120 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3325,(R Z7530 u64 64),(R u1 Z3 1)⟩,⟨(R u84 Z923 84),Z4452,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1581 93),Z5633,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2328 109),Z6528,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z3594,(R Z7698 u108 108),(R (R Z167 u8 8) u20 20)⟩,⟨Z1134,Z4906,Z1134,Z1134⟩,⟨Z1825,(R Z5992 u68 68),Z1825,Z1825⟩,⟨(R u113 Z2519 113),Z6662,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z469,Z3827,(R Z7818 u108 108),Z469⟩,⟨Z1315,Z5092,Z1315,Z1315⟩,⟨Z1974,Z6178,Z1974,Z1974⟩,⟨(R u56 Z2750 56),(R (R Z6832 u68 68) u108 108),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z575,Z4142,Z575,Z575⟩,⟨(R u124 Z1446 124),Z5454,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2182,Z6390,Z2182,Z2182⟩,⟨Z3018,(R Z7181 u108 108),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3382,(R Z7587 u64 64),(R u65 Z26 65)⟩,⟨(R u84 Z972 84),Z4514,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z1656 u80 80),Z5693,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u109 Z2362 109),Z6560,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u72 Z276 72),Z3647,(R Z7731 u64 64),(R u72 Z276 72)⟩,⟨Z1161,Z4959,Z1161,Z1161⟩,⟨Z1850,(R Z6024 u68 68),Z1850,Z1850⟩,⟨(R u113 Z2553 113),(R Z6698 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z495,Z3875,Z495,Z495⟩,⟨Z1350,Z5116,Z1350,Z1350⟩,⟨(R u103 Z2023 103),Z6216,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2802,(R Z6853 u68 68),Z2802,Z2802⟩⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),Z4170,(R (R (R Z616 u68 68) u80 80) u108 108),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨(R u29 Z1473 29),Z5494,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2215,Z6426,Z2215,Z2215⟩,⟨Z3051,(R Z7291 u64 64),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3488,(R Z7636 u108 108),(R u1 Z44 1)⟩,⟨(R u84 (R Z1038 u68 68) 84),Z4551,(R u84 (R Z1038 u68 68) 84),(R u84 (R Z1038 u68 68) 84)⟩,⟨Z1735,Z5742,Z1735,Z1735⟩,⟨Z2435,Z6592,Z2435,Z2435⟩⟩,⟨⟨Z300,Z3718,(R Z7752 u108 108),Z300⟩,⟨Z1199,Z4982,Z1199,Z1199⟩,⟨Z1924,Z6072,Z1924,Z1924⟩,⟨(R u49 Z2590 49),(R Z6767 u68 68),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z511,Z4062,Z511,Z511⟩,⟨Z1378,Z5143,Z1378,Z1378⟩,⟨(R u103 Z2061 103),Z6260,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u56 Z2852 56),(R (R Z6877 u64 64) u68 68),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u16 (R u15 Z732 15) 16),Z4336,(R u16 (R u15 Z732 15) 16),(R u16 (R u15 Z732 15) 16)⟩,⟨(R u93 Z1497 93),Z5533,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2247,Z6458,Z2247,Z2247⟩,⟨(R u124 (R Z3104 u108 108) 124),(R Z7342 u64 64),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3533,(R Z7666 u64 64),(R u1 Z101 1)⟩,⟨Z1095,Z4604,Z1095,Z1095⟩,⟨(R Z1787 u39 39),Z5856,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2496 49),(R Z6626 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R (R u72 (R Z401 u68 68) 72) u80 80),Z3763,Z7782,(R (R u72 (R Z401 u68 68) 72) u80 80)⟩,⟨(R u84 (R u72 Z1244 72) 84),Z5015,(R u84 (R u72 Z1244 72) 84),(R u84 (R u72 Z1244 72) 84)⟩,⟨Z1950,Z6122,Z1950,Z1950⟩,⟨(R u124 Z2668 124),(R Z6809 u68 68),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R Z559 u79 79),Z4096,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1412,Z5186,Z1412,Z1412⟩,⟨Z2144,Z6358,Z2144,Z2144⟩,⟨Z2942,(R Z7035 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4396,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1529 93),Z5572,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2306 45),(R Z6490 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3258,(R (R Z7382 u64 64) u108 108),Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3335,(R Z7539 u108 108),(R u1 Z8 1)⟩,⟨Z927,Z4474,Z927,Z927⟩,⟨(R u93 Z1594 93),Z5646,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6536,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨(R u1 Z206 1),Z3614,Z7707,(R u1 Z206 1)⟩,⟨Z1142,Z4910,Z1142,Z1142⟩,⟨Z1829,(R Z6000 u68 68),Z1829,Z1829⟩,⟨(R u49 Z2524 49),(R Z6672 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z476,Z3847,(R (R Z7829 u64 64) u108 108),Z476⟩,⟨Z1323,Z5097,Z1323,Z1323⟩,⟨(R u103 Z2008 103),Z6188,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z6839 u68 68),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z579,Z4148,Z579,Z579⟩,⟨(R u84 Z1450 84),Z5459,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R Z2186 u108 108),(R Z6400 u64 64),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3026 124),Z7227,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3417,(R Z7596 u64 64),(R u65 Z31 65)⟩,⟨(R u84 Z1016 84),Z4518,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5710,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2383 45),(R Z6568 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z283,Z3670,Z7736,Z283⟩,⟨Z1167,Z4966,Z1167,Z1167⟩,⟨(R (R Z1868 u68 68) u108 108),Z6034,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u113 Z2557 113),(R Z6708 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z499,Z3879,Z499,Z499⟩,⟨Z1356,Z5121,Z1356,Z1356⟩,⟨(R u103 Z2027 103),Z6228,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u103 Z2829 103),(R Z6857 u68 68),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4187,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1485 93),Z5510,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2233,Z6434,Z2233,Z2233⟩,⟨(R u124 Z3083 124),Z7320,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3495,(R Z7642 u64 64),(R u65 Z68 65)⟩,⟨Z1042,Z4568,Z1042,Z1042⟩,⟨Z1755,Z5760,Z1755,Z1755⟩,⟨Z2469,(R Z6600 u64 64),Z2469,Z2469⟩⟩,⟨⟨(R u72 Z329 72),Z3729,Z7761,(R u72 Z329 72)⟩,⟨(R u56 Z1205 56),Z4990,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1931,Z6082,Z1931,Z1931⟩,⟨(R u113 Z2604 113),(R Z6771 u68 68),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z522,Z4072,Z522,Z522⟩,⟨Z1386,Z5151,Z1386,Z1386⟩,⟨(R u72 Z2071 72),Z6272,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z6916 u64 64),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u16 (R u15 Z780 15) 16),Z4351,(R u16 (R u15 Z780 15) 16),(R u16 (R u15 Z780 15) 16)⟩,⟨(R u29 Z1501 29),Z5542,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2255,(R Z6466 u108 108),Z2255,Z2255⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),Z7348,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3564,Z7674,(R u65 Z125 65)⟩,⟨Z1108,Z4652,Z1108,Z1108⟩,⟨(R u103 Z1796 103),(R Z5962 u68 68),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2506 113),(R Z6634 u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R (R u72 (R Z405 u68 68) 72) u80 80),Z3771,(R Z7795 u64 64),(R (R u72 (R Z405 u68 68) 72) u80 80)⟩,⟨(R u29 Z1261 29),Z5023,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1961,Z6136,Z1961,Z1961⟩,⟨(R u49 Z2687 49),(R Z6818 u68 68),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z563 u79 79),Z4102,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1419,Z5422,Z1419,Z1419⟩,⟨Z2152,Z6366,Z2152,Z2152⟩,⟨(R u62 Z2965 62),(R Z7067 u64 64),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4418,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1553,Z5593,Z1553,Z1553⟩,⟨(R u109 Z2315 109),Z6498,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3296 124),Z7390,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3352,Z7543,(R u1 Z16 1)⟩,⟨(R Z957 u20 20),Z4480,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u16 Z1623 16),Z5658,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u45 Z2336 45),(R Z6544 u108 108),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z247,Z3620,(R (R Z7717 u64 64) u108 108),Z247⟩,⟨Z1146,Z4915,Z1146,Z1146⟩,⟨Z1833,(R Z6008 u68 68),Z1833,Z1833⟩,⟨(R u49 Z2529 49),Z6680,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z482,Z3854,Z7834,Z482⟩,⟨Z1332,Z5104,Z1332,Z1332⟩,⟨(R u103 Z2012 103),Z6198,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R Z2785 u126 126),(R Z6843 u68 68),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u16 Z583 16),Z4154,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u124 (R u84 Z1454 84) 124),Z5468,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨Z2198,Z6410,Z2198,Z2198⟩,⟨(R u124 Z3031 124),(R Z7247 u64 64),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3456,(R Z7613 u108 108),(R u1 Z36 1)⟩,⟨(R u84 Z1022 84),Z4528,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5718,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 (R u15 Z2395 15) 45),(R Z6576 u108 108),(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩⟩,⟨⟨(R u72 Z287 72),Z3675,(R Z7741 u108 108),(R u72 Z287 72)⟩,⟨Z1180,Z4970,Z1180,Z1180⟩,⟨(R u45 Z1879 45),Z6050,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u49 Z2576 49),(R (R Z6747 u64 64) u68 68),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z503,Z3883,Z503,Z503⟩,⟨Z1360,Z5129,Z1360,Z1360⟩,⟨Z2041,Z6242,Z2041,Z2041⟩,⟨(R u103 Z2833 103),(R (R Z6864 u68 68) u108 108),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R Z696 u13 13),Z4322,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u93 Z1489 93),Z5515,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2237 u108 108),Z6442,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 Z3091 124),(R Z7331 u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3501,Z7647,(R Z87 u68 68)⟩,⟨(R u29 Z1056 29),Z4587,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1760,Z5782,Z1760,Z1760⟩,⟨(R (R Z2484 u80 80) u108 108),Z6608,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z3737,(R Z7769 u108 108),(R u103 (R u72 Z336 72) 103)⟩,⟨Z1229,Z5002,Z1229,Z1229⟩,⟨Z1939,Z6092,Z1939,Z1939⟩,⟨(R u113 Z2614 113),(R (R Z6778 u64 64) u68 68),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z536,Z4077,Z536,Z536⟩,⟨Z1400,Z5159,Z1400,Z1400⟩,⟨(R u109 Z2110 109),Z6284,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R u56 Z2866 56) u64 64),(R Z6958 u64 64),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R u16 (R u15 Z787 15) 16),Z4370,(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,⟨(R u29 Z1505 29),Z5550,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2265 u60 60),Z6474,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R u62 (R Z3183 u61 61) 62),Z7357,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3575,Z7680,(R u65 Z129 65)⟩,⟨Z1116,Z4671,Z1116,Z1116⟩,⟨Z1815,(R Z5976 u68 68),Z1815,Z1815⟩,⟨(R u113 Z2510 113),(R Z6644 u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3794,Z7803,(R u65 Z440 65)⟩,⟨(R u93 Z1286 93),Z5041,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1965,Z6146,Z1965,Z1965⟩,⟨(R u113 Z2714 113),(R (R Z6822 u68 68) u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z567,Z4130,Z567,Z567⟩,⟨(R (R Z1438 u20 20) u60 60),Z5432,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨Z2158,(R Z6374 u108 108),Z2158,Z2158⟩,⟨Z2982,(R Z7127 u64 64),Z2982,Z2982⟩⟩,⟨⟨Z901,Z4430,Z901,Z901⟩,⟨(R u29 Z1557 29),Z5602,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2319 109),(R Z6508 u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3314 u120 120) u126 126),(R Z7500 u64 64),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3359,Z7559,(R u65 Z21 65)⟩,⟨(R u84 Z968 84),Z4496,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1650,Z5671,Z1650,Z1650⟩,⟨(R u109 Z2356 109),Z6552,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R Z268 u8 8),Z3639,Z7724,(R Z268 u8 8)⟩,⟨Z1154,Z4953,Z1154,Z1154⟩,⟨Z1837,(R Z6016 u68 68),Z1837,Z1837⟩,⟨(R u113 Z2549 113),Z6690,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z488,Z3866,(R Z7845 u64 64),Z488⟩,⟨Z1344,Z5109,Z1344,Z1344⟩,⟨(R u103 Z2019 103),(R Z6208 u108 108),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u56 Z2791 56),(R Z6848 u68 68),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),Z4163,(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R u124 Z1458 124),Z5476,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2209,Z6418,Z2209,Z2209⟩,⟨(R u124 Z3035 124),(R Z7271 u64 64),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3465,(R Z7626 u64 64),(R u1 Z40 1)⟩,⟨(R u84 Z1030 84),Z4534,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1712,Z5732,Z1712,Z1712⟩,⟨(R u109 Z2411 109),Z6584,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z291,Z3707,(R Z7748 u108 108),Z291⟩,⟨Z1195,Z4978,Z1195,Z1195⟩,⟨(R u109 Z1905 109),Z6060,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2586 49),(R (R Z6757 u68 68) u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z507,Z3902,Z507,Z507⟩,⟨Z1368,Z5138,Z1368,Z1368⟩,⟨(R (R Z2052 u8 8) u39 39),Z6252,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u56 Z2844 56),(R (R (R Z6868 u64 64) u68 68) u108 108),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R Z720 u80 80),Z4328,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1493 93),Z5523,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2241,Z6450,Z2241,Z2241⟩,⟨(R u124 Z3100 124),Z7338,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3517,(R Z7660 u108 108),(R u1 Z91 1)⟩,⟨(R u93 Z1076 93),Z4599,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1765,Z5806,Z1765,Z1765⟩,⟨(R u49 Z2490 49),Z6616,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u72 Z383 72),Z3756,(R Z7777 u108 108),(R u72 Z383 72)⟩,⟨(R u72 Z1235 72),Z5007,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z1946,Z6104,Z1946,Z1946⟩,⟨Z2626,(R (R Z6799 u68 68) u108 108),Z2626,Z2626⟩⟩,⟨⟨Z547,Z4082,Z547,Z547⟩,⟨Z1408,Z5173,Z1408,Z1408⟩,⟨(R u109 Z2122 109),Z6350,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2921 113),(R Z7008 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u16 Z796 16),Z4382,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5558,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u45 Z2297 45),Z6482,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7370 u108 108),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3586,Z7688,(R Z163 u8 8)⟩,⟨Z1120,Z4691,Z1120,Z1120⟩,⟨Z1821,(R Z5984 u68 68),Z1821,Z1821⟩,⟨(R u113 Z2514 113),Z6654,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z455,Z3801,Z7810,Z455⟩,⟨Z1304,Z5088,Z1304,Z1304⟩,⟨Z1969,Z6156,Z1969,Z1969⟩,⟨Z2734,(R (R Z6828 u64 64) u68 68),Z2734,Z2734⟩⟩,⟨⟨(R u16 Z571 16),Z4135,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1442,Z5438,Z1442,Z1442⟩,⟨Z2170,Z6382,Z2170,Z2170⟩,⟨Z2992,(R Z7151 u64 64),Z2992,Z2992⟩⟩,⟨⟨(R Z907 u20 20),Z4443,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5612,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u109 Z2323 109),Z6516,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3320,(R Z7521 u64 64),Z3320,Z3320⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3328,Z7531,(R u1 Z4 1)⟩,⟨(R u84 Z924 84),Z4466,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1583 93),Z5637,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2329,(R Z6530 u64 64),Z2329,Z2329⟩⟩,⟨⟨Z194,Z3595,(R Z7704 u64 64),Z194⟩,⟨Z1137,Z4907,Z1137,Z1137⟩,⟨Z1826,(R Z5994 u68 68),Z1826,Z1826⟩,⟨(R u113 Z2521 113),Z6664,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z471,Z3829,(R Z7824 u108 108),Z471⟩,⟨Z1316,Z5093,Z1316,Z1316⟩,⟨Z1975,Z6182,Z1975,Z1975⟩,⟨(R u62 Z2754 62),(R Z6834 u68 68),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u16 Z576 16),Z4143,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u84 Z1447 84),Z5455,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R Z2183 u108 108),Z6392,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z3020 u60 60),Z7183,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3385,Z7588,(R u65 Z27 65)⟩,⟨Z979,Z4515,Z979,Z979⟩,⟨(R Z1657 u80 80),Z5697,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u109 Z2364 109),Z6562,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u72 Z277 72),Z3649,Z7733,(R u72 Z277 72)⟩,⟨Z1164,Z4960,Z1164,Z1164⟩,⟨Z1856,(R (R Z6026 u64 64) u68 68),Z1856,Z1856⟩,⟨(R u113 Z2554 113),(R Z6700 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z496,Z3876,Z496,Z496⟩,⟨Z1353,Z5117,Z1353,Z1353⟩,⟨(R u103 Z2024 103),Z6218,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2805,(R Z6854 u68 68),Z2805,Z2805⟩⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u108 108),Z4171,(R (R (R Z617 u68 68) u80 80) u108 108),(R (R (R Z617 u68 68) u80 80) u108 108)⟩,⟨(R u29 Z1477 29),Z5498,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2229,Z6428,Z2229,Z2229⟩,⟨(R u124 Z3079 124),Z7312,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3489,Z7638,(R u1 Z45 1)⟩,⟨(R u84 (R Z1039 u68 68) 84),Z4555,(R u84 (R Z1039 u68 68) 84),(R u84 (R Z1039 u68 68) 84)⟩,⟨Z1736,Z5746,Z1736,Z1736⟩,⟨(R u16 Z2442 16),Z6594,(R u16 Z2442 16),(R u16 Z2442 16)⟩⟩,⟨⟨(R u15 Z314 15),Z3719,(R (R Z7753 u64 64) u108 108),(R u15 Z314 15)⟩,⟨Z1200,Z4984,Z1200,Z1200⟩,⟨Z1925,(R Z6074 u108 108),Z1925,Z1925⟩,⟨(R u49 Z2591 49),(R Z6768 u68 68),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z512,Z4066,Z512,Z512⟩,⟨Z1380,Z5147,Z1380,Z1380⟩,⟨(R u103 (R u72 Z2063 72) 103),Z6262,(R u103 (R u72 Z2063 72) 103),(R u103 (R u72 Z2063 72) 103)⟩,⟨(R u56 Z2853 56),(R (R Z6880 u64 64) u68 68),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u16 (R u15 Z733 15) 16),Z4344,(R u16 (R u15 Z733 15) 16),(R u16 (R u15 Z733 15) 16)⟩,⟨(R u93 Z1498 93),Z5535,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2249,Z6460,Z2249,Z2249⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7344,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3536,(R Z7668 u108 108),(R u1 Z102 1)⟩,⟨Z1101,Z4619,Z1101,Z1101⟩,⟨(R Z1788 u39 39),(R Z5954 u68 68),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2497 49),(R Z6628 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u72 (R Z402 u68 68) 72),Z3765,Z7789,(R u72 (R Z402 u68 68) 72)⟩,⟨Z1254,Z5016,Z1254,Z1254⟩,⟨Z1951,Z6130,Z1951,Z1951⟩,⟨(R u124 (R u84 Z2669 84) 124),(R (R Z6811 u68 68) u108 108),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨(R Z560 u79 79),Z4099,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1413,Z5418,Z1413,Z1413⟩,⟨Z2147,Z6360,Z2147,Z2147⟩,⟨Z2946,Z7055,Z2946,Z2946⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4402,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1531 93),Z5576,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R Z6492 u64 64),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z3260,Z7383,Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3337,Z7540,(R u1 Z9 1)⟩,⟨Z934,Z4476,Z934,Z934⟩,⟨Z1606,Z5653,Z1606,Z1606⟩,⟨(R u45 Z2333 45),Z6538,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3615,Z7708,(R u65 Z221 65)⟩,⟨Z1143,Z4911,Z1143,Z1143⟩,⟨Z1830,(R (R Z6002 u68 68) u108 108),Z1830,Z1830⟩,⟨(R u49 Z2525 49),Z6674,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z478,Z3849,(R (R Z7831 u64 64) u108 108),Z478⟩,⟨Z1327,Z5101,Z1327,Z1327⟩,⟨(R u103 Z2009 103),Z6190,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z6840 u68 68),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z580,Z4150,Z580,Z580⟩,⟨Z1451,Z5463,Z1451,Z1451⟩,⟨(R Z2188 u108 108),Z6402,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3028 124),(R Z7231 u108 108),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3427,(R Z7598 u108 108),(R u65 Z32 65)⟩,⟨(R u84 Z1017 84),Z4519,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5711,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2385 45),Z6570,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u72 Z284 72),Z3671,Z7738,(R u72 Z284 72)⟩,⟨Z1169,Z4967,Z1169,Z1169⟩,⟨(R (R Z1869 u68 68) u108 108),Z6036,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R u113 Z2558 113),(R Z6712 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z500,Z3880,Z500,Z500⟩,⟨Z1357,Z5122,Z1357,Z1357⟩,⟨(R u103 Z2028 103),(R Z6230 u64 64),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u103 Z2830 103),(R Z6858 u68 68),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z671,Z4314,Z671,Z671⟩,⟨(R u93 Z1486 93),Z5511,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2234,Z6436,Z2234,Z2234⟩,⟨(R u124 Z3085 124),Z7323,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3496,Z7643,(R u65 Z69 65)⟩,⟨(R u29 Z1044 29),Z4570,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1756,Z5768,Z1756,Z1756⟩,⟨Z2475,(R Z6602 u108 108),Z2475,Z2475⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z3732,(R Z7762 u64 64),(R u103 (R u72 Z330 72) 103)⟩,⟨(R u56 Z1210 56),Z4991,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1934,Z6084,Z1934,Z1934⟩,⟨(R u113 Z2605 113),(R (R Z6772 u68 68) u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u15 Z524 15),Z4074,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1394,Z5152,Z1394,Z1394⟩,⟨(R u72 Z2074 72),Z6274,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R (R u56 Z2862 56) u64 64),Z6920,(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨(R u16 (R u15 Z781 15) 16),Z4352,(R u16 (R u15 Z781 15) 16),(R u16 (R u15 Z781 15) 16)⟩,⟨(R u29 Z1502 29),Z5544,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2257,(R Z6468 u108 108),Z2257,Z2257⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z7349,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3566,(R Z7677 u64 64),(R u65 Z126 65)⟩,⟨Z1111,Z4654,Z1111,Z1111⟩,⟨(R u103 Z1798 103),(R Z5966 u68 68),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2507 113),(R Z6636 u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3773,(R Z7797 u108 108),(R u1 Z408 1)⟩,⟨(R u29 Z1266 29),Z5024,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1962,Z6138,Z1962,Z1962⟩,⟨(R Z2705 u61 61),(R Z6819 u68 68),(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨(R Z564 u79 79),Z4103,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1425,Z5424,Z1425,Z1425⟩,⟨Z2153,Z6368,Z2153,Z2153⟩,⟨(R Z2970 u60 60),Z7087,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4422,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1554 29),Z5598,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2316 109),Z6500,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3297 124),(R Z7391 u64 64),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3353,Z7544,(R u1 Z18 1)⟩,⟨(R Z959 u20 20),Z4488,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1628 u64 64),Z5662,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6546,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨Z257,Z3632,Z7718,Z257⟩,⟨Z1147,Z4916,Z1147,Z1147⟩,⟨Z1834,(R Z6010 u68 68),Z1834,Z1834⟩,⟨(R u49 Z2530 49),Z6682,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z483,Z3855,Z7835,Z483⟩,⟨Z1333,Z5105,Z1333,Z1333⟩,⟨(R u103 Z2013 103),Z6202,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R (R Z2786 u120 120) u126 126),(R Z6845 u68 68),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R u16 Z584 16),Z4155,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u124 Z1455 124),Z5472,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2199,Z6412,Z2199,Z2199⟩,⟨(R u124 Z3032 124),(R Z7250 u108 108),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3458,(R (R Z7617 u64 64) u108 108),(R u1 Z37 1)⟩,⟨(R u84 Z1024 84),Z4531,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5719,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 (R u15 Z2398 15) 45),Z6578,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩⟩,⟨⟨(R u72 Z288 72),Z3677,Z7742,(R u72 Z288 72)⟩,⟨Z1181,Z4972,Z1181,Z1181⟩,⟨(R u45 Z1880 45),Z6052,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u49 Z2577 49),(R Z6748 u68 68),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z504,Z3884,Z504,Z504⟩,⟨Z1362,Z5131,Z1362,Z1362⟩,⟨(R u56 Z2042 56),Z6244,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R Z2835 u120 120),(R (R Z6865 u68 68) u108 108),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z715,Z4323,Z715,Z715⟩,⟨(R u93 Z1490 93),Z5516,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2238 u108 108),Z6444,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z3093 124),Z7332,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨Z88,Z3503,(R Z7651 u64 64),Z88⟩,⟨(R u29 Z1057 29),Z4588,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1761,Z5797,Z1761,Z1761⟩,⟨(R Z2485 u80 80),Z6610,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u103 Z342 103),Z3738,Z7770,(R u103 Z342 103)⟩,⟨(R u72 Z1230 72),Z5003,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z1940,Z6094,Z1940,Z1940⟩,⟨(R u113 Z2615 113),(R Z6796 u68 68),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z541,Z4078,Z541,Z541⟩,⟨Z1403,Z5160,Z1403,Z1403⟩,⟨(R u109 Z2115 109),Z6288,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u49 Z2895 49),(R Z6970 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u16 Z789 16),Z4374,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u29 Z1506 29),Z5552,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2266 u60 60),Z6476,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3211,(R Z7361 u64 64),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3581,(R Z7681 u64 64),(R u65 Z130 65)⟩,⟨Z1117,Z4672,Z1117,Z1117⟩,⟨Z1818,(R Z5978 u68 68),Z1818,Z1818⟩,⟨(R u113 Z2511 113),(R Z6648 u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3797,Z7804,(R u65 Z441 65)⟩,⟨(R u93 Z1287 93),Z5042,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1966,Z6148,Z1966,Z1966⟩,⟨(R u113 Z2719 113),(R Z6823 u68 68),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z568,Z4131,Z568,Z568⟩,⟨(R (R Z1439 u20 20) u60 60),Z5433,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨Z2159,(R Z6376 u108 108),Z2159,Z2159⟩,⟨(R u124 Z2986 124),(R Z7136 u64 64),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z904 u20 20),Z4432,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u29 Z1564 29),Z5603,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2320 109),Z6510,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3317,Z7501,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3372,(R Z7560 u64 64),(R u65 Z22 65)⟩,⟨(R u84 Z969 84),Z4510,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R Z1653 u80 80),Z5675,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u109 Z2357 109),Z6554,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R Z269 u8 8),Z3641,Z7725,(R Z269 u8 8)⟩,⟨Z1155,Z4955,Z1155,Z1155⟩,⟨Z1838,(R Z6018 u68 68),Z1838,Z1838⟩,⟨(R u113 Z2550 113),Z6692,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z489,Z3868,Z7846,Z489⟩,⟨Z1347,Z5110,Z1347,Z1347⟩,⟨(R u103 Z2020 103),Z6210,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u56 Z2792 56),(R (R Z6849 u68 68) u108 108),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R (R (R Z613 u68 68) u80 80) u108 108),Z4166,(R (R (R Z613 u68 68) u80 80) u108 108),(R (R (R Z613 u68 68) u80 80) u108 108)⟩,⟨(R u124 (R u84 Z1459 84) 124),Z5480,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨Z2210,Z6420,Z2210,Z2210⟩,⟨Z3038,(R (R Z7277 u64 64) u108 108),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3469,(R Z7631 u64 64),(R u1 Z41 1)⟩,⟨(R u84 Z1033 84),Z4535,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1723,Z5733,Z1723,Z1723⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6586,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z292,Z3708,(R Z7749 u108 108),Z292⟩,⟨Z1196,Z4979,Z1196,Z1196⟩,⟨(R u109 Z1906 109),Z6062,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2587 49),(R Z6759 u68 68),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z508,Z3922,Z508,Z508⟩,⟨Z1369,Z5139,Z1369,Z1369⟩,⟨(R u103 Z2057 103),Z6254,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u56 Z2846 56),(R Z6869 u68 68),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R Z721 u80 80),Z4331,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1494 93),Z5526,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2243,Z6452,Z2243,Z2243⟩,⟨(R u124 (R Z3101 u108 108) 124),Z7339,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3527,Z7661,(R u1 Z92 1)⟩,⟨(R u93 Z1077 93),Z4600,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1773,Z5810,Z1773,Z1773⟩,⟨(R u49 Z2492 49),Z6618,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u72 Z389 72),Z3758,(R Z7779 u108 108),(R u72 Z389 72)⟩,⟨(R u84 Z1238 84),Z5011,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1947,Z6114,Z1947,Z1947⟩,⟨Z2628,(R Z6801 u68 68),Z2628,Z2628⟩⟩,⟨⟨Z548,Z4087,Z548,Z548⟩,⟨Z1409,Z5177,Z1409,Z1409⟩,⟨Z2133,Z6352,Z2133,Z2133⟩,⟨(R u113 Z2927 113),(R (R Z7021 u64 64) u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4384,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5566,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u45 Z2298 45),Z6484,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3237 u61 61),Z7372,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3587,(R Z7690 u108 108),(R (R Z164 u8 8) u20 20)⟩,⟨Z1121,Z4706,Z1121,Z1121⟩,⟨Z1822,(R Z5986 u68 68),Z1822,Z1822⟩,⟨(R u113 Z2515 113),Z6656,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z459,Z3806,(R Z7811 u64 64),Z459⟩,⟨Z1307,Z5089,Z1307,Z1307⟩,⟨Z1971,Z6160,Z1971,Z1971⟩,⟨(R u56 Z2737 56),(R Z6829 u68 68),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨(R u16 Z572 16),Z4136,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u124 Z1443 124),Z5442,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2171,Z6384,Z2171,Z2171⟩,⟨(R Z2997 u126 126),(R (R Z7157 u64 64) u108 108),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u84 Z920 84),Z4447,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u29 Z1568 29),Z5616,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2324 109),Z6518,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3321,Z7522,Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3331,(R Z7532 u108 108),(R u1 Z5 1)⟩,⟨(R u84 Z925 84),Z4470,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u93 Z1590 93),Z5638,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2330 45),(R Z6532 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3596,(R Z7705 u108 108),(R u1 Z195 1)⟩,⟨Z1139,Z4908,Z1139,Z1139⟩,⟨Z1827,(R Z5996 u68 68),Z1827,Z1827⟩,⟨Z2522,Z6666,Z2522,Z2522⟩⟩,⟨⟨Z472,Z3830,(R Z7825 u108 108),Z472⟩,⟨Z1321,Z5095,Z1321,Z1321⟩,⟨Z1976,Z6184,Z1976,Z1976⟩,⟨Z2770,(R Z6835 u68 68),Z2770,Z2770⟩⟩,⟨⟨(R u16 Z577 16),Z4146,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5457,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R Z2184 u108 108),Z6396,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z3021 u60 60),Z7207,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3390,(R Z7590 u108 108),(R u65 Z28 65)⟩,⟨Z980,Z4516,Z980,Z980⟩,⟨(R Z1658 u80 80),Z5701,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R Z2381 u126 126),Z6564,(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨Z281,Z3651,(R Z7734 u108 108),Z281⟩,⟨Z1165,Z4961,Z1165,Z1165⟩,⟨(R (R Z1866 u68 68) u108 108),(R (R Z6028 u64 64) u68 68),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u113 Z2555 113),Z6704,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z497,Z3877,Z497,Z497⟩,⟨Z1354,Z5118,Z1354,Z1354⟩,⟨(R u103 Z2025 103),Z6220,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u103 Z2827 103),(R (R Z6855 u64 64) u68 68),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4172,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5502,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨Z2230,Z6430,Z2230,Z2230⟩,⟨(R u124 Z3080 124),Z7315,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3491,Z7640,(R u65 Z66 65)⟩,⟨(R u84 (R Z1040 u68 68) 84),Z4564,(R u84 (R Z1040 u68 68) 84),(R u84 (R Z1040 u68 68) 84)⟩,⟨Z1749,Z5754,Z1749,Z1749⟩,⟨(R u16 Z2453 16),Z6596,(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨(R u15 Z317 15),Z3722,Z7754,(R u15 Z317 15)⟩,⟨Z1201,Z4985,Z1201,Z1201⟩,⟨Z1928,Z6078,Z1928,Z1928⟩,⟨(R u113 Z2602 113),(R Z6769 u68 68),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u15 Z518 15),Z4070,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1381,Z5148,Z1381,Z1381⟩,⟨(R u103 (R u72 Z2065 72) 103),(R Z6268 u108 108),(R u103 (R u72 Z2065 72) 103),(R u103 (R u72 Z2065 72) 103)⟩,⟨(R u56 Z2856 56),(R (R Z6882 u64 64) u68 68),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z4347,(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨(R u93 Z1499 93),Z5536,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2251,Z6462,Z2251,Z2251⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7345,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3538,(R (R Z7672 u64 64) u108 108),(R u1 Z103 1)⟩,⟨Z1102,Z4620,Z1102,Z1102⟩,⟨Z1789,(R Z5958 u68 68),Z1789,Z1789⟩,⟨(R u49 Z2499 49),(R Z6630 u108 108),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z3767,(R Z7790 u64 64),(R (R u72 Z403 72) u80 80)⟩,⟨(R u29 Z1255 29),Z5020,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1956,Z6132,Z1956,Z1956⟩,⟨(R u124 (R u84 Z2674 84) 124),(R Z6813 u68 68),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨(R Z561 u79 79),Z4100,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1414,Z5420,Z1414,Z1414⟩,⟨Z2150,Z6362,Z2150,Z2150⟩,⟨(R u62 Z2953 62),Z7056,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4403,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1532 93),Z5580,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2313 109),Z6494,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3261,(R Z7387 u64 64),Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3339,Z7541,(R u1 Z11 1)⟩,⟨Z936,Z4478,Z936,Z936⟩,⟨Z1617,Z5654,Z1617,Z1617⟩,⟨(R u45 Z2334 45),Z6540,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3617,(R Z7711 u64 64),(R u65 Z232 65)⟩,⟨Z1144,Z4912,Z1144,Z1144⟩,⟨Z1831,(R (R Z6004 u68 68) u108 108),Z1831,Z1831⟩,⟨(R u49 Z2526 49),Z6676,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z479,Z3850,(R (R Z7832 u64 64) u108 108),Z479⟩,⟨Z1329,Z5102,Z1329,Z1329⟩,⟨(R u103 Z2010 103),Z6192,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R Z2783 u120 120),(R (R Z6841 u68 68) u108 108),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z581,Z4151,Z581,Z581⟩,⟨(R u124 Z1452 124),Z5464,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2189,Z6404,Z2189,Z2189⟩,⟨(R u124 Z3029 124),Z7233,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3430,(R Z7604 u64 64),(R u65 Z34 65)⟩,⟨(R u84 Z1019 84),Z4526,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5712,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 (R u15 Z2386 15) 45),Z6572,(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩⟩,⟨⟨(R u72 Z285 72),Z3672,Z7739,(R u72 Z285 72)⟩,⟨Z1170,Z4968,Z1170,Z1170⟩,⟨(R (R Z1870 u68 68) u108 108),Z6038,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨Z2574,(R (R Z6724 u68 68) u108 108),Z2574,Z2574⟩⟩,⟨⟨Z501,Z3881,Z501,Z501⟩,⟨Z1358,Z5126,Z1358,Z1358⟩,⟨(R u103 Z2029 103),(R Z6232 u64 64),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2831,(R (R Z6862 u64 64) u68 68),Z2831,Z2831⟩⟩,⟨⟨(R u16 Z682 16),Z4316,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1487 93),Z5512,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2235,Z6438,Z2235,Z2235⟩,⟨(R u124 Z3087 124),Z7327,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3498,Z7644,(R u65 Z70 65)⟩,⟨(R u29 Z1050 29),Z4571,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1757,Z5769,Z1757,Z1757⟩,⟨(R Z2482 u108 108),(R Z6604 u108 108),(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨(R u72 Z332 72),Z3733,(R Z7765 u64 64),(R u72 Z332 72)⟩,⟨(R u56 Z1216 56),Z4993,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1936,Z6086,Z1936,Z1936⟩,⟨(R u113 Z2612 113),(R Z6774 u68 68),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u15 Z530 15),Z4075,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1395,Z5156,Z1395,Z1395⟩,⟨Z2083,Z6276,Z2083,Z2083⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z6931 u64 64),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u16 (R u15 Z783 15) 16),Z4366,(R u16 (R u15 Z783 15) 16),(R u16 (R u15 Z783 15) 16)⟩,⟨(R u29 Z1503 29),Z5545,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2260,Z6470,Z2260,Z2260⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z7352 u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3572,Z7678,(R u65 Z127 65)⟩,⟨Z1112,Z4655,Z1112,Z1112⟩,⟨(R u103 Z1808 103),(R Z5968 u68 68),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2508 113),(R Z6638 u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3774,(R Z7798 u108 108),(R u1 Z415 1)⟩,⟨(R u29 Z1267 29),Z5028,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1963,(R Z6142 u108 108),Z1963,Z1963⟩,⟨(R u113 Z2708 113),(R Z6820 u68 68),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z565,Z4118,Z565,Z565⟩,⟨(R (R Z1435 u20 20) u60 60),Z5425,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨Z2156,Z6370,Z2156,Z2156⟩,⟨(R u124 Z2975 124),(R Z7094 u64 64),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z883,Z4427,Z883,Z883⟩,⟨(R u29 Z1555 29),Z5599,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2317 109),Z6504,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3300,(R Z7394 u64 64),Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3355,(R Z7545 u64 64),(R u65 Z19 65)⟩,⟨(R Z960 u20 20),Z4494,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1639,Z5666,Z1639,Z1639⟩,⟨(R u45 Z2338 45),Z6548,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z266,Z3633,Z7719,Z266⟩,⟨Z1148,Z4920,Z1148,Z1148⟩,⟨Z1835,(R Z6012 u68 68),Z1835,Z1835⟩,⟨(R u49 Z2531 49),Z6684,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z485,Z3857,(R Z7836 u64 64),Z485⟩,⟨Z1335,Z5106,Z1335,Z1335⟩,⟨(R u103 Z2015 103),Z6204,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2787,(R Z6846 u68 68),Z2787,Z2787⟩⟩,⟨⟨Z585,Z4156,Z585,Z585⟩,⟨(R u84 Z1456 84),Z5474,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2205,Z6414,Z2205,Z2205⟩,⟨(R u124 Z3033 124),(R Z7258 u108 108),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3460,Z7624,(R u1 Z38 1)⟩,⟨(R u84 Z1026 84),Z4532,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5720,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2409 109),Z6580,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u72 Z289 72),Z3689,Z7743,(R u72 Z289 72)⟩,⟨Z1191,Z4973,Z1191,Z1191⟩,⟨(R Z1894 u39 39),Z6054,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u49 Z2578 49),(R Z6752 u68 68),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z505,Z3885,Z505,Z505⟩,⟨Z1363,Z5133,Z1363,Z1363⟩,⟨(R u56 Z2044 56),Z6246,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u56 Z2841 56),(R (R Z6866 u68 68) u108 108),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z718 u80 80),Z4326,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1491 93),Z5520,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2239 u108 108),(R Z6446 u64 64),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 Z3096 124),(R Z7336 u108 108),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3505,(R Z7653 u108 108),(R u1 Z89 1)⟩,⟨Z1065,Z4595,Z1065,Z1065⟩,⟨Z1762,Z5801,Z1762,Z1762⟩,⟨(R (R Z2486 u80 80) u108 108),Z6612,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨(R u103 Z345 103),Z3739,(R Z7775 u64 64),(R u103 Z345 103)⟩,⟨(R u84 Z1232 84),Z5005,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1943,(R Z6098 u64 64),Z1943,Z1943⟩,⟨(R u113 Z2616 113),(R Z6797 u68 68),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z542,Z4079,Z542,Z542⟩,⟨Z1406,Z5164,Z1406,Z1406⟩,⟨(R u109 Z2116 109),(R Z6290 u64 64),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u49 Z2902 49),(R Z6991 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u16 Z790 16),Z4378,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5553,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R Z2267 u60 60),Z6478,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7363 u108 108),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨Z150,Z3582,Z7682,Z150⟩,⟨Z1118,Z4675,Z1118,Z1118⟩,⟨Z1819,(R Z5980 u68 68),Z1819,Z1819⟩,⟨(R u113 Z2512 113),(R (R Z6650 u64 64) u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3799,Z7808,(R u65 Z446 65)⟩,⟨(R u93 Z1292 93),Z5046,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1967,Z6150,Z1967,Z1967⟩,⟨(R u113 Z2720 113),(R Z6824 u68 68),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z569,Z4132,Z569,Z569⟩,⟨Z1440,Z5434,Z1440,Z1440⟩,⟨Z2161,Z6378,Z2161,Z2161⟩,⟨(R u124 Z2987 124),(R Z7138 u108 108),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z905 u20 20),Z4435,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5608,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u109 Z2321 109),Z6512,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3318,Z7504,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3373,Z7564,(R u65 Z23 65)⟩,⟨(R u84 Z970 84),Z4511,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1654,Z5679,Z1654,Z1654⟩,⟨(R u109 Z2359 109),Z6556,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R Z270 u8 8),Z3642,(R Z7726 u64 64),(R Z270 u8 8)⟩,⟨Z1158,Z4956,Z1158,Z1158⟩,⟨Z1845,(R Z6020 u68 68),Z1845,Z1845⟩,⟨(R u113 Z2551 113),Z6694,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z491,Z3873,(R Z7847 u64 64),Z491⟩,⟨Z1348,Z5114,Z1348,Z1348⟩,⟨(R u103 Z2021 103),Z6212,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u56 Z2794 56),(R Z6850 u68 68),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4167,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1469 29),Z5489,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2211,(R Z6422 u108 108),Z2211,Z2211⟩,⟨Z3043,Z7285,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3470,Z7633,(R u1 Z42 1)⟩,⟨(R u84 (R Z1036 u68 68) 84),Z4536,(R u84 (R Z1036 u68 68) 84),(R u84 (R Z1036 u68 68) 84)⟩,⟨Z1724,Z5737,Z1724,Z1724⟩,⟨(R u109 Z2420 109),Z6588,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z293,Z3710,(R Z7750 u108 108),Z293⟩,⟨Z1197,Z4980,Z1197,Z1197⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6066,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2588 49),(R (R Z6763 u64 64) u68 68),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z509,Z4050,Z509,Z509⟩,⟨Z1370,Z5141,Z1370,Z1370⟩,⟨(R u103 Z2058 103),Z6256,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u56 Z2847 56),(R Z6875 u68 68),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z722,Z4334,Z722,Z722⟩,⟨(R u93 Z1495 93),Z5527,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2244,Z6454,Z2244,Z2244⟩,⟨(R u124 (R Z3102 u108 108) 124),Z7340,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3528,Z7662,(R u1 Z99 1)⟩,⟨(R u93 Z1082 93),Z4602,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1774,Z5838,Z1774,Z1774⟩,⟨(R u49 Z2493 49),Z6620,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u72 Z395 72),Z3759,(R Z7780 u108 108),(R u72 Z395 72)⟩,⟨(R u84 (R u72 Z1239 72) 84),Z5012,(R u84 (R u72 Z1239 72) 84),(R u84 (R u72 Z1239 72) 84)⟩,⟨Z1948,Z6116,Z1948,Z1948⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z6805 u64 64) u68 68),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z554,Z4094,Z554,Z554⟩,⟨Z1410,Z5178,Z1410,Z1410⟩,⟨Z2136,Z6354,Z2136,Z2136⟩,⟨(R u113 Z2933 113),Z7029,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4386,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1527 93),Z5567,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2299 45),Z6486,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3242,(R Z7376 u64 64),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3589,Z7692,(R Z165 u20 20)⟩,⟨Z1128,Z4707,Z1128,Z1128⟩,⟨Z1823,(R Z5988 u68 68),Z1823,Z1823⟩,⟨(R u113 Z2516 113),Z6658,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z465,Z3823,(R Z7814 u64 64),Z465⟩,⟨Z1309,Z5090,Z1309,Z1309⟩,⟨Z1972,(R Z6166 u64 64),Z1972,Z1972⟩,⟨(R u62 (R u56 Z2748 56) 62),(R Z6830 u68 68),(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨Z573,Z4138,Z573,Z573⟩,⟨(R u84 Z1444 84),Z5443,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2179,Z6386,Z2179,Z2179⟩,⟨Z2999,Z7165,Z2999,Z2999⟩⟩,⟨⟨(R u84 Z921 84),Z4450,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5618,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u109 Z2325 109),Z6520,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3323,Z7523,Z3323,Z3323⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3333,(R Z7538 u64 64),(R u1 Z7 1)⟩,⟨Z926,Z4471,Z926,Z926⟩,⟨(R u93 Z1592 93),Z5642,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2331 45),Z6534,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u1 Z201 1),Z3613,Z7706,(R u1 Z201 1)⟩,⟨Z1140,Z4909,Z1140,Z1140⟩,⟨Z1828,(R Z5998 u68 68),Z1828,Z1828⟩,⟨(R u49 Z2523 49),Z6668,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z475,Z3843,(R (R Z7826 u64 64) u108 108),Z475⟩,⟨Z1322,Z5096,Z1322,Z1322⟩,⟨(R u103 Z2006 103),Z6186,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2779,(R (R Z6838 u64 64) u68 68),Z2779,Z2779⟩⟩,⟨⟨(R u16 Z578 16),Z4147,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u124 Z1449 124),Z5458,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R Z2185 u108 108),(R Z6398 u64 64),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3023 u60 60),(R Z7226 u64 64),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3413,Z7592,(R u65 Z29 65)⟩,⟨Z988,Z4517,Z988,Z988⟩,⟨Z1659,Z5708,Z1659,Z1659⟩,⟨Z2382,(R Z6566 u64 64),Z2382,Z2382⟩⟩,⟨⟨Z282,Z3665,Z7735,Z282⟩,⟨Z1166,Z4965,Z1166,Z1166⟩,⟨(R Z1867 u68 68),Z6030,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u113 Z2556 113),(R Z6706 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z498,Z3878,Z498,Z498⟩,⟨Z1355,Z5120,Z1355,Z1355⟩,⟨(R u103 Z2026 103),Z6222,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2828,(R (R Z6856 u68 68) u108 108),Z2828,Z2828⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4186,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1484 93),Z5509,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2232,Z6432,Z2232,Z2232⟩,⟨(R u124 Z3082 124),(R Z7319 u64 64),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3493,Z7641,(R u65 Z67 65)⟩,⟨(R u84 (R Z1041 u68 68) 84),Z4567,(R u84 (R Z1041 u68 68) 84),(R u84 (R Z1041 u68 68) 84)⟩,⟨Z1751,Z5756,Z1751,Z1751⟩,⟨(R Z2456 u64 64),(R Z6598 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3725,Z7760,(R (R Z323 u8 8) u39 39)⟩,⟨Z1203,Z4986,Z1203,Z1203⟩,⟨Z1930,Z6080,Z1930,Z1930⟩,⟨(R u113 Z2603 113),(R Z6770 u68 68),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u15 Z519 15),Z4071,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1383,Z5150,Z1383,Z1383⟩,⟨(R u72 Z2069 72),Z6270,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u56 Z2859 56),(R Z6900 u64 64),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u16 (R u15 Z778 15) 16),Z4350,(R u16 (R u15 Z778 15) 16),(R u16 (R u15 Z778 15) 16)⟩,⟨Z1500,Z5537,Z1500,Z1500⟩,⟨Z2253,Z6464,Z2253,Z2253⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7346 u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3540,Z7673,(R u1 Z104 1)⟩,⟨Z1107,Z4651,Z1107,Z1107⟩,⟨(R Z1791 u39 39),(R Z5960 u68 68),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2505 49),(R Z6632 u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R (R u72 (R Z404 u68 68) 72) u80 80),Z3769,(R Z7793 u64 64),(R (R u72 (R Z404 u68 68) 72) u80 80)⟩,⟨(R u29 Z1260 29),Z5022,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1957,Z6134,Z1957,Z1957⟩,⟨(R u49 Z2682 49),(R (R Z6817 u64 64) u68 68),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z562,Z4101,Z562,Z562⟩,⟨Z1416,Z5421,Z1416,Z1416⟩,⟨Z2151,Z6364,Z2151,Z2151⟩,⟨(R u62 Z2964 62),Z7064,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4404,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1534 93),Z5588,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2314 109),Z6496,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3263,Z7389,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3351,Z7542,(R u1 Z12 1)⟩,⟨Z954,Z4479,Z954,Z954⟩,⟨(R u16 Z1618 16),Z5656,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z6542 u108 108),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨Z244,Z3619,(R Z7713 u108 108),Z244⟩,⟨Z1145,Z4914,Z1145,Z1145⟩,⟨Z1832,(R Z6006 u68 68),Z1832,Z1832⟩,⟨(R u49 Z2528 49),Z6678,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z480,Z3852,Z7833,Z480⟩,⟨Z1330,Z5103,Z1330,Z1330⟩,⟨(R u103 Z2011 103),Z6194,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R (R Z2784 u120 120) u126 126),(R Z6842 u68 68),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R u16 Z582 16),Z4152,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u84 Z1453 84),Z5466,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2197,Z6408,Z2197,Z2197⟩,⟨(R u124 Z3030 124),(R Z7241 u108 108),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨Z35,Z3452,(R Z7611 u64 64),Z35⟩,⟨(R u84 Z1020 84),Z4527,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5716,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2394 45),(R Z6574 u108 108),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u72 Z286 72),Z3674,(R Z7740 u64 64),(R u72 Z286 72)⟩,⟨Z1172,Z4969,Z1172,Z1172⟩,⟨Z1871,Z6046,Z1871,Z1871⟩,⟨Z2575,(R (R Z6730 u64 64) u68 68),Z2575,Z2575⟩⟩,⟨⟨Z502,Z3882,Z502,Z502⟩,⟨Z1359,Z5127,Z1359,Z1359⟩,⟨Z2030,Z6238,Z2030,Z2030⟩,⟨(R u103 Z2832 103),(R (R Z6863 u68 68) u108 108),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z688,Z4318,Z688,Z688⟩,⟨(R u93 Z1488 93),Z5514,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2236 u108 108),Z6440,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 Z3089 124),Z7328,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3500,(R Z7645 u108 108),(R u65 Z71 65)⟩,⟨(R u29 Z1051 29),Z4572,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1759,Z5773,Z1759,Z1759⟩,⟨(R (R Z2483 u80 80) u108 108),Z6606,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z3735,(R Z7767 u64 64),(R u103 (R u72 Z333 72) 103)⟩,⟨(R u84 Z1228 84),Z4997,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1937,Z6088,Z1937,Z1937⟩,⟨(R u113 Z2613 113),(R Z6775 u68 68),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u15 Z531 15),Z4076,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1396,Z5158,Z1396,Z1396⟩,⟨(R u45 Z2084 45),Z6280,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R u56 Z2865 56) u64 64),Z6951,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R u16 (R u15 Z784 15) 16),Z4367,(R u16 (R u15 Z784 15) 16),(R u16 (R u15 Z784 15) 16)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5546,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨Z2264,Z6472,Z2264,Z2264⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R Z7355 u108 108),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3574,Z7679,(R u65 Z128 65)⟩,⟨Z1114,Z4656,Z1114,Z1114⟩,⟨(R u103 Z1809 103),(R Z5974 u68 68),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2509 113),(R Z6640 u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3793,(R (R Z7802 u64 64) u108 108),(R u65 Z434 65)⟩,⟨(R u93 Z1281 93),Z5037,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1964,(R Z6144 u108 108),Z1964,Z1964⟩,⟨(R u113 Z2713 113),(R Z6821 u68 68),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u16 Z566 16),Z4119,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R (R Z1437 u20 20) u60 60),Z5426,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2157,Z6372,Z2157,Z2157⟩,⟨(R u124 Z2976 124),(R Z7106 u64 64),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z900,Z4428,Z900,Z900⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5601,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u109 Z2318 109),(R Z6506 u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3309 124),Z7493,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3357,(R (R Z7551 u64 64) u108 108),(R u65 Z20 65)⟩,⟨(R u84 Z967 84),Z4495,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1645,Z5667,Z1645,Z1645⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6550,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨Z267,Z3635,Z7723,Z267⟩,⟨Z1151,Z4952,Z1151,Z1151⟩,⟨Z1836,(R Z6014 u68 68),Z1836,Z1836⟩,⟨(R u49 Z2532 49),(R Z6688 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z486,Z3861,Z7844,Z486⟩,⟨Z1341,Z5108,Z1341,Z1341⟩,⟨(R u103 Z2016 103),(R Z6206 u108 108),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u56 Z2789 56),(R (R Z6847 u64 64) u68 68),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z594,Z4162,Z594,Z594⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5475,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨Z2206,Z6416,Z2206,Z2206⟩,⟨(R u124 Z3034 124),(R Z7264 u64 64),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3462,Z7625,(R u1 Z39 1)⟩,⟨(R u84 Z1028 84),Z4533,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5724,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6582,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z290,Z3691,(R Z7747 u64 64),Z290⟩,⟨Z1193,Z4974,Z1193,Z1193⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6058,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2579 49),(R Z6753 u68 68),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z506,Z3886,Z506,Z506⟩,⟨Z1364,Z5137,Z1364,Z1364⟩,⟨(R u56 Z2047 56),Z6248,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u56 Z2843 56),(R (R Z6867 u68 68) u108 108),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R Z719 u80 80),Z4327,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1492 93),Z5522,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2240 u108 108),(R Z6448 u64 64),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 (R Z3099 u108 108) 124),Z7337,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3506,(R Z7659 u64 64),(R u1 Z90 1)⟩,⟨(R u93 Z1070 93),Z4596,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1763,Z5802,Z1763,Z1763⟩,⟨(R (R Z2487 u80 80) u108 108),Z6614,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R u72 Z382 72),Z3741,(R Z7776 u108 108),(R u72 Z382 72)⟩,⟨(R u84 (R u72 Z1233 72) 84),Z5006,(R u84 (R u72 Z1233 72) 84),(R u84 (R u72 Z1233 72) 84)⟩,⟨Z1945,(R Z6100 u64 64),Z1945,Z1945⟩,⟨(R u113 Z2617 113),(R Z6798 u68 68),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z546,Z4080,Z546,Z546⟩,⟨Z1407,Z5172,Z1407,Z1407⟩,⟨(R u109 Z2121 109),(R Z6292 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u49 Z2908 49),(R Z6994 u108 108),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u16 Z793 16),Z4379,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u29 Z1508 29),Z5554,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2268 u60 60),Z6480,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7369 u64 64),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3585,(R Z7684 u64 64),(R (R Z162 u8 8) u20 20)⟩,⟨Z1119,Z4676,Z1119,Z1119⟩,⟨Z1820,(R Z5982 u68 68),Z1820,Z1820⟩,⟨(R u113 Z2513 113),(R (R Z6652 u64 64) u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3800,Z7809,(R u65 Z447 65)⟩,⟨(R u93 Z1293 93),Z5050,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1968,Z6154,Z1968,Z1968⟩,⟨Z2731,(R Z6825 u68 68),Z2731,Z2731⟩⟩,⟨⟨(R u16 Z570 16),Z4134,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u84 Z1441 84),Z5436,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2162,Z6380,Z2162,Z2162⟩,⟨(R u124 Z2988 124),(R Z7144 u64 64),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z906 u20 20),Z4436,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1566 29),Z5611,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2322 109),Z6514,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3319,Z7514,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3375,Z7573,(R u65 Z25 65)⟩,⟨(R u84 Z971 84),Z4513,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1655 u80 80),Z5688,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u109 Z2360 109),Z6558,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u72 Z275 72),Z3645,(R Z7729 u64 64),(R u72 Z275 72)⟩,⟨Z1160,Z4957,Z1160,Z1160⟩,⟨Z1847,(R Z6022 u68 68),Z1847,Z1847⟩,⟨(R u113 Z2552 113),Z6696,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z492,Z3874,(R Z7848 u64 64),Z492⟩,⟨Z1349,Z5115,Z1349,Z1349⟩,⟨(R u103 Z2022 103),Z6214,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u56 Z2796 56),(R Z6851 u68 68),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z4169,(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨(R u29 Z1470 29),Z5493,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2212,(R Z6424 u108 108),Z2212,Z2212⟩,⟨Z3044,(R Z7286 u64 64),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3475,Z7634,(R u1 Z43 1)⟩,⟨(R u84 Z1037 84),Z4550,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1734,Z5738,Z1734,Z1734⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6590,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z298,Z3716,(R Z7751 u108 108),Z298⟩,⟨Z1198,Z4981,Z1198,Z1198⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6070,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2589 49),(R Z6766 u68 68),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z510,Z4051,Z510,Z510⟩,⟨Z1375,Z5142,Z1375,Z1375⟩,⟨(R u103 (R u72 Z2060 72) 103),Z6258,(R u103 (R u72 Z2060 72) 103),(R u103 (R u72 Z2060 72) 103)⟩,⟨(R u56 Z2850 56),(R Z6876 u68 68),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u16 (R u15 Z729 15) 16),Z4335,(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,⟨(R u93 Z1496 93),Z5532,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2246,Z6456,Z2246,Z2246⟩,⟨(R u124 (R Z3103 u108 108) 124),Z7341,(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3531,Z7663,(R u1 Z100 1)⟩,⟨(R u93 Z1083 93),Z4603,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1786 u39 39),Z5846,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2494 49),Z6624,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R (R u72 (R Z400 u68 68) 72) u80 80),Z3762,(R (R Z7781 u64 64) u108 108),(R (R u72 (R Z400 u68 68) 72) u80 80)⟩,⟨(R u72 Z1241 72),Z5014,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z1949,Z6118,Z1949,Z1949⟩,⟨(R u124 (R u84 Z2663 84) 124),(R Z6808 u68 68),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z558,Z4095,Z558,Z558⟩,⟨Z1411,Z5182,Z1411,Z1411⟩,⟨Z2138,Z6356,Z2138,Z2138⟩,⟨(R u113 Z2939 113),(R Z7030 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4388,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1528 93),Z5571,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2303 45),Z6488,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3246,(R Z7378 u108 108),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z3591,(R Z7696 u64 64),(R (R Z166 u8 8) u20 20)⟩,⟨Z1133,Z4708,Z1133,Z1133⟩,⟨Z1824,(R Z5990 u68 68),Z1824,Z1824⟩,⟨(R u113 Z2517 113),Z6660,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z466,Z3826,(R Z7816 u64 64),Z466⟩,⟨Z1311,Z5091,Z1311,Z1311⟩,⟨Z1973,(R Z6168 u64 64),Z1973,Z1973⟩,⟨(R u62 (R u56 Z2749 56) 62),(R Z6831 u68 68),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨Z574,Z4139,Z574,Z574⟩,⟨Z1445,Z5449,Z1445,Z1445⟩,⟨Z2180,Z6388,Z2180,Z2180⟩,⟨Z3012,(R Z7166 u64 64),Z3012,Z3012⟩⟩,⟨⟨(R u84 Z922 84),Z4451,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1580 93),Z5620,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2326 109),Z6524,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3324,(R Z7524 u108 108),Z3324,Z3324⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38120 ok38120)
