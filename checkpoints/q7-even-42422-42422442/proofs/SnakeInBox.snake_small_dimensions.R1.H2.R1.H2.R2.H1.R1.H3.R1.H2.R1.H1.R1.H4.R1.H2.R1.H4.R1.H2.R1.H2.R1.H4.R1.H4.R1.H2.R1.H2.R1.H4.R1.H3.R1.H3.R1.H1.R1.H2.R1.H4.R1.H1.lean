import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s39353 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 1071946878650286116) (lf 57349)) (node (lf 319523) (lf 1134999474738790416) (lf 319523) (lf 319523)) (node (lf 97926681115943860034904130) (lf 138550143057966) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 843843) (lf 1130534359494672422) (lf 843843) (lf 843843))) (node (node (lf 110512261111941) (lf 3506487) (lf 110512261111941) (lf 110512261111941)) (node (lf 11745468587) (lf 8855211860285916020764) (lf 11745468587) (lf 11745468587)) (node (lf 59929625468997) (lf 9372026963314640552008) (lf 59929625468997) (lf 59929625468997)) (node (lf 132506789404873) (lf 1130538762238869612) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10671480967) (lf 3309933) (lf 10671480967) (lf 10671480967)) (node (lf 16308953267) (lf 8265105202209998159902) (lf 16308953267) (lf 16308953267)) (node (lf 119311307530389) (lf 1044920334828765192) (lf 119311307530389) (lf 119311307530389)) (node (lf 132507192058031) (lf 639588118269378572) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 118209782210711) (lf 918828892922937388) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416639145) (lf 95669054717996) (lf 12416639145) (lf 12416639145)) (node (lf 1810635) (lf 675621316220600340) (lf 1810635) (lf 1810635)) (node (lf 1135041812513980628) (lf 738671708118220820) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 1335443) (lf 3293455) (lf 8560172056890246201400) (lf 1335443)) (node (lf 125906229469349) (lf 95667175669776) (lf 125906229469349) (lf 125906229469349)) (node (lf 1761481) (lf 116560312827956) (lf 1761481) (lf 1761481)) (node (lf 1876069) (lf 1130534360702631992) (lf 1876069) (lf 1876069))) (node (node (lf 13624500363) (lf 3408201) (lf 13624500363) (lf 13624500363)) (node (lf 95119232770189) (lf 8855337961075482624028) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062962225558880396) (lf 139651667968076) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 15906726059) (lf 639585919246123016) (lf 15906726059) (lf 15906726059))) (node (node (lf 79724190736521) (lf 3449251) (lf 79724190736521) (lf 79724190736521)) (node (lf 99517816152213) (lf 11544100908) (lf 99517816152213) (lf 99517816152213)) (node (lf 9002984002601856041108) (lf 738675560435449868) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7584211053) (lf 9076473701182937939980) (lf 7584211053) (lf 7584211053))) (node (node (lf 5973155849) (lf 12080930868) (lf 5973155849) (lf 5973155849)) (node (lf 1466539) (lf 9298077842039919706156) (lf 1466539) (lf 1466539)) (node (lf 8389402717) (lf 1071941933398343700) (lf 8389402717) (lf 8389402717)) (node (lf 140204310192311) (lf 8560172037099036901396) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 10000375941) (lf 3490077) (lf 9076770969544670511172) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 9298077826646756917264) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874249) (lf 8265042165009354391606) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676933) (lf 1130538759554515012) (lf 15906676933) (lf 15906676933))) (node (node (lf 112711552835723) (lf 3473749) (lf 112711552835723) (lf 112711552835723)) (node (lf 7449468967) (lf 123155772080156) (lf 7449468967) (lf 7449468967)) (node (lf 62127843418129) (lf 131956428636256) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507057873101) (lf 738665111048454152) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1946329107) (lf 774698305241579536) (lf 1946329107) (lf 1946329107)) (node (lf 1499191) (lf 12215189558) (lf 1499191) (lf 1499191)) (node (lf 135804250415255) (lf 1130533258238197772) (lf 135804250415255) (lf 135804250415255)) (node (lf 925777) (lf 1062926485121794060) (lf 925777) (lf 925777))) (node (node (lf 10478020865789331144716) (lf 1144046257687216240) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1548461) (lf 9372080991117006307372) (lf 1548461) (lf 1548461)) (node (lf 14832738461) (lf 1062934734277804054) (lf 14832738461) (lf 14832738461)) (node (lf 2072701) (lf 9076861015148939018260) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11208302727) (lf 3227943) (lf 8707908156658962727000) (lf 11208302727)) (node (lf 101716168335497) (lf 139647641436176) (lf 101716168335497) (lf 101716168335497)) (node (lf 1663051) (lf 9298167919530025418806) (lf 1663051) (lf 1663051)) (node (lf 1908967) (lf 1071975468972752984) (lf 1908967) (lf 1908967))) (node (node (lf 1171471) (lf 3514795) (lf 1171471) (lf 1171471)) (node (lf 1071961176664227982) (lf 94568603549726) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16309182611) (lf 1130481580922486792) (lf 16309182611) (lf 16309182611)) (node (lf 9298240007368016167084) (lf 1062924286098538504) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 954862087519248516) (lf 1134996726765027356) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 135802102669463) (lf 14362673238) (lf 135802102669463) (lf 135802102669463)) (node (lf 123709622493385) (lf 1130511268139532302) (lf 123709622493385) (lf 123709622493385)) (node (lf 9224480056519836713138) (lf 747675608838094862) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10671546511) (lf 6715326490739862650896) (lf 10671546511) (lf 10671546511)) (node (lf 1564855) (lf 9371846805035894243374) (lf 1564855) (lf 1564855)) (node (lf 2089183) (lf 1130533259848810532) (lf 2089183) (lf 2089183)) (node (lf 1148555360443678910) (lf 1098960780235767830) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 548871) (lf 3211529) (lf 8707908128071660404772) (lf 548871)) (node (lf 1368227) (lf 7379472327789397770256) (lf 1368227) (lf 1368227)) (node (lf 97926681115943859833552900) (lf 8264961099116549947444) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 106994141370981130044981282) (lf 1130538757541249062) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7379454313395251101828) (lf 3391803) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 15772016811) (lf 8264925057125391384604) (lf 15772016811) (lf 15772016811)) (node (lf 100344827885064449117683724) (lf 8265096220299510841420) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 128108474212521) (lf 1130538762373087342) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1187857) (lf 3309935) (lf 1187857) (lf 1187857)) (node (lf 31339638579237) (lf 123155906297886) (lf 31339638579237) (lf 31339638579237)) (node (lf 134705007239381) (lf 1071941932593037320) (lf 134705007239381) (lf 134705007239381)) (node (lf 17114718443) (lf 6124985642184786214924) (lf 17114718443) (lf 17114718443))) (node (node (lf 963870385950048390) (lf 1144008874291871788) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1007677) (lf 8855247897879028072492) (lf 1007677) (lf 1007677)) (node (lf 1827019) (lf 1130494775867523092) (lf 1827019) (lf 1827019)) (node (lf 9298262528114529304756) (lf 6789149498030877360148) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 1409359877) (lf 3358995) (lf 1098979471933440056) (lf 1409359877)) (node (lf 125905692565637) (lf 7379517363785671557136) (lf 125905692565637) (lf 125905692565637)) (node (lf 1892567) (lf 8855401024664405458996) (lf 1892567) (lf 1892567)) (node (lf 7047258149) (lf 138001863278660) (lf 7047258149) (lf 7047258149))) (node (node (lf 42333143932939) (lf 3391821) (lf 42333143932939) (lf 42333143932939)) (node (lf 130304812884133) (lf 7896125283639350624284) (lf 130304812884133) (lf 130304812884133)) (node (lf 1958091) (lf 117661971955796) (lf 1958091) (lf 1958091)) (node (lf 1941613) (lf 5534689829625983565832) (lf 1941613) (lf 1941613))) (node (node (lf 79724123619464) (lf 3391869) (lf 79724123619464) (lf 79724123619464)) (node (lf 103916265447573) (lf 963865989043896366) (lf 103916265447573) (lf 103916265447573)) (node (lf 65426915254295) (lf 828747552983023628) (lf 65426915254295) (lf 65426915254295)) (node (lf 7584211025) (lf 9002749775282748817420) (lf 7584211025) (lf 7584211025))) (node (node (lf 1261056277933637640) (lf 1144014371850010678) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 2056363) (lf 8265105209906579554348) (lf 2056363) (lf 2056363)) (node (lf 6241820701) (lf 747682760361295894) (lf 6241820701) (lf 6241820701)) (node (lf 1144050111280234678) (lf 9076680871163843870740) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 13221666949) (lf 3440927) (lf 1044953867785797712) (lf 13221666949)) (node (lf 127005875314855) (lf 9298113855443775946768) (lf 127005875314855) (lf 127005875314855)) (node (lf 99135754527527676485861384) (lf 7896125297933001785398) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15369543845) (lf 138004279394384) (lf 15369543845) (lf 15369543845))) (node (node (lf 112710479126669) (lf 3424599) (lf 112710479126669) (lf 112710479126669)) (node (lf 61026049777679) (lf 9298239962830412316700) (lf 61026049777679) (lf 61026049777679)) (node (lf 62128917192721) (lf 139653010145376) (lf 62128917192721) (lf 62128917192721)) (node (lf 130307900154029) (lf 7231952413996934955016) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 5704687637) (lf 10939924496) (lf 5704687637) (lf 5704687637)) (node (lf 65424767508503) (lf 1080973873006903368) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798002144061571222) (lf 1130537656284774412) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 132507124990184) (lf 8707836057283482812428) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10537312397) (lf 756690508969115664) (lf 10537312397) (lf 10537312397)) (node (lf 12685058205) (lf 7379517380278345973806) (lf 12685058205) (lf 12685058205)) (node (lf 6510338135) (lf 1098963531296833558) (lf 6510338135) (lf 6510338135)) (node (lf 114852565098911132447113276) (lf 9076545764274534137878) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1171591) (lf 3457325) (lf 9003074085033454960744) (lf 1171591)) (node (lf 128105521160357) (lf 86871887822876) (lf 128105521160357) (lf 128105521160357)) (node (lf 15772262603) (lf 139650191573046) (lf 15772262603) (lf 15772262603)) (node (lf 16040911015) (lf 1130533264412213352) (lf 16040911015) (lf 16040911015))) (node (node (lf 9961376916589078724614) (lf 3342691) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 7583670289) (lf 98966650126366) (lf 7583670289) (lf 7583670289)) (node (lf 64327403610181) (lf 1130485978969063432) (lf 64327403610181) (lf 64327403610181)) (node (lf 9298240007367613317292) (lf 8560262102494514708488) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 3691241495) (lf 94569275613228) (lf 3691241495) (lf 3691241495)) (node (lf 135802505322663) (lf 1135030262674980960) (lf 135802505322663) (lf 135802505322663)) (node (lf 123159866671304) (lf 1130522263255973902) (lf 123159866671304) (lf 123159866671304)) (node (lf 64329148440629) (lf 1044913185855504398) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 105014031999119) (lf 9297870661063897497616) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819292335) (lf 8265096203806836424750) (lf 12819292335) (lf 12819292335)) (node (lf 6510321745) (lf 1130504672680280102) (lf 6510321745) (lf 6510321745)) (node (lf 8523849841) (lf 9076770944255903072278) (lf 8523849841) (lf 8523849841))))) (node (node (node (node (lf 1138821) (lf 3358987) (lf 882796791798988838) (lf 1138821)) (node (lf 10773132750418740527108) (lf 94567664025616) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 117111478853765) (lf 109963242962996) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876131) (lf 138001057972280) (lf 1876131) (lf 1876131))) (node (node (lf 1138699) (lf 3277117) (lf 1138699) (lf 1138699)) (node (lf 3020251173) (lf 8264952078723155656732) (lf 3020251173) (lf 3020251173)) (node (lf 130305886871749) (lf 117661435084876) (lf 130305886871749) (lf 130305886871749)) (node (lf 8855486620552901755048) (lf 6789032397843495747592) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1140973577) (lf 3277173) (lf 1140973577) (lf 1140973577)) (node (lf 64325255864341) (lf 138549069316126) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704738771093) (lf 1107970729612066824) (lf 134704738771093) (lf 134704738771093)) (node (lf 140203773452463) (lf 7969660049559096819724) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3825393685) (lf 918829992434565166) (lf 3825393685) (lf 3825393685)) (node (lf 1548467) (lf 8265042159511796252716) (lf 1548467) (lf 1548467)) (node (lf 2056403) (lf 1130511268542185492) (lf 2056403) (lf 2056403)) (node (lf 69826975031351) (lf 9002758786880050085908) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 4630618117) (lf 3408153) (lf 1044942872669454404) (lf 4630618117)) (node (lf 8412526037914533249156) (lf 8265042144118633463824) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 48933703852101) (lf 9298167918430513791028) (lf 48933703852101) (lf 48933703852101)) (node (lf 7852564549) (lf 1130531062973005892) (lf 7852564549) (lf 7852564549))) (node (node (lf 42334217805837) (lf 3539277) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062944631225090188) (lf 8265096193911231774748) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1826959) (lf 139652204838996) (lf 1826959) (lf 1826959)) (node (lf 68727060930605) (lf 8707529810309797806088) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10134659219) (lf 3539325) (lf 10134659219) (lf 10134659219)) (node (lf 103915996881045) (lf 1144009974139043886) (lf 103915996881045) (lf 103915996881045)) (node (lf 12618104422856315822102) (lf 85221547048972) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 62129722695761) (lf 7969822179145682452492) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 253979) (lf 13691543628) (lf 253979) (lf 253979)) (node (lf 4094074925) (lf 123156845821996) (lf 4094074925) (lf 4094074925)) (node (lf 15101305045) (lf 1130511268676403222) (lf 15101305045) (lf 15101305045)) (node (lf 2056315) (lf 1098959680724140052) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1006706695) (lf 3178789) (lf 1108004263508508752) (lf 1006706695)) (node (lf 6715398561535624495238) (lf 9371909838938003128336) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15638143177) (lf 8855392018564662329398) (lf 15638143177) (lf 15638143177)) (node (lf 7986815079) (lf 138004682096720) (lf 7986815079) (lf 7986815079))) (node (node (lf 112711552835717) (lf 3440987) (lf 112711552835717) (lf 112711552835717)) (node (lf 131403384971407) (lf 1008898686111711262) (lf 131403384971407) (lf 131403384971407)) (node (lf 101553901350691461164236816) (lf 9372081028500401651824) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 139104396091597) (lf 882780299124572168) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 99516339626117) (lf 1143993478645571600) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104730989123407855638) (lf 13691584588) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510288983) (lf 698140415144149006) (lf 6510288983) (lf 6510288983)) (node (lf 1990771) (lf 7231790287708884205582) (lf 1990771) (lf 1990771))) (node (node (lf 14832345229) (lf 6715317483540607893520) (lf 14832345229) (lf 14832345229)) (node (lf 16980091037) (lf 8855256906177794457646) (lf 16980091037) (lf 16980091037)) (node (lf 6376054815) (lf 747687708499165220) (lf 6376054815) (lf 6376054815)) (node (lf 1139548160517701820) (lf 882787995705966614) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1122313) (lf 3244337) (lf 1122313) (lf 1122313)) (node (lf 1044936279962468516) (lf 918826693429919772) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1679437) (lf 112163608428616) (lf 1679437) (lf 1679437)) (node (lf 1908841) (lf 1130538761970434152) (lf 1908841) (lf 1908841))) (node (node (lf 87420906365067) (lf 3228009) (lf 87420906365067) (lf 87420906365067)) (node (lf 167133283975184) (lf 100066161770526) (lf 167133283975184) (lf 167133283975184)) (node (lf 64327135043605) (lf 828747552714588168) (lf 64327135043605) (lf 64327135043605)) (node (lf 13503521126143666995246) (lf 8707908112678497615880) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 30238650327059) (lf 1376419) (lf 30238650327059) (lf 30238650327059)) (node (lf 9076653869361651925142) (lf 16912810108) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1007709) (lf 1130533258372415502) (lf 1007709) (lf 1007709)) (node (lf 13724904574675183108148) (lf 8707908115977032499214) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1302673) (lf 810740301567524880) (lf 1302673) (lf 1302673)) (node (lf 17114325167) (lf 8855401021365870575662) (lf 17114325167) (lf 17114325167)) (node (lf 15101305049) (lf 137999850012710) (lf 15101305049) (lf 15101305049)) (node (lf 1729451534465237088) (lf 9076870023447705403414) (lf 1729451534465237088) (lf 1729451534465237088))))) (node (node (node (node (lf 1204359) (lf 3162383) (lf 8707908129171172032550) (lf 1204359)) (node (lf 99517413531813) (lf 7379481334988652527632) (lf 99517413531813) (lf 99517413531813)) (node (lf 954875284611965060) (lf 112162266251316) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1990891) (lf 1130531062167699512) (lf 1990891) (lf 1990891))) (node (node (lf 11476770955) (lf 3195205) (lf 11476770955) (lf 11476770955)) (node (lf 7315234853) (lf 8264961085922410414108) (lf 7315234853) (lf 7315234853)) (node (lf 130305886822541) (lf 9371954907919625748556) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449976939) (lf 9002641686692668473352) (lf 7449976939) (lf 7449976939))) (node (node (lf 44531361882121) (lf 3228023) (lf 44531361882121) (lf 44531361882121)) (node (lf 93091568025198314593337364) (lf 918828893258481708) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704470204565) (lf 698139315498287116) (lf 134704470204565) (lf 134704470204565)) (node (lf 1974385) (lf 9002677717688710758412) (lf 1974385) (lf 1974385))) (node (node (lf 5973155863) (lf 1135002774548742190) (lf 5973155863) (lf 5973155863)) (node (lf 1564851) (lf 7822338316140471222316) (lf 1564851) (lf 1564851)) (node (lf 9224371956932425629850) (lf 1044920335634071572) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 140204310421687) (lf 8707691946493453205524) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 9463472261) (lf 3375389) (lf 1107993268392165444) (lf 9463472261)) (node (lf 10846928735012479320070) (lf 7896125277042280857616) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933166948361) (lf 9372026952319524274228) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443580645) (lf 1130534361507938372) (lf 16443580645) (lf 16443580645))) (node (node (lf 86321394720907) (lf 3342673) (lf 86321394720907) (lf 86321394720907)) (node (lf 1433647) (lf 9371900838335818137628) (lf 1433647) (lf 1433647)) (node (lf 62127843418185) (lf 131955757547606) (lf 62127843418185) (lf 62127843418185)) (node (lf 110016824881924623630630956) (lf 7969669054559328321544) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 14161207443) (lf 3178881) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759956) (lf 1080962877890625588) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14967054551) (lf 1130522263121756172) (lf 14967054551) (lf 14967054551)) (node (lf 7584194641) (lf 8560172032700990390284) (lf 7584194641) (lf 7584194641))) (node (node (lf 1302683) (lf 15033720928) (lf 1302683) (lf 1302683)) (node (lf 8389107757) (lf 9298239971626505338924) (lf 8389107757) (lf 8389107757)) (node (lf 14832804045) (lf 972859991139221526) (lf 14832804045) (lf 14832804045)) (node (lf 2072827) (lf 9002983966861419020308) (lf 2072827) (lf 2072827)))) (node (node (node (lf 2617368583) (lf 3309861) (lf 1108013059601662032) (lf 2617368583)) (node (lf 8486322024707295297670) (lf 131951059927056) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119310502109321) (lf 117659958689846) (lf 119310502109321) (lf 119310502109321)) (node (lf 7986798631) (lf 1044953871208480856) (lf 7986798631) (lf 7986798631))) (node (node (lf 7527046280383705464964) (lf 3375457) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 855780147877691534) (lf 7527046288075924013086) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16309199059) (lf 16844980251) (lf 16309199059) (lf 16309199059)) (node (lf 139104127590573) (lf 9002893888271801679880) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 954848892909928580) (lf 810737553593761820) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015777091751) (lf 1080980470076670036) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510288969) (lf 1130494775464869902) (lf 6510288969) (lf 6510288969)) (node (lf 16443662515) (lf 6789077437138304417806) (lf 16443662515) (lf 16443662515))) (node (node (lf 10551816850382935736334) (lf 8855139796094808195088) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8523341879) (lf 8265042160611307880494) (lf 8523341879) (lf 8523341879)) (node (lf 17114603743) (lf 137999715794980) (lf 17114603743) (lf 17114603743)) (node (lf 69826975227999) (lf 9076680872263355498518) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 9740205138888510980100) (lf 3506485) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1400875) (lf 11275567132) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 9298167929425630068808) (lf 42336231399437) (lf 42336231399437)) (node (lf 13282160193960349040712) (lf 1130537662727225452) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 10671497359) (lf 3506539) (lf 10671497359) (lf 10671497359)) (node (lf 12282405043) (lf 8855355976573503766558) (lf 12282405043) (lf 12282405043)) (node (lf 102762974708232082422267924) (lf 85221278613512) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16175194347) (lf 9003074032256896827400) (lf 16175194347) (lf 16175194347))) (node (node (lf 118208171532435) (lf 810742501865848876) (lf 118208171532435) (lf 118208171532435)) (node (lf 1515577) (lf 6715398563727063498796) (lf 1515577) (lf 1515577)) (node (lf 679963) (lf 1130537656418992142) (lf 679963) (lf 679963)) (node (lf 139104664461525) (lf 675621313334919188) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1843357) (lf 954855489643642896) (lf 1843357) (lf 1843357)) (node (lf 12752224440) (lf 9298167915131978907694) (lf 12752224440) (lf 12752224440)) (node (lf 942181) (lf 1130531060959739942) (lf 942181) (lf 942181)) (node (lf 3219847) (lf 882795692287361060) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 90117) (lf 3449251) (lf 1098968476817162276) (lf 90117)) (node (lf 352291) (lf 6420241635954756255760) (lf 352291) (lf 352291)) (node (lf 97926090784102505085681668) (lf 139649654702126) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 942187) (lf 1098969578946330662) (lf 942187) (lf 942187))) (node (node (lf 110512261177481) (lf 3178809) (lf 110512261177481) (lf 110512261177481)) (node (lf 11611234443) (lf 94568469331996) (lf 11611234443) (lf 11611234443)) (node (lf 59928551661581) (lf 138551887888456) (lf 59928551661581) (lf 59928551661581)) (node (lf 132506789404841) (lf 1099009161364930670) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11745222791) (lf 3162479) (lf 11745222791) (lf 11745222791)) (node (lf 16308920467) (lf 8855401012569777553438) (lf 16308920467) (lf 16308920467)) (node (lf 134704470319301) (lf 1130531058946473992) (lf 134704470319301) (lf 134704470319301)) (node (lf 17114734831) (lf 7969633027961332547596) (lf 17114734831) (lf 17114734831))) (node (node (lf 819742003734659206) (lf 1080958479508570156) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12416622761) (lf 7379508371979579588652) (lf 12416622761) (lf 12416622761)) (node (lf 2056413) (lf 1130485979774369812) (lf 2056413) (lf 2056413)) (node (lf 1135041812513980596) (lf 8560027921910960783380) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 729663413244969092) (lf 3326223) (lf 9076680890955053170744) (lf 729663413244969092)) (node (lf 125905424130181) (lf 7379508356586416799760) (lf 125905424130181) (lf 125905424130181)) (node (lf 1892553) (lf 9298113875234985246772) (lf 1892553) (lf 1892553)) (node (lf 7315726437) (lf 1130537659237564472) (lf 7315726437) (lf 7315726437))) (node (node (lf 7453250302387237781643) (lf 3424585) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130303739125925) (lf 109961632350236) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062970472097464460) (lf 9372081008709192351820) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040943819) (lf 7969633025762309292040) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731956877) (lf 3187075) (lf 9731956877) (lf 9731956877)) (node (lf 134702322573477) (lf 819750800967778350) (lf 134702322573477) (lf 134702322573477)) (node (lf 9003002017000365523092) (lf 1130493675819008012) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7584211049) (lf 738667310071709708) (lf 7584211049) (lf 7584211049))) (node (node (lf 1261038683465875464) (lf 1135006073083625524) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 1466523) (lf 9371864818334892130348) (lf 1466523) (lf 1466523)) (node (lf 6510321693) (lf 1130534358286712852) (lf 6510321693) (lf 6510321693)) (node (lf 135805189939383) (lf 8707745989688981749780) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 11074117765) (lf 3522845) (lf 8707908145663846449220) (lf 11074117765)) (node (lf 100617059377319) (lf 9371864802941729341456) (lf 100617059377319) (lf 100617059377319)) (node (lf 57730333745161) (lf 8855337975369133785142) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906676901) (lf 118757658394704) (lf 15906676901) (lf 15906676901))) (node (node (lf 86321394720901) (lf 3490133) (lf 86321394720901) (lf 86321394720901)) (node (lf 4228243471) (lf 9298167905236374257692) (lf 4228243471) (lf 4228243471)) (node (lf 62128917192777) (lf 9298240000213807661152) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057873069) (lf 8707601867903835865096) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 29139004465171) (lf 783715955024183312) (lf 29139004465171) (lf 29139004465171)) (node (lf 65424767508531) (lf 1135007172930797622) (lf 65424767508531) (lf 65424767508531)) (node (lf 14430134423) (lf 1071941932861472780) (lf 14430134423) (lf 14430134423)) (node (lf 132507192107241) (lf 1071933684510752780) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10478164980977407000588) (lf 16912769148) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1548445) (lf 8855247898978539700270) (lf 1548445) (lf 1548445)) (node (lf 16980353181) (lf 1130533258909286422) (lf 16980353181) (lf 16980353181)) (node (lf 8389566573) (lf 738672807629848598) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 1122439) (lf 3260711) (lf 9003056061838852423768) (lf 1122439)) (node (lf 128105521160359) (lf 9372080975723843518480) (lf 128105521160359) (lf 128105521160359)) (node (lf 7181279307) (lf 9371954895824997842998) (lf 7181279307) (lf 7181279307)) (node (lf 15638257831) (lf 1130534362850115672) (lf 15638257831) (lf 15638257831))) (node (node (lf 25840603766799) (lf 3162467) (lf 25840603766799) (lf 25840603766799)) (node (lf 3154485265) (lf 7895990176750040891422) (lf 3154485265) (lf 3154485265)) (node (lf 1089988771796639890) (lf 698139315229851656) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 8855504637150434525356) (lf 1071931485487497224) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1237015) (lf 1144003926019784732) (lf 1237015) (lf 1237015)) (node (lf 100617327796375) (lf 1144031964371599446) (lf 100617327796375) (lf 100617327796375)) (node (lf 123159866687700) (lf 85221681266702) (lf 123159866687700) (lf 123159866687700)) (node (lf 2007157) (lf 828740402130911246) (lf 2007157) (lf 2007157))) (node (node (lf 12819095703) (lf 7379409277394614468624) (lf 12819095703) (lf 12819095703)) (node (lf 1564847) (lf 8265060175009817395246) (lf 1564847) (lf 1564847)) (node (lf 1826975) (lf 1071946881670430756) (lf 1826975) (lf 1826975)) (node (lf 1148555360443547838) (lf 1107967979624726550) (lf 1148555360443547838) (lf 1148555360443547838))))) (node (node (node (node (lf 548875) (lf 3227913) (lf 8781695104366632828964) (lf 548875)) (node (lf 1400995) (lf 7527046280379342618640) (lf 1400995) (lf 1400995)) (node (lf 117111747322053) (lf 100067638165556) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892581) (lf 882806692436803640) (lf 1892581) (lf 1892581))) (node (node (lf 900812293645844612) (lf 3440955) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 15771984011) (lf 95667980976156) (lf 15771984011) (lf 15771984011)) (node (lf 100344827939109294114947084) (lf 8855392030659290234956) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132506789159081) (lf 5239505895649074839560) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 9346855575561) (lf 3342703) (lf 9346855575561) (lf 9346855575561)) (node (lf 64324987412517) (lf 9298167906335885885470) (lf 64324987412517) (lf 64324987412517)) (node (lf 121510599237781) (lf 1130534357481406472) (lf 121510599237781) (lf 121510599237781)) (node (lf 140203773485231) (lf 6789068428839538032652) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 963870386419851398) (lf 810743601377476654) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 417835) (lf 98967589650476) (lf 417835) (lf 417835)) (node (lf 2056415) (lf 828747553519894548) (lf 2056415) (lf 2056415)) (node (lf 1135041811574325428) (lf 7231871355800711905300) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 2483101701) (lf 3391763) (lf 1107986671322398776) (lf 2483101701)) (node (lf 6641602578041397330052) (lf 7527091316375616405520) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1761415) (lf 117659824472116) (lf 1761415) (lf 1761415)) (node (lf 7852630117) (lf 972885282054144068) (lf 7852630117) (lf 7852630117))) (node (node (lf 24740957921293) (lf 3440973) (lf 24740957921293) (lf 24740957921293)) (node (lf 130303739076749) (lf 8265060165114212745244) (lf 130303739076749) (lf 130303739076749)) (node (lf 1663119) (lf 123159530176596) (lf 1663119) (lf 1663119)) (node (lf 68726792478797) (lf 6789068426640514777096) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1204243) (lf 3416479) (lf 1204243) (lf 1204243)) (node (lf 101716973625493) (lf 1008901985317683246) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104422856315822162) (lf 1130504670935449612) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 925807) (lf 6789149493632830849036) (lf 925807) (lf 925807))) (node (node (lf 1261056277933621256) (lf 1080973872671359048) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 2056347) (lf 117659287601196) (lf 2056347) (lf 2056347)) (node (lf 8389369933) (lf 1130494776001740822) (lf 8389369933) (lf 8389369933)) (node (lf 1112522164304265398) (lf 972858889278717972) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 13221798021) (lf 3473695) (lf 1062968266563715152) (lf 13221798021)) (node (lf 100617059360903) (lf 9371900831738748370960) (lf 100617059360903) (lf 100617059360903)) (node (lf 14564270277) (lf 8265060179407863906358) (lf 14564270277) (lf 14564270277)) (node (lf 9003074085041038983332) (lf 129752774836304) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 112711552868493) (lf 3490135) (lf 112711552868493) (lf 112711552868493)) (node (lf 91277957943849737030778894) (lf 9372026939125384740892) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12396716473473078755400) (lf 9372081019704308629600) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 139104396091621) (lf 828737103596027912) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 46732801187861) (lf 1134996725959720976) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424633159703) (lf 13423149128) (lf 65424633159703) (lf 65424633159703)) (node (lf 1777753) (lf 1107970729880502284) (lf 1777753) (lf 1777753)) (node (lf 16175186156) (lf 8781623033578455236620) (lf 16175186156) (lf 16175186156))) (node (node (lf 12684861589) (lf 6346382602065745772560) (lf 12684861589) (lf 12684861589)) (node (lf 16980091061) (lf 7527091332868290822190) (lf 16980091061) (lf 16980091061)) (node (lf 8523620447) (lf 1130537656955863062) (lf 8523620447) (lf 8523620447)) (node (lf 1139548161054703836) (lf 7231952421693516349462) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 11208417415) (lf 3457327) (lf 9076861061328427384936) (lf 11208417415)) (node (lf 128104447385737) (lf 774711505353801756) (lf 128104447385737) (lf 128104447385737)) (node (lf 13758980235) (lf 9372080996614564446262) (lf 13758980235) (lf 13758980235)) (node (lf 2023655) (lf 1071984265065775208) (lf 2023655) (lf 2023655))) (node (node (lf 9961448974183116652550) (lf 3539303) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 167133283991596) (lf 7527091324072197799966) (lf 167133283991596) (lf 167133283991596)) (node (lf 48933972254741) (lf 738675560167014408) (lf 48933972254741) (lf 48933972254741)) (node (lf 1957999) (lf 8707836055084459556872) (lf 1957999) (lf 1957999))) (node (node (lf 5838725143) (lf 95668787241006) (lf 5838725143) (lf 5838725143)) (node (lf 135801968320663) (lf 16107503728) (lf 135801968320663) (lf 135801968320663)) (node (lf 778333) (lf 1044920335231418382) (lf 778333) (lf 778333)) (node (lf 68727329300533) (lf 1062927584633421838) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 8191210140077751713934) (lf 9371657637358869921808) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819292319) (lf 8855392014166615818286) (lf 12819292319) (lf 12819292319)) (node (lf 6510288977) (lf 882796796832153638) (lf 6510288977) (lf 6510288977)) (node (lf 8523849825) (lf 8707908120375079010326) (lf 8523849825) (lf 8523849825))))) (node (node (node (node (lf 1204357) (lf 3490059) (lf 972868784883367974) (lf 1204357)) (node (lf 10773348923200854310916) (lf 9297933711458680799248) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125908377247941) (lf 7822338320538517733428) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925351) (lf 972878684984377400) (lf 1925351) (lf 1925351))) (node (node (lf 1006739467) (lf 3350935) (lf 1006739467) (lf 1006739467)) (node (lf 3020251149) (lf 98966515908636) (lf 3020251149) (lf 3020251149)) (node (lf 112713566560397) (lf 8855446073854818779212) (lf 112713566560397) (lf 112713566560397)) (node (lf 1049465172316979368) (lf 630578719991365640) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 44531361898505) (lf 3309941) (lf 44531361898505) (lf 44531361898505)) (node (lf 64324987297813) (lf 139648580960286) (lf 64324987297813) (lf 64324987297813)) (node (lf 134705007206597) (lf 1130538755527983112) (lf 134705007206597) (lf 134705007206597)) (node (lf 16040911023) (lf 8559955859918876213260) (lf 16040911023) (lf 16040911023))) (node (node (lf 5972877333) (lf 954858789453594670) (lf 5972877333) (lf 5972877333)) (node (lf 1548459) (lf 8855337969871575646252) (lf 1548459) (lf 1548459)) (node (lf 1728667) (lf 85222083919892) (lf 1728667) (lf 1728667)) (node (lf 13798732086116386390070) (lf 7231952420594004721684) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 2483200005) (lf 3424537) (lf 1062957271447371844) (lf 2483200005)) (node (lf 8412526040113556504708) (lf 8855337954478412857360) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874309) (lf 9371954894725486215220) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852564517) (lf 1062957274601717828) (lf 7852564517) (lf 7852564517))) (node (node (lf 80999653353768227677749252) (lf 3178833) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1062952877763674252) (lf 8855392004271011168284) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1958031) (lf 123159664394326) (lf 1958031) (lf 1958031)) (node (lf 62129722466349) (lf 6789077433839769534472) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 12013707411) (lf 3359103) (lf 12013707411) (lf 12013707411)) (node (lf 134702322458773) (lf 900818892795478068) (lf 134702322458773) (lf 134702322458773)) (node (lf 14564384979) (lf 137998105182220) (lf 14564384979) (lf 14564384979)) (node (lf 7584194665) (lf 8707691942095406694412) (lf 7584194665) (lf 7584194665))) (node (node (lf 221203) (lf 14228414548) (lf 221203) (lf 221203)) (node (lf 4094074909) (lf 9298167914032467279916) (lf 4094074909) (lf 4094074909)) (node (lf 15101305037) (lf 85222218137622) (lf 15101305037) (lf 15101305037)) (node (lf 1024123) (lf 1107966880113098772) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1543577607) (lf 3195173) (lf 1062977062656868432) (lf 1543577607)) (node (lf 8486322024707362447522) (lf 8855446040869469945872) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14564270217) (lf 116560447045686) (lf 14564270217) (lf 14564270217)) (node (lf 7047274535) (lf 138005084799056) (lf 7047274535) (lf 7047274535))) (node (node (lf 112711552966797) (lf 3490139) (lf 112711552966797) (lf 112711552966797)) (node (lf 105015105872015) (lf 1080956280149770270) (lf 105015105872015) (lf 105015105872015)) (node (lf 1728595) (lf 139654889193596) (lf 1728595) (lf 1728595)) (node (lf 139104396091565) (lf 7969876220142187741192) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 117108525670533) (lf 92369916755996) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107957927) (lf 1135019267558703180) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973401673) (lf 1130485979371716622) (lf 5973401673) (lf 5973401673)) (node (lf 7986913395) (lf 666610815545278478) (lf 7986913395) (lf 7986913395))) (node (node (lf 121506572181645) (lf 7379400270195359711248) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564735) (lf 100067235512366) (lf 1564735) (lf 1564735)) (node (lf 8523603999) (lf 828752501791981604) (lf 8523603999) (lf 8523603999)) (node (lf 9335178535360133824700) (lf 7969876227838769135638) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1140924423) (lf 3375413) (lf 1140924423) (lf 1140924423)) (node (lf 1044928033423917192) (lf 954855490448949276) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 44535388921925) (lf 8855392028460266979400) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129454227529) (lf 1071986464089030764) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 96216999387275) (lf 3260777) (lf 96216999387275) (lf 96216999387275)) (node (lf 1466419) (lf 109961766567966) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632900) (lf 1130504670667014152) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13503584177088541573166) (lf 9003056017858387312648) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 47832447049751) (lf 138549740724348) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076626847213796245654) (lf 17047027838) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778323) (lf 1071941932995690510) (lf 778323) (lf 778323)) (node (lf 139104664576213) (lf 9076861011850404134926) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 15100797073) (lf 819747500822282256) (lf 15100797073) (lf 15100797073)) (node (lf 17114325151) (lf 117659421818926) (lf 17114325151) (lf 17114325151)) (node (lf 123709958095064) (lf 972868789379727398) (lf 123709958095064) (lf 123709958095064)) (node (lf 3162371) (lf 6789149506826970382372) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1335431) (lf 3211535) (lf 9076861025044543668262) (lf 1335431)) (node (lf 95119098552453) (lf 7527055287578597376016) (lf 95119098552453) (lf 95119098552453)) (node (lf 1026932878649892996) (lf 9298077846437966217268) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1925283) (lf 1062950677531951160) (lf 1925283) (lf 1925283))) (node (node (lf 13624254603) (lf 3227973) (lf 13624254603) (lf 13624254603)) (node (lf 7315234829) (lf 100066027552796) (lf 7315234829) (lf 7315234829)) (node (lf 130306960629901) (lf 131955086458956) (lf 130306960629901) (lf 130306960629901)) (node (lf 109412288176133265261412394) (lf 5460875831733246869512) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 5435957261) (lf 3252619) (lf 5435957261) (lf 5435957261)) (node (lf 101716973740197) (lf 954857690277511212) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002018649834406084) (lf 666609718919331852) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129856946281) (lf 9076464693983683182604) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3825377289) (lf 1144009973803499566) (lf 3825377289) (lf 3825377289)) (node (lf 1564843) (lf 8265060173910305767468) (lf 1564843) (lf 1564843)) (node (lf 1810525) (lf 1130531059751780372) (lf 1810525) (lf 1810525)) (node (lf 135805995245751) (lf 9002839851673342902292) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 10000343173) (lf 3391773) (lf 8560262135479863541828) (lf 10000343173)) (node (lf 10847144912193109418018) (lf 8265060158517142978576) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 57729259970569) (lf 138550545711156) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241477) (lf 1098986071620747332) (lf 15638241477) (lf 15638241477))) (node (node (lf 95117487743115) (lf 3375445) (lf 95117487743115) (lf 95117487743115)) (node (lf 3154468903) (lf 8855401011470265925660) (lf 3154468903) (lf 3154468903)) (node (lf 44535388905489) (lf 138552827412566) (lf 44535388905489) (lf 44535388905489)) (node (lf 110016382146554406048989228) (lf 8559964864919107715080) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 14161436819) (lf 3244417) (lf 14161436819) (lf 14161436819)) (node (lf 9002839869819446395028) (lf 12080971828) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610110881943) (lf 1044920335097200652) (lf 122610110881943) (lf 122610110881943)) (node (lf 7584161873) (lf 8707745985290935238668) (lf 7584161873) (lf 7584161873))) (node (node (lf 1269907) (lf 15033172035) (lf 1269907) (lf 1269907)) (node (lf 8389107741) (lf 9372026947921477763116) (lf 8389107741) (lf 8389107741)) (node (lf 16980353237) (lf 1130522263792844822) (lf 16980353237) (lf 16980353237)) (node (lf 2089211) (lf 9076770943156391444500) (lf 2089211) (lf 2089211)))) (node (node (node (lf 2617434119) (lf 3326245) (lf 1071986461069115472) (lf 2617434119)) (node (lf 101716168335525) (lf 9298239956233342550032) (lf 101716168335525) (lf 101716168335525)) (node (lf 128106595131529) (lf 9371909859828724056118) (lf 128106595131529) (lf 128106595131529)) (node (lf 13208400242012188368934) (lf 1130531064315183192) (lf 13208400242012188368934) (lf 13208400242012188368934))) (node (node (lf 7527046286980976582794) (lf 3408225) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1071961176664260774) (lf 7822194193255813709854) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14295916691) (lf 698134917183275016) (lf 14295916691) (lf 14295916691)) (node (lf 130307497500845) (lf 9076680864566774104072) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 954862087519248530) (lf 954852741669879836) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 135802505339063) (lf 14228455508) (lf 135802505339063) (lf 135802505339063)) (node (lf 123709622509781) (lf 828747553117241358) (lf 123709622509781) (lf 123709622509781)) (node (lf 16577880275) (lf 675618014800035854) (lf 16577880275) (lf 16577880275))) (node (node (lf 10551960965571011592206) (lf 85771570872336) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4228243487) (lf 8855337970971087274030) (lf 4228243487) (lf 4228243487)) (node (lf 1827031) (lf 972867689868099620) (lf 1827031) (lf 1827031)) (node (lf 69826975227967) (lf 972859988790345750) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 110512261111943) (lf 3359031) (lf 110512261111943) (lf 110512261111943)) (node (lf 3154485291) (lf 6420241642551826022428) (lf 3154485291) (lf 3154485291)) (node (lf 59928820162629) (lf 9371954905720602493000) (lf 59928820162629) (lf 59928820162629)) (node (lf 1621353597059760200) (lf 1108015258624950299) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 11745239183) (lf 3539307) (lf 11745239183) (lf 11745239183)) (node (lf 12148170899) (lf 112160789856286) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726248130400518164) (lf 137997836746760) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 132507192090799) (lf 9076861008551869251592) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 118209782145171) (lf 810742495423397932) (lf 118209782145171) (lf 118209782145171)) (node (lf 3825655861) (lf 7379481350381815316524) (lf 3825655861) (lf 3825655861)) (node (lf 104576584825608356753915930) (lf 1107970730014720014) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139104664461493) (lf 7969669061156398088212) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1843345) (lf 1008898685172187152) (lf 1843345) (lf 1843345)) (node (lf 565315) (lf 9371954891426951331886) (lf 565315) (lf 565315)) (node (lf 827427) (lf 1062940781927301158) (lf 827427) (lf 827427)) (node (lf 3293443) (lf 972867685371740196) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 286725) (lf 3514795) (lf 1107975676206120996) (lf 286725)) (node (lf 417827) (lf 6641602564839673528336) (lf 417827) (lf 417827)) (node (lf 97926681079912863791333380) (lf 9372080992216517935150) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876579) (lf 1130537658029604902) (lf 876579) (lf 876579))) (node (node (lf 756683911430455428) (lf 3277113) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 15772000427) (lf 9371720694350722990108) (lf 15772000427) (lf 15772000427)) (node (lf 100344827939109294114947140) (lf 139651399532616) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132506789388489) (lf 1130537662861443182) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11745353871) (lf 3244399) (lf 11745353871) (lf 11745353871)) (node (lf 8929043885775664726162) (lf 117658348077086) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 117112149942421) (lf 1062934733338279944) (lf 117112149942421) (lf 117112149942421)) (node (lf 140203907735727) (lf 5534689831825006821388) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 963857191810515078) (lf 1080958476085649452) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 101717040857256) (lf 7527082324569524437036) (lf 101717040857256) (lf 101717040857256)) (node (lf 1810587) (lf 738675560972320788) (lf 1810587) (lf 1810587)) (node (lf 1135041812513849524) (lf 8707601874500905631764) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 1089541) (lf 3408145) (lf 972878680488017976) (lf 1089541)) (node (lf 99517413499013) (lf 7822230214356251344912) (lf 99517413499013) (lf 99517413499013)) (node (lf 1646727) (lf 9371900851529957670964) (lf 1646727) (lf 1646727)) (node (lf 7852597349) (lf 1130538758749208632) (lf 7852597349) (lf 7852597349))) (node (node (lf 1155085) (lf 3457353) (lf 1155085) (lf 1155085)) (node (lf 130303739125901) (lf 9371846795140289593372) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854107422429315212) (lf 8265105231896812109908) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943787) (lf 8707502788712033533960) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731956873) (lf 3219847) (lf 9731956873) (lf 9731956873)) (node (lf 134702322573461) (lf 900815594260594734) (lf 134702322573461) (lf 134702322573461)) (node (lf 9003002018649834291348) (lf 747682759690207244) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 62129856913489) (lf 7969732107153134878732) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1261056275651919880) (lf 1144013272338382900) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 2056371) (lf 8855392013067104190508) (lf 2056371) (lf 2056371)) (node (lf 6241820749) (lf 1098963531162615828) (lf 6241820749) (lf 6241820749)) (node (lf 1144050111280365782) (lf 8781532965983954173972) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 13221601413) (lf 3359007) (lf 9003056050843736145988) (lf 13221601413)) (node (lf 96218610196615) (lf 8855391997673941401616) (lf 96218610196615) (lf 96218610196615)) (node (lf 12101532535098123517960) (lf 109963377180726) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16443547845) (lf 138003205521488) (lf 16443547845) (lf 16443547845))) (node (node (lf 95117487743109) (lf 3539285) (lf 95117487743109) (lf 95117487743109)) (node (lf 7449468943) (lf 9371954881531346681884) (lf 7449468943) (lf 7449468943)) (node (lf 53331750363153) (lf 9372026976508780085344) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104127639757) (lf 747672310303211528) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 3557007381) (lf 918813493921341456) (lf 3557007381) (lf 3557007381)) (node (lf 31339772698647) (lf 1144014372185554998) (lf 31339772698647) (lf 31339772698647)) (node (lf 14967038103) (lf 1130534357749841932) (lf 14967038103) (lf 14967038103)) (node (lf 132507124990184) (lf 1098955282677628940) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10478164998020038606868) (lf 17046986878) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 2072765) (lf 98967723868206) (lf 2072765) (lf 2072765)) (node (lf 9298167940976408625308) (lf 1071941933532561430) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 8389566525) (lf 7969732112650693017622) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 10134610055) (lf 3309863) (lf 9076861052532334362712) (lf 10134610055)) (node (lf 128104447402121) (lf 8264852999531353325596) (lf 128104447402121) (lf 128104447402121)) (node (lf 5167996939) (lf 131953610063926) (lf 5167996939) (lf 5167996939)) (node (lf 16577847527) (lf 1130538760896692312) (lf 16577847527) (lf 16577847527))) (node (node (lf 25840603750411) (lf 3195235) (lf 25840603750411) (lf 25840603750411)) (node (lf 7583686701) (lf 95668115193886) (lf 7583686701) (lf 7583686701)) (node (lf 1744981) (lf 1130484879457419272) (lf 1744981) (lf 1744981)) (node (lf 9298240007368015970476) (lf 1098953083654373384) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 2080563219) (lf 1080953531370700830) (lf 2080563219) (lf 2080563219)) (node (lf 135801968418983) (lf 1080987067146436704) (lf 135801968418983) (lf 135801968418983)) (node (lf 119311374647496) (lf 137998239399950) (lf 119311374647496) (lf 119311374647496)) (node (lf 68727329415253) (lf 882783597659455502) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 14966579351) (lf 7526983229984559317008) (lf 14966579351) (lf 14966579351)) (node (lf 1564831) (lf 8855355985369596788782) (lf 1564831) (lf 1564831)) (node (lf 17114587295) (lf 1098968479434702884) (lf 17114587295) (lf 17114587295)) (node (lf 1148555359906676926) (lf 8560262110191096102934) (lf 1148555359906676926) (lf 1148555359906676926))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293449) (lf 9076861023945032040484) (lf 77978150488493595035746308)) (node (lf 1466531) (lf 8264916043329066860560) (lf 1466531) (lf 1466531)) (node (lf 125907840344261) (lf 9371765743541136310324) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925349) (lf 1130511270958104632) (lf 1925349) (lf 1925349))) (node (node (lf 900812294115631238) (lf 3506491) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 8633859947400709554314) (lf 9371729701549977747484) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100344827939107644646129676) (lf 116561923440716) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1080992019110461640) (lf 5460866824533992112136) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1140973581) (lf 3482023) (lf 1140973581) (lf 1140973581)) (node (lf 31339638464533) (lf 9371954882630858309662) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704738771141) (lf 1098963530357309448) (lf 134704738771141) (lf 134704738771141)) (node (lf 16040943791) (lf 7231790286609372577804) (lf 16040943791) (lf 16040943791))) (node (node (lf 7896026205551422750854) (lf 819750800632234030) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 94905178124558540946620442) (lf 9371756731943835041836) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1826971) (lf 1130504671472320532) (lf 1826971) (lf 1826971)) (node (lf 2023543) (lf 747678907372978196) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4630585349) (lf 3227927) (lf 9076861034940148318264) (lf 4630585349)) (node (lf 8412526040113757855906) (lf 100065222246416) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 126458200129670) (lf 8855446060660679245876) (lf 126458200129670) (lf 126458200129670)) (node (lf 7315693637) (lf 1130522266879852612) (lf 7315693637) (lf 7315693637))) (node (node (lf 42333143965709) (lf 3457357) (lf 42333143965709) (lf 42333143965709)) (node (lf 846771849111306380) (lf 112160655638556) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16040681615) (lf 131955623329876) (lf 16040681615) (lf 16040681615)) (node (lf 68726792478765) (lf 666607517010395144) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1543675923) (lf 3441021) (lf 1543675923) (lf 1543675923)) (node (lf 134702591025317) (lf 1080959579355742254) (lf 134702591025317) (lf 134702591025317)) (node (lf 12617996333166656897046) (lf 882790748511567884) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 7584211025) (lf 7969741114352389636108) (lf 7584211025) (lf 7584211025))) (node (node (lf 1269787) (lf 13423108168) (lf 1269787) (lf 1269787)) (node (lf 9224227824150015983770) (lf 9371909854331165917228) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6241755165) (lf 1130504671606538262) (lf 6241755165) (lf 6241755165)) (node (lf 1144050110474928310) (lf 1044916484390387732) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 7231862348606289805445) (lf 3490079) (lf 1071975465952673872) (lf 7231862348606289805445)) (node (lf 127005875364007) (lf 8855401004873196158992) (lf 127005875364007) (lf 127005875364007)) (node (lf 15638012101) (lf 112162400469046) (lf 15638012101) (lf 15638012101)) (node (lf 1892455) (lf 138004547862608) (lf 1892455) (lf 1892455))) (node (node (lf 95118293049477) (lf 3359067) (lf 95118293049477) (lf 95118293049477)) (node (lf 96218744414351) (lf 138548935098396) (lf 96218744414351) (lf 96218744414351)) (node (lf 12396716465226405969936) (lf 138554572243056) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 132507057823949) (lf 7969822176946659196936) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 117108525670547) (lf 1143993478645309456) (lf 117108525670547) (lf 117108525670547)) (node (lf 93694038668630720082395158) (lf 954875282463555660) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332287348821) (lf 1130538755796418572) (lf 53332287348821) (lf 53332287348821)) (node (lf 16175186152) (lf 9076770938758344933388) (lf 16175186152) (lf 16175186152))) (node (node (lf 14832345237) (lf 6420169578360718196752) (lf 14832345237) (lf 14832345237)) (node (lf 12684992669) (lf 7896026214343152943150) (lf 12684992669) (lf 12684992669)) (node (lf 6510338079) (lf 1107970730551590934) (lf 6510338079) (lf 6510338079)) (node (lf 1139548161054703804) (lf 828744800177422358) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1237127) (lf 3178801) (lf 9076870070726705397868) (lf 1237127)) (node (lf 128105521160329) (lf 810740302372831260) (lf 128105521160329) (lf 128105521160329)) (node (lf 1925323) (lf 7822338331533634011208) (lf 1925323) (lf 1925323)) (node (lf 16577781927) (lf 1130534363923857512) (lf 16577781927) (lf 16577781927))) (node (node (lf 9961448981879765196810) (lf 3178857) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 1369155862459154448) (lf 8264961087021922041886) (lf 1369155862459154448) (lf 1369155862459154448)) (node (lf 64327403610133) (lf 747682759421771784) (lf 64327403610133) (lf 64327403610133)) (node (lf 69826438291503) (lf 9002983960264349253640) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 3691175943) (lf 98967322124340) (lf 3691175943) (lf 3691175943)) (node (lf 7010591510958326464662) (lf 1135039058768003184) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761939) (lf 1130531059349127182) (lf 761939) (lf 761939)) (node (lf 68727329169461) (lf 1071934784022380558) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1302685) (lf 774711504548495376) (lf 1302685) (lf 1302685)) (node (lf 17114325175) (lf 116559910174766) (lf 17114325175) (lf 17114325175)) (node (lf 12986944728738600517712) (lf 1130511269750145062) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 8523751521) (lf 9076843001849941131286) (lf 8523751521) (lf 8523751521))))) (node (node (node (node (lf 1335429) (lf 3195149) (lf 1062940778772955174) (lf 1335429)) (node (lf 10773348927598900822020) (lf 9371720687753653223440) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 117111747289221) (lf 8265060178308352278580) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990887) (lf 1130522266074546232) (lf 1990887) (lf 1990887))) (node (node (lf 80396297311661228071944203) (lf 3547567) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 4094009381) (lf 9297969746852769595420) (lf 4094009381) (lf 4094009381)) (node (lf 130306960629957) (lf 123158993305676) (lf 130306960629957) (lf 130306960629957)) (node (lf 1080992019110232232) (lf 7969624018563054534664) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 5435957263) (lf 3162487) (lf 5435957263) (lf 5435957263)) (node (lf 93089501971846011145191444) (lf 783720904437121068) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 121510330671253) (lf 698136016963354636) (lf 121510330671253) (lf 121510330671253)) (node (lf 17114718383) (lf 8707529812508821061644) (lf 17114718383) (lf 17114718383))) (node (node (lf 3825393673) (lf 1080959579020197934) (lf 3825393673) (lf 3825393673)) (node (lf 1548443) (lf 109962706092076) (lf 1548443) (lf 1548443)) (node (lf 2056395) (lf 137998642053140) (lf 2056395) (lf 2056395)) (node (lf 13798700558169410289718) (lf 828743700665794580) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 4630683653) (lf 3490073) (lf 1071964470836330564) (lf 4630683653)) (node (lf 1368103) (lf 109960827043856) (lf 1368103) (lf 1368103)) (node (lf 44535120437257) (lf 131953475846196) (lf 44535120437257) (lf 44535120437257)) (node (lf 6778560549) (lf 1130533261996294212) (lf 6778560549) (lf 6778560549))) (node (node (lf 81000833945388945089052676) (lf 3244369) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8707709974640019669132) (lf 116558702215196) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130856783528078) (lf 9298167937122211463254) (lf 130856783528078) (lf 130856783528078)) (node (lf 68726792233005) (lf 7231799291609604079624) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14161191059) (lf 3383707) (lf 14161191059) (lf 14161191059)) (node (lf 6936804533563976614036) (lf 954862088324022324) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804250415315) (lf 972862741059141644) (lf 135804250415315) (lf 135804250415315)) (node (lf 7584194641) (lf 882782498147827724) (lf 7584194641) (lf 7584194641))) (node (node (lf 221195) (lf 14362632278) (lf 221195) (lf 221195)) (node (lf 8389107765) (lf 9371954890327439704108) (lf 8389107765) (lf 8389107765)) (node (lf 16980386013) (lf 137998776270870) (lf 16980386013) (lf 16980386013)) (node (lf 1040507) (lf 8560262109091584475156) (lf 1040507) (lf 1040507)))) (node (node (node (lf 2617319431) (lf 3227941) (lf 1071984262045827152) (lf 2617319431)) (node (lf 8486285992611741450374) (lf 123154966773776) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638012041) (lf 8265105215404137693238) (lf 15638012041) (lf 15638012041)) (node (lf 7986864231) (lf 135250333057104) (lf 7986864231) (lf 7986864231))) (node (node (lf 6346382602072256233604) (lf 3539291) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 131404458746023) (lf 11275583518) (lf 131404458746023) (lf 131404458746023)) (node (lf 5839167571) (lf 85221547401228) (lf 5839167571) (lf 5839167571)) (node (lf 132507057627309) (lf 8560172030501967134728) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 117110136348821) (lf 774708756574732316) (lf 117110136348821) (lf 117110136348821)) (node (lf 101717107957911) (lf 1144026466813460556) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510288981) (lf 738675560569667598) (lf 6510288981) (lf 6510288981)) (node (lf 16577896691) (lf 7969660050658608447502) (lf 16577896691) (lf 16577896691))) (node (node (lf 8117414155484147122316) (lf 7822122127965194256400) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4228309039) (lf 9371765740242601426990) (lf 4228309039) (lf 4228309039)) (node (lf 15101321431) (lf 882795697320525860) (lf 15101321431) (lf 15101321431)) (node (lf 2089087) (lf 8560172038198548529174) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4899020807) (lf 3391797) (lf 4899020807) (lf 4899020807)) (node (lf 1044936279962468488) (lf 1008898685977493532) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 44535388921869) (lf 116561655005256) (lf 44535388921869) (lf 44535388921869)) (node (lf 13282160193960349040712) (lf 1130534364192292972) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 9731956875) (lf 3309929) (lf 9731956875) (lf 9731956875)) (node (lf 3691421747) (lf 7896125284738862252062) (lf 3691421747) (lf 3691421747)) (node (lf 102762089264516544363790356) (lf 882790748243132424) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13503584177088541540398) (lf 9076842994153359736840) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 84023517546408279781031942) (lf 139649252352126) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653869361651826838) (lf 1144052855092527228) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778315) (lf 1130534357884059662) (lf 778315) (lf 778315)) (node (lf 139104664576181) (lf 6789077440436839301140) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1843359) (lf 900812294115098640) (lf 1843359) (lf 1843359)) (node (lf 1564857) (lf 9371909855430677545006) (lf 1564857) (lf 1564857)) (node (lf 843877) (lf 1130522264866586662) (lf 843877) (lf 843877)) (node (lf 3187075) (lf 747687703466000420) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204363) (lf 3244303) (lf 882806687403638840) (lf 1204363)) (node (lf 125905692598437) (lf 7822203192758487072784) (lf 125905692598437) (lf 125905692598437)) (node (lf 1026937276696404100) (lf 8265096207105371308084) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1990819) (lf 1130533261190987832) (lf 1990819) (lf 1990819))) (node (node (lf 11476787339) (lf 3293509) (lf 11476787339) (lf 11476787339)) (node (lf 59926403915789) (lf 9371765730346996776988) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062970472097464516) (lf 9372026965513663807564) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040960235) (lf 5534662808028219293704) (lf 16040960235) (lf 16040960235))) (node (node (lf 5435957257) (lf 3277175) (lf 5435957257) (lf 5435957257)) (node (lf 101716973740181) (lf 1008900885806055468) (lf 101716973740181) (lf 101716973740181)) (node (lf 8117540287063797563540) (lf 1130484879725854732) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7584211053) (lf 675616915288408076) (lf 7584211053) (lf 7584211053))) (node (node (lf 5972860937) (lf 954862087988478004) (lf 5972860937) (lf 5972860937)) (node (lf 1564827) (lf 8855355984270085161004) (lf 1564827) (lf 1564827)) (node (lf 6510321749) (lf 1062934734143586324) (lf 6510321749) (lf 6510321749)) (node (lf 140204310323415) (lf 882786896194338836) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 11074084997) (lf 3440925) (lf 8707836088069808390212) (lf 11074084997)) (node (lf 10847144907794593103878) (lf 8855355968876922372112) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57730333810761) (lf 139650057355316) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638241445) (lf 1130537660042870852) (lf 15638241445) (lf 15638241445))) (node (node (lf 112709673787531) (lf 3391829) (lf 112709673787531) (lf 112709673787531)) (node (lf 7449468971) (lf 117658213859356) (lf 7449468971) (lf 7449468971)) (node (lf 62128917192781) (lf 139652339056726) (lf 62128917192781) (lf 62128917192781)) (node (lf 110016824881924623227781164) (lf 8707538817509052563464) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 7748434236364146507923) (lf 92369916657680) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857884217955877012) (lf 900819992307105846) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16577667287) (lf 1130531059214909452) (lf 16577667287) (lf 16577667287)) (node (lf 925801) (lf 972854491232206860) (lf 925801) (lf 925801))) (node (node (lf 1269899) (lf 16107462768) (lf 1269899) (lf 1269899)) (node (lf 11658900734476825231388) (lf 138550008840236) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 14832803997) (lf 1044920335768289302) (lf 14832803997) (lf 14832803997)) (node (lf 2056435) (lf 8707908119275567382548) (lf 2056435) (lf 2056435)))) (node (node (node (lf 9597689991) (lf 3162407) (lf 1099008059235991632) (lf 9597689991)) (node (lf 92919941079177) (lf 9372026932528314974224) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107668906121) (lf 8855446061760190873654) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040927463) (lf 1062968269717995608) (lf 16040927463) (lf 16040927463))) (node (node (lf 7527046286980775231620) (lf 3440993) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1071952929991475342) (lf 7895981169550786134046) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16309215443) (lf 1130480481410842632) (lf 16309215443) (lf 16309215443)) (node (lf 139104127393965) (lf 972852292208951304) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 954862087049461892) (lf 1080953531236483100) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101717107859607) (lf 1135023665605214292) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441764553) (lf 1130504671069667342) (lf 119311441764553) (lf 119311441764553)) (node (lf 16577880243) (lf 9076473702282449567758) (lf 16577880243) (lf 16577880243))) (node (node (lf 10551960982613777399830) (lf 9371648630159615164432) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8523341871) (lf 109962840309806) (lf 8523341871) (lf 8523341871)) (node (lf 17114587351) (lf 1044925283906158628) (lf 17114587351) (lf 17114587351)) (node (lf 115457101795695841518534718) (lf 1044917583902015510) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 92918464454789) (lf 3408183) (lf 92918464454789) (lf 92918464454789)) (node (lf 3154468875) (lf 7379472334386467536924) (lf 3154468875) (lf 3154468875)) (node (lf 44535388872717) (lf 131954818023496) (lf 44535388872717) (lf 44535388872717)) (node (lf 1621357445551800392) (lf 1108015261108060268) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 10671480971) (lf 3195245) (lf 10671480971) (lf 10671480971)) (node (lf 16308936883) (lf 8855392005370522796062) (lf 16308936883) (lf 16308936883)) (node (lf 119311307530437) (lf 972862740790706184) (lf 119311307530437) (lf 119311307530437)) (node (lf 140203907735783) (lf 5460875833932270125068) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 100615985488007) (lf 900814494413422636) (lf 100615985488007) (lf 100615985488007)) (node (lf 171527639580724) (lf 7527055302971760164908) (lf 171527639580724) (lf 171527639580724)) (node (lf 1827037) (lf 1130538755930636302) (lf 1827037) (lf 1827037)) (node (lf 139104664330421) (lf 9002686729286012026900) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 123155906789520) (lf 1080956279210246160) (lf 123155906789520) (lf 123155906789520)) (node (lf 1613893) (lf 131953073193006) (lf 1613893) (lf 1613893)) (node (lf 876647) (lf 1130533259983028262) (lf 876647) (lf 876647)) (node (lf 3318163) (lf 1044925280483409956) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 90119) (lf 3178761) (lf 8707836070477622345764) (lf 90119)) (node (lf 1351843) (lf 6715389541134645952528) (lf 1351843) (lf 1351843)) (node (lf 97926681115941660810297348) (lf 7379517383576880857140) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942115) (lf 1107976778201088038) (lf 942115) (lf 942115))) (node (node (lf 900799099506311300) (lf 3359035) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11745452171) (lf 6715398554930970476572) (lf 11745452171) (lf 11745452171)) (node (lf 100344237589254090412032012) (lf 9372081006510169096264) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132506789388457) (lf 1108016360619688046) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 6420178585566483398790) (lf 3285391) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1482805) (lf 9371909846634584522782) (lf 1482805) (lf 1482805)) (node (lf 134704470319253) (lf 1130533257969762312) (lf 134704470319253) (lf 134704470319253)) (node (lf 16175194287) (lf 6051198665889813790732) (lf 16175194287) (lf 16175194287))) (node (node (lf 963870386419851410) (lf 11544059948) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 516157) (lf 8264952087519248678956) (lf 516157) (lf 516157)) (node (lf 1827027) (lf 747682760227078164) (lf 1827027) (lf 1827027)) (node (lf 1103514964915290292) (lf 9002749779680795328532) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 872488965) (lf 3457297) (lf 1044936275599687736) (lf 872488965)) (node (lf 125906229502117) (lf 98965710602256) (lf 125906229502117) (lf 125906229502117)) (node (lf 15503909065) (lf 8265105214304626065460) (lf 15503909065) (lf 15503909065)) (node (lf 7047258181) (lf 107762542051396) (lf 7047258181) (lf 7047258181))) (node (node (lf 24740957888523) (lf 3539273) (lf 24740957888523) (lf 24740957888523)) (node (lf 103915460010125) (lf 7822338307344378200092) (lf 103915460010125) (lf 103915460010125)) (node (lf 1062970472097415308) (lf 8855401042256591503444) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 9224444023324234301610) (lf 9076437670186895654920) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9731940489) (lf 3375485) (lf 9731940489) (lf 9731940489)) (node (lf 103916265447589) (lf 918829992770109486) (lf 103916265447589) (lf 103916265447589)) (node (lf 1761367) (lf 1130494775330652172) (lf 1761367) (lf 1761367)) (node (lf 7584211049) (lf 8707601870102859120652) (lf 7584211049) (lf 7584211049))) (node (node (lf 1261056277933637652) (lf 12215148598) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 1400987) (lf 116559775957036) (lf 1400987) (lf 1400987)) (node (lf 8389369941) (lf 738675561106538518) (lf 8389369941) (lf 8389369941)) (node (lf 1144050111280365750) (lf 9002893894868871446548) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 11074183301) (lf 3408159) (lf 9076861041537218084932) (lf 11074183301)) (node (lf 127005338443943) (lf 116557896908816) (lf 127005338443943) (lf 127005338443943)) (node (lf 12101532535098593320968) (lf 7822338321638029361206) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 16443547813) (lf 127553751547984) (lf 16443547813) (lf 16443547813))) (node (node (lf 112709673787525) (lf 3359063) (lf 112709673787525) (lf 112709673787525)) (node (lf 25841409253391) (lf 131951865233436) (lf 25841409253391) (lf 25841409253391)) (node (lf 62127843385361) (lf 138553498501216) (lf 62127843385361) (lf 62127843385361)) (node (lf 139104127639725) (lf 8707610875103090622472) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5704491029) (lf 1080953530431176720) (lf 5704491029) (lf 5704491029)) (node (lf 65424767508519) (lf 918844286421270600) (lf 65424767508519) (lf 65424767508519)) (node (lf 16577650839) (lf 1098963530625744908) (lf 16577650839) (lf 16577650839)) (node (lf 132507124990184) (lf 8560262104693537964044) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10478164998020038606860) (lf 5829873768000938803216) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12685058221) (lf 9371756733043346669614) (lf 12685058221) (lf 12685058221)) (node (lf 1826911) (lf 1130534358420930582) (lf 1826911) (lf 1826911)) (node (lf 68727329366077) (lf 9076536757075279380502) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 11208351879) (lf 3326247) (lf 8781713156148537688168) (lf 11208351879)) (node (lf 101716168319113) (lf 8855148809891132719132) (lf 101716168319113) (lf 101716168319113)) (node (lf 1679563) (lf 138550679928886) (lf 1679563) (lf 1679563)) (node (lf 1958119) (lf 1062977065811017832) (lf 1958119) (lf 1958119))) (node (node (lf 81604190059559036492267526) (lf 3309923) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 7583686673) (lf 8264952079822667284510) (lf 7583686673) (lf 7583686673)) (node (lf 64327135158341) (lf 698140414741495816) (lf 64327135158341) (lf 64327135158341)) (node (lf 9298226494919463764140) (lf 1107960283043332104) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 3691175955) (lf 10940039198) (lf 3691175955) (lf 3691175955)) (node (lf 105015642742935) (lf 15033761888) (lf 105015642742935) (lf 105015642742935)) (node (lf 123159866687688) (lf 972862741193359374) (lf 123159866687688) (lf 123159866687688)) (node (lf 68727329415221) (lf 972855590743834638) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 12819095695) (lf 86871082516496) (lf 12819095695) (lf 12819095695)) (node (lf 2089151) (lf 112161863598126) (lf 2089151) (lf 2089151)) (node (lf 1843297) (lf 1107975678689460260) (lf 1843297) (lf 1843297)) (node (lf 9408965512754617893054) (lf 8707836062781040951318) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1106053) (lf 3326217) (lf 9002839861568947552294) (lf 1106053)) (node (lf 1351717) (lf 8855211853688846254096) (lf 1351717) (lf 1351717)) (node (lf 125908377215173) (lf 8265042163909842763828) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990885) (lf 101165472284728) (lf 1990885) (lf 1990885))) (node (node (lf 900812294115631236) (lf 3522875) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 1417261) (lf 7527082315773431414812) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114897932) (lf 9298113888429124780108) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1080992019110461608) (lf 5534653800828964536328) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 44531361898509) (lf 3195253) (lf 44531361898509) (lf 44531361898509)) (node (lf 64325255864357) (lf 131951999451166) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311307415701) (lf 1130537656016338952) (lf 119311307415701) (lf 119311307415701)) (node (lf 17114718439) (lf 666609716033650700) (lf 17114718439) (lf 17114718439))) (node (node (lf 1543675913) (lf 900815593925050414) (lf 1543675913) (lf 1543675913)) (node (lf 1564861) (lf 100067101294636) (lf 1564861) (lf 1564861)) (node (lf 1728715) (lf 882790749048438804) (lf 1728715) (lf 1728715)) (node (lf 69826975162423) (lf 7969741118750436147220) (lf 69826975162423) (lf 69826975162423)))) (node (node (node (lf 2483134469) (lf 3375385) (lf 972885277557784644) (lf 2483134469)) (node (lf 8412490009117514285188) (lf 7527172381168909221904) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1646665) (lf 123157382692916) (lf 1646665) (lf 1646665)) (node (lf 7315693605) (lf 1044942876092203076) (lf 7315693605) (lf 7315693605))) (node (node (lf 42334217707533) (lf 3490125) (lf 42334217707533) (lf 42334217707533)) (node (lf 1062952877763674276) (lf 9298077833243826683932) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1958111) (lf 138552693194836) (lf 1958111) (lf 1958111)) (node (lf 68727060930637) (lf 7969660047360073564168) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 82814444134824463330082835) (lf 3506557) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 134702591025301) (lf 11678318638) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038939215151126) (lf 1130511268005314572) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7584194665) (lf 828739302619283468) (lf 7584194665) (lf 7584194665))) (node (node (lf 237595) (lf 13422362691) (lf 237595) (lf 237595)) (node (lf 1548349) (lf 8855446056262632734764) (lf 1548349) (lf 1548349)) (node (lf 8389369885) (lf 882790749182656534) (lf 8389369885) (lf 8389369885)) (node (lf 9372058511608756486326) (lf 1062930883168305172) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 1105927) (lf 3522847) (lf 1098997064119550032) (lf 1105927)) (node (lf 127005338427527) (lf 117657408552976) (lf 127005338427527) (lf 127005338427527)) (node (lf 13490495625) (lf 8265096208204882935862) (lf 13490495625) (lf 13490495625)) (node (lf 7449944167) (lf 130852286480464) (lf 7449944167) (lf 7449944167))) (node (node (lf 112710479093893) (lf 3391835) (lf 112710479093893) (lf 112710479093893)) (node (lf 131403384971431) (lf 139648446742556) (lf 131403384971431) (lf 131403384971431)) (node (lf 12396716473473078722576) (lf 139654083887216) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 132507057823917) (lf 8560117987306438590472) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 117110136283283) (lf 1144003925214478352) (lf 117110136283283) (lf 117110136283283)) (node (lf 93696104730989123407855654) (lf 1080976072030158924) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5973401685) (lf 698139315632504846) (lf 5973401685) (lf 5973401685)) (node (lf 16175169768) (lf 9076861010750892507148) (lf 16175169768) (lf 16175169768))) (node (node (lf 12684861581) (lf 6641530507245635469328) (lf 12684861581) (lf 12684861581)) (node (lf 16980091053) (lf 8264961095818015064110) (lf 16980091053) (lf 16980091053)) (node (lf 8523604055) (lf 1130538756467507222) (lf 8523604055) (lf 8523604055)) (node (lf 1139548161054572732) (lf 7969822184643240591382) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1368199) (lf 3211569) (lf 9076897092324469669996) (lf 1368199)) (node (lf 828755251310133384) (lf 900812294920405020) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1663115) (lf 8855355999663247949896) (lf 1663115) (lf 1663115)) (node (lf 1892519) (lf 1130537662458789992) (lf 1892519) (lf 1892519))) (node (node (lf 9961448981879765196806) (lf 3211625) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 167133283991568) (lf 8855256897381701435422) (lf 167133283991568) (lf 167133283991568)) (node (lf 64327672045637) (lf 1130494775062216712) (lf 64327672045637) (lf 64327672045637)) (node (lf 13503584177088541573222) (lf 9076770936559321677832) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 5838921751) (lf 131952670539811) (lf 5838921751) (lf 5838921751)) (node (lf 9076653869361651925158) (lf 1144046258022760560) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761931) (lf 1062934733740933134) (lf 761931) (lf 761931)) (node (lf 13724936101522781798452) (lf 1098956382189256718) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 15100797085) (lf 783718703803252752) (lf 15100797085) (lf 15100797085)) (node (lf 12819226783) (lf 9371900848231422787630) (lf 12819226783) (lf 12819226783)) (node (lf 15101321433) (lf 91269867634726) (lf 15101321433) (lf 15101321433)) (node (lf 8389533793) (lf 9076861016248450646038) (lf 8389533793) (lf 8389533793))))) (node (node (node (node (lf 1138823) (lf 3244301) (lf 1071947978161913894) (lf 1138823)) (node (lf 88255274414894044026257412) (lf 6715398548333900709904) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1026937276964864197) (lf 8855355988668131672116) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1892515) (lf 1044936279022436408) (lf 1892515) (lf 1892515))) (node (node (lf 9597722763) (lf 3178821) (lf 9597722763) (lf 9597722763)) (node (lf 3020201997) (lf 9371756723147742019612) (lf 3020201997) (lf 3020201997)) (node (lf 121509793800333) (lf 9298167931624653324364) (lf 121509793800333) (lf 121509793800333)) (node (lf 1080992018976014504) (lf 8559919828922833928200) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1140957193) (lf 3211639) (lf 1140957193) (lf 1140957193)) (node (lf 93091568025198314593337380) (lf 900814494748966956) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134705007206549) (lf 639588121155059724) (lf 134705007206549) (lf 134705007206549)) (node (lf 9372026984762366017710) (lf 8781316788803793485836) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 5972877321) (lf 11678277678) (lf 5972877321) (lf 5972877321)) (node (lf 2056381) (lf 9371846803936382615596) (lf 2056381) (lf 2056381)) (node (lf 1663131) (lf 972862741596012564) (lf 1663131) (lf 1663131)) (node (lf 140204310421719) (lf 7969822183543728963604) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 4630814725) (lf 3522841) (lf 1098986069003206724) (lf 4630814725)) (node (lf 30239724199943) (lf 9371846788543219826704) (lf 30239724199943) (lf 30239724199943)) (node (lf 57730333745221) (lf 9298239976024551850036) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906709733) (lf 1071964473856475204) (lf 15906709733) (lf 15906709733))) (node (node (lf 81000834017446539126980612) (lf 3293521) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1062952877763625100) (lf 9298113862040845713436) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 53331750395977) (lf 9371954913417183887446) (lf 53331750395977) (lf 53331750395977)) (node (lf 110016824881924623630630988) (lf 675614716265152520) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 12013723795) (lf 3506559) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759972) (lf 1008905283852566580) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441748119) (lf 972854493581082636) (lf 119311441748119) (lf 119311441748119)) (node (lf 925805) (lf 7969876222341210996748) (lf 925805) (lf 925805))) (node (node (lf 1286299) (lf 15033172003) (lf 1286299) (lf 1286299)) (node (lf 4094009373) (lf 131952938975276) (lf 4094009373) (lf 4094009373)) (node (lf 15101304989) (lf 972862741730230294) (lf 15101304989) (lf 15101304989)) (node (lf 1007723) (lf 8707836061681529323540) (lf 1007723) (lf 1007723)))) (node (node (node (lf 1543626759) (lf 3260709) (lf 1099005860212703312) (lf 1543626759)) (node (lf 8486322021408760414342) (lf 9298167898639304491024) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128107668906181) (lf 8855401025763917086774) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449927719) (lf 138005219033168) (lf 7449927719) (lf 7449927719))) (node (node (lf 7526974222789667537028) (lf 3318163) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 131403384938639) (lf 6641602572536254922782) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430150867) (lf 137999849668635) (lf 14430150867) (lf 14430150867)) (node (lf 139104127590605) (lf 8707745983091911983112) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 810733704834072708) (lf 783715955829489692) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 135802102669491) (lf 1008922876038611028) (lf 135802102669491) (lf 135802102669491)) (node (lf 5973385289) (lf 747682759824424974) (lf 5973385289) (lf 5973385289)) (node (lf 16443662547) (lf 8559955861018387841038) (lf 16443662547) (lf 16443662547))) (node (node (lf 1302559) (lf 8264843985735028801552) (lf 1302559) (lf 1302559)) (node (lf 4228309023) (lf 7527172397661583638574) (lf 4228309023) (lf 4228309023)) (node (lf 1843423) (lf 90170356006948) (lf 1843423) (lf 1843423)) (node (lf 8523800687) (lf 8707745990788493377558) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 4899086345) (lf 3424565) (lf 4899086345) (lf 4899086345)) (node (lf 1044936279962452104) (lf 1080956280015552540) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 59928551710789) (lf 123158724870216) (lf 59928551710789) (lf 59928551710789)) (node (lf 1621357445551800420) (lf 1099008061853302892) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 96216999387271) (lf 3342697) (lf 96216999387271) (lf 96216999387271)) (node (lf 7717969971) (lf 8265060166213724373022) (lf 7717969971) (lf 7717969971)) (node (lf 102762974726248130400632852) (lf 1130511267736879112) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140203907735787) (lf 8781713103371979554824) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 100615985488019) (lf 783720904101576748) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653868811560468630) (lf 6641611587432091074604) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 680011) (lf 1098963530759962638) (lf 680011) (lf 680011)) (node (lf 134706483601589) (lf 7231799298206673846292) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1286289) (lf 918826692624613392) (lf 1286289) (lf 1286289)) (node (lf 1548473) (lf 123156980039726) (lf 1548473) (lf 1548473)) (node (lf 876645) (lf 1044926383417786406) (lf 876645) (lf 876645)) (node (lf 3195139) (lf 828752496758816804) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1335435) (lf 3260687) (lf 7969876246530466807864) (lf 1335435)) (node (lf 99517145063557) (lf 8855220860888101011472) (lf 99517145063557) (lf 99517145063557)) (node (lf 1026937276964839556) (lf 8855392017465150701620) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1089999768121016482) (lf 1071957876786708536) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 13624270987) (lf 3342661) (lf 13624270987) (lf 13624270987)) (node (lf 90673421238057828838834188) (lf 7527172387765978988572) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 990904631520952460) (lf 138552156323916) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 15906726091) (lf 6789041405042750504968) (lf 15906726091) (lf 15906726091))) (node (node (lf 10035389073414974177288) (lf 3342711) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 134702591025331) (lf 1080958479844114476) (lf 134702591025331) (lf 134702591025331)) (node (lf 9003002018649834406036) (lf 698140415009931276) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129856946257) (lf 7969669056758351577100) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5973155861) (lf 1080962877555081268) (lf 5973155861) (lf 5973155861)) (node (lf 2056383) (lf 112161729380396) (lf 2056383) (lf 2056383)) (node (lf 6510321741) (lf 1130533258775068692) (lf 6510321741) (lf 6510321741)) (node (lf 140204310323383) (lf 7969876226739257507860) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 13221568645) (lf 3473693) (lf 9002983993249698086980) (lf 13221568645)) (node (lf 10847144912192639614982) (lf 112159850332176) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 48933703852041) (lf 9372080995515052818484) (lf 48933703852041) (lf 48933703852041)) (node (lf 16443613413) (lf 1107993270875504708) (lf 16443613413) (lf 16443613413))) (node (node (lf 95118293049483) (lf 3424597) (lf 95118293049483) (lf 95118293049483)) (node (lf 3154436111) (lf 8855446047466539712540) (lf 3154436111) (lf 3154436111)) (node (lf 53331750395921) (lf 9372081014206750490710) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104396091627) (lf 9076473698983914684424) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1220629) (lf 774708755769425936) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424645268) (lf 1008906383364194358) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14564384919) (lf 1062934733606715404) (lf 14564384919) (lf 14564384919)) (node (lf 7584161873) (lf 1044912086343876620) (lf 7584161873) (lf 7584161873))) (node (node (lf 1286173) (lf 1135039058432458864) (lf 1286173) (lf 1286173)) (node (lf 1548469) (lf 139649520484396) (lf 1548469) (lf 1548469)) (node (lf 16980353229) (lf 1130531059885998102) (lf 16980353229) (lf 16980353229)) (node (lf 2056427) (lf 9003074038853966594068) (lf 2056427) (lf 2056427)))) (node (node (node (lf 10134560903) (lf 3211559) (lf 1108015258624950352) (lf 10134560903)) (node (lf 128104447402149) (lf 138548129792016) (lf 128104447402149) (lf 128104447402149)) (node (lf 1044953874296242312) (lf 123157516910646) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16577798375) (lf 1130533263338471512) (lf 16577798375) (lf 16577798375))) (node (node (lf 7527046286980976582788) (lf 3473761) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1071961176664260750) (lf 8855211861385427648542) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14430134419) (lf 698136016694919176) (lf 14430134419) (lf 14430134419)) (node (lf 9298240007368016167116) (lf 1044909887320621064) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 7822230220957683957892) (lf 10940022812) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135802102669479) (lf 1144030864859971668) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709622509769) (lf 882790748645785614) (lf 123709622509769) (lf 123709622509769)) (node (lf 16309182643) (lf 738668409583337486) (lf 16309182643) (lf 16309182643))) (node (node (lf 10551960982613777399822) (lf 6346391609265000529936) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8523341855) (lf 9298059828740921819182) (lf 8523341855) (lf 8523341855)) (node (lf 14967038111) (lf 1062939682415673380) (lf 14967038111) (lf 14967038111)) (node (lf 1148555360443678942) (lf 1062931982679932950) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 110510650499205) (lf 3424567) (lf 110510650499205) (lf 110510650499205)) (node (lf 7181033515) (lf 7527046286976412385308) (lf 7181033515) (lf 7181033515)) (node (lf 59928820162573) (lf 9298239987019668127816) (lf 59928820162573) (lf 59928820162573)) (node (lf 1621357445551784008) (lf 1108015258960576620) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 11745222795) (lf 3244397) (lf 11745222795) (lf 11745222795)) (node (lf 12282388627) (lf 116558836432926) (lf 12282388627) (lf 12282388627)) (node (lf 134704738771155) (lf 1130522262853320712) (lf 134704738771155) (lf 134704738771155)) (node (lf 16175194343) (lf 6789041407241773760524) (lf 16175194343) (lf 16175194343))) (node (node (lf 118208171532423) (lf 900814488306475052) (lf 118208171532423) (lf 118208171532423)) (node (lf 12416639157) (lf 7895990184446622285868) (lf 12416639157) (lf 12416639157)) (node (lf 1810643) (lf 698140415546802196) (lf 1810643) (lf 1810643)) (node (lf 134705544077493) (lf 7231862348601457147924) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 303139) (lf 11275468816) (lf 303139) (lf 303139)) (node (lf 46734412161093) (lf 9372026949020989390894) (lf 46734412161093) (lf 46734412161093)) (node (lf 942183) (lf 1071947981182058534) (lf 942183) (lf 942183)) (node (lf 3326211) (lf 1062939679261327396) (lf 3326211) (lf 3326211)))))))
set_option maxRecDepth 524288 in
private def p39353 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f928f8d1cd047947be3a98794a39b473443351ed8392003c00c850f02b147ae00780190a2247a6197815ca3cf1ea43d58665091d14ee30c87168a6f14ec29b85988c0b18142fe91e5858208f28f1c6190f0147861fd863109d2101a8aac44f22a9477e2599000a3bb13ac20351db8ad210842b151d9825604b47c081cd02b1475e322850d22ad475632887530c4a1e5429385291ff601bc337842d085e112c8e584531ff223bc47a8ec107f6249446b8053005a22644068405080e01e423884f10212044408b8f811ebe3c8c8e9c04123a307248c051cf86960cfa8e6c89311ee19da8e5c42f089619ec3138ff8a39300ac0138f22863b010400e8099063a0eb28e3c1e52335471646b880ca387017c04551c18cd60dd6031842c86e70dcc1cc8374a31f00e4090918ea37f18e434951bd80ae024c006513f83fe44fa8ddc0630cce14e4216433f84020cfa8dcc03d00c6022a07cc189030e004c07c8086a36f08041a3823f22be19f28dac201057e08f407391b390c246c648d881ca35f14fc21651ad8026003c0c151ab801e061219fc65300b608fa19dc33f07220cea856c06f215946a62f087030fbd1c561f88714831700e4042801701b1061e0c58019030d1e4e32886250ea619d44768923122a1e4a3c5c13102ad1e163b68ab48dd31e2c30787848dcb1ba430686e490d3243443451a78c9208ca8d2c5050b31468e04b80d4a3431d543c1435b86b60d5c1d6519f87d20db28cec61d0045466e0988184a333182c3068716a133224c47b429d8c824262109c1ff005e0a741095197826205728cac74f23271a743735191812e041a8c7c09701b14636098809700451eb63aa87868f531ea430a87aca317082412cc66d04b146261f190c6a30f16c42d9841e911f0e3444a888e90ff248443f5185855e0adc14180d6a3070f8c38b5181812e035a8bfc1bd036e035a8bec4d90ec1243e492890e863b0c740ab517b84160a0c0115179868e08fa8bbc8571223241c488517585f20eb28b9c395074e0ab28b8c04902b145be10486690c3d45b64718806a2d713f48ab485380f2214c8b4c9251011459e4789165923621c28b1c67922c308f48afc8e311d922de46b88b6a2bb248c436515b9246201a8acc28105b124b649688bf924222fa8abc45922ab00fc20e51538c3e1ef43ad8598a2a31974347421783fe429c10b514f87f610128a6c5850b2e127a8a5c1ff0425452602f8086a2831ef48a05147863e0eb28a2c3fb0c4e10cc2025143a17621528a0c7570b3144fe18686290066085289ec627086e19ea89dc281013a041a89cc77d0f9d1f96098815881bf17941f987e481b7036c00880dea26f16e4205849ea26b1eec2ee87a10fc544ce0d883d702d20772898c7790ee6187a3e8c7bb07ce17643f18665078a16d43e8912f8d3a056a247c5d922591226244856f091d44b63dd83e70fc914be2978803109144ae66091298fd23322893c5bf0fa1056e3dc87cf0fa21d5431f861e811f056c0098160811b023c007808ca24b012420c47f9801a1fe43fb4833924220ca891c3f10fcd448631d8416a23f08241ae826304ad4476393911b8c9e19f288cc6290425445e29e842ca22b140c2898598a1cf027416681068bf31e542fc867a8013002400090e6a2270c041d651118b72128a887c2f906dd44260f09109020d4436024815ca217012428c815ca21300740c2510788a21d32871c1b721c544168398aad015e2a0a881c13103111f9e3dd87e6a203241c44250ff840e012c01150fd89ae166287dc641092a105a489c5b90b31240e49189028ffb1ff448950f98a8616626b9cd751ae6166287bd0ed11dd43d63eb8c84a1e71924025841aa1e3235c44e50ef83c2060c00e8106a1db249442950eb8eaa1eaa42dc13307592006400885aa1d306f405150e78c4e19ec84d8406a1cb02b40578a80a1c716641cb81d4a1c3199c33782daa1bf16cc866c467093d2ee63f687eb177121168668844a1bb1eec3f250db8f760964334866d0fcd43663368256a1af082412c50d5826e060a869c1310305434623384b4a19f041416f50cd926a2362865c153029a008a864c3ad0eba1eaa863c28105bd43162dc851ca1870de41fc47158f76178438a87e4a18308243378258a17f0f041fc50bd913642ee48d881691ff246c47f50b98eaa1e0285bd0b719861b545d950b78da21b745d750b58b66127a49dc91b127542ce2da83cb21631ee43e850af924a2262856c66f04ad42ae00480010c5a1aec20288ff1236226a463c935118d42a641d88da91972384465480390062322853c89d11ae2162852c3c12115428e43b8921107942863dd87e0a13f00240008627080a427633d909b9132249447750998d3a1b8284bc877124224b284ac28105b5424e32f868ca1230a0436d821d055d1a5e31c87830c2a1a3234ac6950c161a5a847c805125d4236105820d0759422e14082b2a1131ee41e786dd0fa520ee495883aa10f08641e382ac90eb24ac43a508589aa14ba841c2f921030a041e383aca0ff06bc2d781c4a0fb191420e507b90a2238e491885c8feb1fd4471860890d7243443550798262008a83bc4d70a3d24a64958928a0eb24d4422484d91c22132499c935126520164028840904b20ec4958824a0e741cc5cf80ad142141ce05580b1147d41c635383a70b31) (ReplayFast.packedGroup 6 0x434935d1d11e4549a60cd8f80a4cf0954932c0fb0119498e760826524cd47fe28791fe910f24d4443838ca40710bc04546059ffa18140348f5f00c63b040368fc300de3fd402790f508a208043308111057e480c40688d710ca47f411c86590cae0d0480290010a7a1ea43d587030c1e1a32917c661245d47f610091fca4c3175c2f952238eaa1e92904c63b0c72488c7fc49af8c6e1a743a186e2902f1f8490446059ffa18147608817021211544d7925d84da02324d7c45502123fdc4d791af1ff6498404349af82123f0c7fb8455135d496e01d8086935f499404348178c0a3b0440b8ffc935b082485642418402049c0928f231ebe024c15f8059048246cc07548178cc2115440b91af1ff626b47fb826d237e4874801808b1ff213a401d852118e926b63308455085a205c2a39005135e28d44d686930c72400c3a9925d011526b622a8661085a151c80289ad1bae099403e8ff5068e31140bd8127024a008c7af846f057e028c1438bdc902f198422a925b04da46fc90e86950d26400c7fc87190c4218dc1fd8fff0116009401d80391f023c8c2788483080e227444d88d71236240440b829b0d7602dc34c80932461496e7e18ff724b63fdc7e18455222e498c933c08b24cb00ec0c88f80a4c73f0c7fb9005069209941b98c448a4b00ec04245218a4215fc29252618076497e0cf8f80a4bb009401f803b1ff23e04318831109e2101c3fe8770a4b706647fd525987820ab292bc039024e0212926c23d05de45768ae885ca47b0e4c16c51d18072447e09380868c0b3ff430291d124a23fdc88f924d1f8646bc7fd819d1f02010492b923d2005495e31586311ffe490c7fc524d822249347af45fb8bf617d492ac345047d490602292408fc3143c28887e11ff1494e1b08186a2f308048bc521f868e0d1490f9004a4a306540d08fc3235e3fea927c6990d75492e197808ea467072406b511f80e6447c8e8c1171e45447e9259233200a447c7fa8659040204246ec8dd7249a3f0c0f09191057212ac258823d10be249444c91af1ff647440ce8ff91f0218ec022844d0836107424b91a4a35f19848d7524d8cc237646eb8197031e3fec7c08451121210b423384b10a661664924c5f10a1615a288fc1171e461984924911f1fee06847fd91af88a246ba924d249249704447af52499f8604240cb818f032a3fec7c08ff708a201040e4890904c6468c34a92478966491636a874aa48718dc022844d2483126420d523f892e124c2cc522f8c7648ba919c1111ebe445c7fd91f5032e3f0c2a3836103c2061a915c5db0b31488e2789002a43717bc2b351d1805a0fec08b8f23080a101c23884eb12123e0288bc65f08a2445a484c041021204448e88f5e8ddf072402080d68c0b3ff437786048fc318c480146ef8c4217ec2fa85f724461bbc7fd921b121217dc2fa862124461bbc7fd86610fc247d2914c759075924262fb85f50c42488c3778ffb0bf6242490dcff500aa48ca484c661041248ac2fb85f50c42488c377921a86cb0d941b483ac8ddf1984228842d0d1a14f429f87190e8640147e1900100a6480c3eb880d12121bba911c6210bf617d47ff862b0c5a400c7fc921d247e3fec911805524823fd2911d229101a235c432924124463fd2920c26323e948fe226850d083a44840228467094616cc2b4523d83920cbc3c5523b924a23943045239831e3f0a91bc20904ad1ff63fe889ca46b248c48a521d8cc211348fcc63b0d25242646b8908a1eb065c7fd46059ffa47e487a8ffb0cc21814802921d1fee1f847fa820100aa1964919d229101a235c4329222a46340042598f5e8fc3401431b8dd90412098c12b868f06b21d0c3f0522d840201548bcc65922f11eb634e86e28c0b43d47fd86610c6e48b47fa805524522024407880d124a224c46b8899121621940d08ff70f5a3fe4226868d0e321d0c80086570c0a0b04378522f889a1a32916c66104124874915cff704c648961af8256a43b43d490d51a987f600b420350f58cc21144216853d200a18dc6ec868d0e8646a487a90008fc31f8480087d716e5484638c82eea3c7478c36f51f99ffa3ffc9088ffb23f23fd402a921d1fee48a440688d710ca20244928899244a48ac02a82010cc210b491690050cb2488e11e922305824002916c54723ed48ae2268ff907f600b4203840523c213ac3d684e50906400c7c090051e460cbc1a58041232e3f0a3d6c3fb0f5948a63308dd91bae01e40cb819d004a00b48e48fc31f023fe4226863b083a106c21684d70a2a124c913c5450b31489602a8201101a235c432823f0472195c91190008f5b00b420391e109d61eb4801832f1f01488e2599221857e3d7a90fc5471f8547e69088ffb0cc248748fc8ff6a43b484490dc1a11ff5486641d8846a42f0a241d65169a2d2226290ac02d23c11eb6016840723c2139480186390f5948463308451085a14fc29e8fc3200a014c901880d11ae21949088ff52427080432c834b047d484622892111fee098c5a552118cc21144216920f8a7e48360ca8fc2a3ff01248ff520b8cc6447a904c4e50a1e101c7fc52079256236c2f652058e6e0bba900c025005a00a4900520380f2063c012802d24033e047fc850f0c7647fe22b841ca3fb0afc11e51fb8e6e29628fcd11f23ef065c7e151f583423fda8f9c1c90082)) (q (ReplayFast.packedGroup 6 0x143c2b241f39ff63b040f98f810a5614fc91c452b9d823fec44e81f31f02066c7fb88170052063c7e18b4b026e1af4802852b00f1205e02a926304123fd235ec06d1bb2375c0848111022e3d7c79181e12212025c0c3818507d20d740098139095612cc25882db0b320a04942452b8a56203a09bc06d0cd60d841fb8385031243ac09b833c8a57224c47b86bc880b14ac2bd88c9124223420f9cffb113a3b0400581f30a7a14fc8028fc30ca2014c5a58405239507ce7fd81f31fee2274760800b102e3f0c036813103120d041ae83611fea4014100865300aa08fc433889311ee1af45a548178016014c40b8ff5235e19ac33390052002473c8af911ca35f47b490f807902223d7c034925f235e1016202844b1ff1487e0058653101e203444988d711ee219492f921ea3db00b48e48ff923da112c8d7526380aa014c7fa8fc3241b0d7485645018ca647f20f9cffb1d82483c906806d233604c47fd889d1d8237646eb81e103ca3d7c088897113fe07cc09485630082142c280802301361662906d20d1d81497e034800b085a112c2598ff920024946313864f244b1c9c33c521fa3fa3d7a908c11700f1481e90388bca2b719b491250998d3e166244ec00b0ce209dc1398ec1113a3f0c035835d0cde14fc860842d030e0ae4082842f0896075c7af8ff900a2044401680ef00f2456c40c4909854a0eb244ec00b0ce209dc1398ec100a6063c7c0806f0cde46bc217844b1ff2205c29e90050ca2472c202c02d0016189c1fd88ef11ea249446b8899101a101403c8471022e2424791481780de19bc8d7844b1ff200b40058627085e48448028651102e476c2f7873d213219e425988f51ebe235c088880d00f1205e005865108963fe41fd842f102e227446b88f523954846104835f0f521c5412c51af801637646eb9249085a176c29e85330b3243d625490010e4e42668009005001619c46ec874d0fbe3ff63eb8cce91cb1f0c66646bd801619448e54605a132203a12bc7330cf1090628791250ad216cc941400b8c0a10bc120800b1d82018c7fe826d24ee3e0490e8ff907f6198435e92710115002e7fe86610c0a10bc6ec8dd700163f0c036842d235e176c2a18ffb08723fe431d92108017239412b834b200a43d4472834104ae01541008ffd0cc2181421791170a7a01a43d587a91ebe183c34687190e06002c80082bf0cae08f248cc8670c12224c47448e58c0a3ff448c863b1ff210e47fd88e51f86241603691ae91cb18147fe89190c763fe421c8ffb07f618dc7ff86392006188412b8055040210bc6ec8dd7243e01a47af82bf0472217c49288e5031e3e049248905200a19643a986090d3240042158565095e12a4910c5010b3124167fe89190c763fe430284391ff618dc7ff87371209487e3028ffd123218ec7fc84391ff60fec31b8fff0c72400c310825700aa0804330842f1bb2375c21691170bb614cc80286590ea608fc42f8925031e23947c0860924921a642cc84a9200124667fe86610c0a10bc6ec8dd712323fec21c8ff9032e3f0c036842d0bb6150c908d28b240306747c051eb8962166248cc2570402015448c90050cb208fc430891b103a219c449891f0482480403680691f863d7c08882bf031e3e048f590030ea61e540b580eea403095c10080551232401432c823f10ce224c4858605085e3ff4330868d0e3237646eb842d235e176c2998fc3031e3e049248599095612a47af9001057e4a2248cc605085e3ff4330868d0e321f847e190f5120b095c02a82011ffa445c0058069244208e23f0c06d0a8e10b2005c8611236207442e892310da217c492889904ae01547fe8605085e445c900853d002e003c03680691f863d7c08882bf01d60bb40058093051e063c79185651f0207248f684e50fc203747fc84710811095e7fa82411ffa1984302842f04c646fc801806f0412095c1af90050ea60d0412a82b9085a149c34a86930e321c1c31b90011ffe195434c86f1120a246c48c87948483497c7fa9263200a196492892111f0200ec7fb925f1fea3ff43308605085e4944031842d243e09040435211a4223fec0cf8ff6a50f0b049185263a4a23ff4302842f0cc248447fd8ff700c610b42a39286a423497c7fa8ffd24a2018c8d78fc300b6445c80286591fee1984302842f085a487c293921120061d4c3ca891d120e218c8bc5211a4be3fd47fe925100c646bc7e1805b222e40143308605085e3fdc31c868d032245e47c0885d24b6248c084886d2422049491052519fee3b049318ec11fee49447fe528b8092107420d85152505498e036920ca4bf3fdc7fe8605085e498c7fd928b04ca497c0379276a4c73ff4302842f00de3fdc8d78fc324c64a347fe528ba5163b02946c06f24a14a2e7fe806f24a23fda944c7d70de94a1e0cc8fc2a50b074406a48fd924a23f2941c4670b314a0631884f10ee149fe01f808aa4fb248c40c524f92362412904c29b0c5a120c92746bd8c0a10bc7fe86950e321a4c8df86210c6e400c7ff829b0906482444e88d712021f0c35e527ba2ba0bb293cc53724361662926c201249949de01d808aa4eb14342b252738de2219c449890aa3ff18ec8ff52098c763fe43109209006a1022936c1e1030949ae15f823d10c2246c40e926d01d6024c935527180723c8a937c125010d09060848240a4db) (q (ReplayFast.packedGroup 6 0x3fd4329813700be19c41bc8867007e00ec7fc8f81123f10dc8ee486784e2022a281c43710ce3fe44498503123e47bc80150ad85821c9c8e6823a9fff04dc0ba805f085a199c800800b0ca63d7c02c8727239a090247bc00b0ca601648bc8867112623dc8d74fc38cee245e2fb86f0922b375c09b800b1bb2189431390030a063fe2441c7e520060734760487184c2234240fc36121d5101e0ba8131026e00ec005862707f6101a40ec6530402436411f42b7826e113c7fc84531ff610bc210800b0ca60d0409b817500be062409891dd1f0105d609b800b1f86477c03081751fee06440cc8f811ff600ec9188fff24b647440928f231ebe024c02b866f24e210b480285270ca20d244388ff907f600c440f91d52006144415b881d23ed207e09b91df00c205d47fb8fc303323fec7ff91d11e4606447c0925b001604947af805724e2401432888711ff200c41a4866f085a14cc29c8093021248c46eb8dd9122e247448a8925120e248c40a88f3103e220c33b80eb0e4e0b94800837d016612a418381bf0b32142c0474fff82ea3fdc7e181991ff6114c09b42b7a3be19bc09b8061085a14cc2ed82091f86375c6ec812b23b2008c237859885630ac41c982b68fef160425a4503807e19148aa841b0a26140c9414607826e00fc6eb800b1bb21ccc3938fff2002190425491551226106a0bac13723be01841048fc30016487c13090050ca205d47fd91e90cde42b42298255068249dc045808d085a0ae49328f81004a00fc01c81090a4e3d7c0968ff91e46024c1fd80eb1036208c49288930fee247c30391bca3d304dc0ba8ffb23be098403082091f86015c7af866f08a6499a0bac13723be09840308fc302ea015c7af81931f0204942924175826e477c13080611f86064c7c09277085e113c0ba51df9f863fd491c8ffb03263e04005805b24723fec329820123be3d7c15f823d10ce224c47b9255026e002c227913d1ff1477e09b803b00c6002c3298125010e10bc2278ff90c4e477a203c40723c213948f49002a3bf458c8ef52638e3619d2469c57b071a498c4695255801604dc02d80630ca608049355239826e002c3299271200a0d2c19f8867112623dc91891f7001520b67c0827124ed05d60058ff90c4e0fec104813725120984856834124aa3fec7e1921f200a14a4328806303263e0401d9257010a3c8c09280311ebe024c0ba81652472207647788ed124a248c3fb8915001a181e303879482eb49547fd8fc3026e018c944826103263e0492b8f23007602140928f5f012600c4084800b0c4e0fec104866f04aa0ae48568341243e401429480e710362074492891b113220b420391e102ea1394801812b23d14a2692a8ffb1f8606647fb5287812603aa942c7070e99469601a91a4a4f3007406a52559f8649e409b9271200a48c400592550ca243648e75255826e002c93890050ca2114c0318ff50412098433782550116023415c8039021203ec7918f5f012603ac411889311ee495293cc00b026e49c4802865124623f0c7fb91cb1fea04dc22980630cde10b4299853924e240141a48dd91bae2d2c622819104863e045ee925b249204942cc8f5f09520b14800527188a614f48e052698d3a1b7a920c6412481420e1f4908290e304dc01f8087021248c4005850f083a19047ff87330cee23c448d812710e23c8c14d82f0908321041c6926391c22232907c131241d497e183815ca4ab002c91892398cea1cf40055231826e002c31286272006475c7fc521f80c209848ad520f86d60622906c35307594586100911d05824582900c467094547de39e8676a3eb04dc01f805d010e049409b516384020b043939162a3db457c33c51e5807e11648e151dd806a44f484d91a4a39745e486cd15f0cf50ca6104836b21b1073e0e780dc839708241af866d04a5058619481cb02c1456e104915aa35f1c8c33b48bd925622f28d2c3fb0c4e477287ac66d06be43aa760d1410b3204e4271489d8a2a469240bc201059208f235ec3fb080d17e625485988a57080411f431d8402194c92a4259821601e20f1c06b04120dac12c41379d82002c09b8443113a149c29581e3102e0c747fa8653032e3f0c0368547200a1af40ce8f810bf20d0486981d703c23d7c08891b5000601e22fcc653040208fc433889311ee247c2fc431d91a247da0f1c52b1d8204dc44e800b088619c46ec8dd704e6082403781971f86151c1ae90052182194415c819d1f0204c486981d703c607847af8051022243d403c80252392008c0e4831d06521e2a87ac00b101e201c449892311ee206489e80e71ff202440248022919307240ab489d80163b0409b84430a56227440b81971f8623447fa86531192219c44988f7033a3e04098913d0cf63fe43129003065e442a468c209241923260058653040208f42809286913b14ac0058ec1026e19c4139806f032e3f0c1ae91032401203607f80228d7b002c407880d1126235c47b8865223a1404918452b9d8247d409b42418cde199c7fa900103e708048f241379ff63b040058dd91bae07cc217843b1ff204dc29c853f0a663f0c0c782411f0104de35e8ec1001607cc21d8ff9085e3fec44e8dd91bae14ac7c0818f0ace15947e185ef0be213f409b90f524f11af67608ffb1fee483c7fb8ec124d23b0400581f308763fe42178ffb0a57) (ReplayFast.packedGroup 6 0x41a94ac243020a061a495c92b11f14a4e011810705fe0fac1b8522189c21d7409e450b8a164882948c4e5251f0c1c047493588fa24d447c528d8e821332945c2a50d424822944c3e107f148c62fb9230a5070be419a527f8cda0952935c2cf0759499e144861ea4ab161c2c784b4a467119c237923281df426c33f40ed81de001c076523991de19d2918c2c50de1488e28c841ea43f184c36f520f8bc607aa905c6a52413026414651f787860efc3c551f591f211f48e551f18c5a024c018829b217b02dc85e914ea3df154465c51e98ca623828efc51b02b9477632e86370e861a3a8ecc6370d1d475623d9144a3973ffc266440389d6100a8e3c5b30be54706233849ca37b0fb41d651b78bce07f28dac497083d46ce2da8304863b016c18e51a7865e146a8d2c74114b12496280873f124945f6280873f11c63fea8b1c1c9011d458639d8008a27b072487451398b66127288cd119099d44d6383874a829f053c09e51278c4a19ea47cc03111f1446640c88f10cfd44261f083f907220db2877c7190999439e31886bca1b7143c20e50d98bc60fac0f550c1807e42b631d841aa13b0be419b48e1857e2382844c65f0d2541f604d80d6a0e3197c911500b8412008a802c2ff0279400e2788c6ca00317d48a74fff9032226a7fdc8ed0cff19fc2fa867c9ff319049004ff78a3241f27fac063119d3e06181813c9ebf17940f54f2388d643a26ecc7d310c9375e23e914e926b226c40c873f099924ae84d891a924b457c48d49239236189c01a88ef215e1af2490c46f0969140602c8500923b194c11e491b8c4e19e248ac6670859243602c82bf047a46cc07749078e7e1cb480548fb8cb2493247cc47d228923de312867e91d7190420d48e98e861a3205cc0b90045239e23e80310c4e42748a248e181d646cc11e48d78cd2095246ac66f0859233e330842c919b01648da40f980ca03e2461c653236d22d63299162915f188c12b48ad8ca64582454c6532395229622b927e91470194877489980ca442244ac20921b5224e3df907091230144280488d8e424822445c05523f917ee02d85fa911307fc88c48858f7244e23e8c7d1091d07160d781c483b306c40ec41df8362077a3e4c7b30f9108460ff8210842b07fc10a41c7835e071a0e0c1af0381070e0d781c288030fec200440387f6100a204c3fb081107760d881dc83b706c40ed4239840208e211ec201047908ee100823a8fbb1ed43ee4883886e4692427c895109d210e44a8842906f225441b47df91c21f7a43dc8e1118521de47088ae906b238441a47cf91261f3a411c8931045203e449880e8fa7235c3e9482191ae2082438c90d1159219e48688a4904f2434413485d9242228a416c92110ed1fee49587fa8fc724ac3f147e192561f82415c92b11511ffe49a87fe825f24d40974095926a0252414c93510f50ef648383bc903b241c48e4819923622d240ac92510290036491800c8d3723ec34d481391f21a6a32dc8eb0cb5182647486089023239c304457b91aa15ea3ffc8cd0af51fee467857a877b22441de438d911a0e323f9c88b07191f8e444838c825f20a409747e1905604ba04ac81101291f7e4098094801b1fcc00647d38ff600323e7c7ff00191f3630c86e08f97081c8d347618f7a45f2109c62f04251a9e3dc91268c0f019c873413d837604f22a2c7bd0ec10a36105828c8a871eec3ef45178f761f8a12ac20904a9094e104825283ab06dc0ea4233840e08ca118c207046108b6103822c845f081c117425184120942281c7bf0d4d101e3dc87ce86531ee43e643058f721f2a15bc20d060908ae103822a83d706e40f542418f721f4a11fc06b0651073633587e082eb01ac90540e987da44d206fc7bb01bd028e03790c0801716fc8444009826e05d402f823f10e23fdc05184531ff6067c7c08131041200ec01180910016113c7fc8627085e10849078189233640141a081d703c219447af867b11da23cc491890710322214074800b026e05d411f88711fee028c2298ffb033e3e0402f8421241e4014328842f089e3fe431391c70262082401d802308de19ec47789251132375c6ec800100124784272888281d304dc01d817501d20434791837d03920c1c3c540a3826e05d44388ff70cde082402f8dd71bb210b429f85430a8a3fec0cf8f81007604c40438023024a049c2378599014607341d083930f161f9428b8336847f002c09b8241089e3fe42298ffb085e3fd4329817523ba44f47c088ed0262248c42e800b0ca6080409b817500be108415b8185047e078402c8f5e84833fd440e8ff70016194c100813702ea017c1208ffb246214fc2168fff01f2199c1a090ad200109060058653048212cc80091f51ff210dc89e91dd11de3e044928899080e00048b042418016194c09b817500be3d7c02c82410a4e150c2a38545200a181c2818ff9068210dc89e91dd11de3e04492803b21a6226404381d7080e042400191b484833d7c02c800b0ca604dc0ba805f085a3ffc33385f720020afc3939273048120767fa813702ea017c005867106f2400c8e0842d200a199c800881d1ff648c447b8f5f10ce004c936481d86f204dc0ba805f001619c40cf882c8c0f016448a800b0ca6080415f860723e1140e48a800b0ca608046eb81371bb22074281823ea00705d429f8ffb0016)))) (q (q (ReplayFast.packedGroup 6 0xd1484188cd10c50c46473906b0676406c9018fef068a420c42f886321da4404188900d007a09ac31e8231060e0df2188c8e720d614848b1904723ae47fc8378fc1062242f28b1c521006e46ec10a914b1f820c1c187829720de3d3c2889162a407239c83589050a4146ee01a830d0429443622e803d04d6470a85ec0330429420e02d83450a55239e19d901b0a42194c22992bf210619dc47688e30a02239c7b9805b09663fbc836853f058208ec1a080f8a107148431386251223411c8eb906e91cf194c28088a5847a4a9c7b9485781260434470433b8a42114c85e825d201a0cec1868fc10a420c3c83791d7208e018492d88a520d64afc82f84330cfe23bc85788f925590cee452906b217a0974806833b00c214847408e7d11ce411c42b8fc10a1e44340479125026a23542e084670a72166242bc521217a097480688a520d6239c82391d720de420c31481ff00c23a0473e8033227e214442b90ed122223bc82f873f0cee17fc300864f0ee241b427291bb122a12cc20c85330a7e3dcc2548fef00ae1664096800d092e4a4a85ec33b00c249dc7e090bd06220c34837900d007a43de3238230a17b0184452906b0116420e01f803d208e239c80648a580c214847408e7d08ba099496a866324ee229480691bf246e3f048238635006e41bc1a08313042a215c466d10106f90cee290833b119a41ac22e82650cc646fa466c5210676475c823830706f2239c466900c91cf189c01b821521da4afc47792b10cfd0cee183806106f2148483788e7201a0cec319908304ca41ac85e866f257e235429985390a7e417c9019047006e10cc10a90f70cfd480e03085210676496c084803b20de403431983071d0239f4287912508ce166424b85c11e9e056401782970266085419b8855071e45941b882ed0572435a85ec4530a41420e290845324ed239e1bc8521119b097401e806108a619bc4d691c304aa0be41f483708a433a0473e9065217a403401e8063259a4b5c83592d9089e411c82f873f11ce406c4d688cd0cde095417c83e9210608bc323906f09d22d6c5b585210e920cc493548cd91ce406c96b906b20be1cfc90192cd00c642f4806803d119a04241158231051e182c12a82b922cf0bb48b3867e91cf4b6422792d720d6480c96688e725494b6e2be8548a5b3018c96690bd201a00f404552d7a59a018c85e900d007a11540455203a59a018c85e900d007a480a966d0bd201a4194135906b259a10f482f52cd919a42f4806826b20d64afc12e901b0cfe23b4471850125994b56135803d00c24b2a969c63d045d4b360928f72a23343b491c50bda0be42f410788cd2232049c7a782b1052e41942278559172944662279119259a41aa88cc8cd0212419421e873f22314b4647a867ea59b00fc466863b218210742dc8467024e128a962c4d724554ace2dc9200a17b411c01b8635119a04248328125024e3dcc82f8f4f08620a5c23e809321794ab60938f4ea54700dc31a918d061a200644f88010429463627586bca0f30a5c83c48cda0ca2334012803f007a00ec01c9047201a3f047a784eb052e4b149675079886e4b3a466c8cd20ca4a8c7b9805f231a406c8a4842f089e1154823906b20be189c329873f0cf224ac4778f4f215e025c9568883201a3f041039078a31b017c043820900be10bc2278455208e41ac82f873f0cfe23bc857888311f23f048c68f4ea547233402f906501c24524217844f08aa411c835905f0c4e4acc39f901b0cfe23bc85790ed11063f04098808504ba4a8a961c059057e194c926529381263d3a466c8cd1e9e00e4031929320d64ae622a8086a55707240fe529380c64a4c4668f4f00724aac80d8087256710bc95c52ab80c63fbc4668f4f007241949668084a52723347a7803900ba4a4c04248e7885e01742278455208e41ac473905ea52723347a78fef20ca4acc80692c325a2406c130826520d60824217809700ba00e422792ab208e4ab4327906d25360b5c94952d1885e4acc806844f08aa411c83592ab0ca64ab2961c8cd1e9e0174960c039010d4a9e16092a6a567099c95948cd9fde41944668f732586017496052cf8c6a452c85386bca58b10c482f52c3814a4b0c962844f208e417c250847d13ed4b1608d905ea58741942178fef259a406c0cc902d04ce09b4806906b005e0a5c3148653111243b44778679257f1cfc82f48cd9fde4194049810d25864b140eb92bf00c61494466901b259b098495948cd919a194c22a906aa57f4afc7f752cb8cc618f4964d23704aa08c4841822ea58b4b0c08680931fde015c96252c78c9208c2962c0a5089e1154823906b20be12841fd803108fa23e44a289e5112e05960b2800ca5873fbc83280632583021c01d92bf83263f0295ec39b05654aee324822ea573113c95252b78bb6434295ad1ff208d4ace0cc902ca56310cc82f52af80ba021a956c0370c5219e447790af21da453c8a58471051e463a955d05f0e4a4a9e259906c91cf194c95388e72553048404252a78072239e4738f4ea54b417c82389251ee54a8e806925f806e1af410a84e524bd24963298924a54310bc225904720be1c9448d44a790fa0d42250c4a10b02129a201c03508054a7e33780fb04a94a7636a8748a52f08243379295252e435a94dc2d7253319a486b48d785ae235a94bc02302ee) (q (ReplayFast.packedGroup 6 0xbbc8378291052e0a541618f4f25fa411c1fd84350c6a1af410a914f09ca0c1c18484730f0e223c3a8869b0cb6204297ec3111df601147fb92aca5f7072406e52d1a38a4b42978c0730e0e4bc297bd16505d94bc6039866900de0952950c6a50519446e0cb9064a2330654816506d832a3fba37ac6290c9e1c9c88c88cc84b3009c028825880e71bd4835906d25e201cc8e288f5254241b437a911b20d54bc6392905e8cfb096c46840738cfa3fbc95080731e9e41b437a906b0c9e0c4477d92f1009e0154028901b1ee6417c392892b208e4be483281e125ed4be629f844b11a94bde1888efb033a06847e0902d06ba434a978d2a106223bec0398f4f2423009c908467da5420c4477d80731e9e009c0299211254241b437a906b0c9e471447a905f0e4a19f2976c04b08394a8637a906b252b0c448da8efaa44b14e4299859880e71bd483583111df601cc8dac44120bd074e238914e80e71bd483581d3201a18a4836864f00e646d48e288f5244901ce1888efb009e014c02a805100e63fbc80d8f730dea41ac836812303c246443a4872713fa28cc918c421252946d68da83111df64bb403c41d3a36a0c4477d81d31ee601449188079252f044c82f523183a63dcc83686f520d6193c40391c5120623d439392310cf1074e0918043012e074c7e091b520da1bd4835905f0e4a01a432783111df604743a489fd146610840ce9065254223d48e2807900a601547f792972035470e12d902c83a7010c10391b520da1bd4835864f06223bec8e18f73012e01a401181311fde014c97b8079238a23d40e9905f0e4a246c33c90470c4a4bc483741d386223bec021820723863dcc0348097004604c47f78053236a4bdc03c880b103204d437a906b20da3a0473e91eb20be074c39284cd08e2460297bd2f920bd470e02191b506223bec028906d0dea41ac3278727058a044403c880b238a459447a82ed123619e414790470c4a1f2c199906e85930b2448e51b586223bec7408e7d00020094001802b005a00a480690471f82417c97b92f9236a3dcc83686f520d6417c392864f06223bec3a488e113fa28cc80d844b04b6470a8dac649012e01a487f8135095612c48f5889d23694be6188811d1df54bde82f86f520d600941888efb00564034016904700523f04978906f0c4a0424836864f0e4a19e44788819099a11c4879844b20ca065c0d08fef205a4bd60e4813125e70cac0ab52f18c921464199841f019608ca977c50f22491bd61888efb0dea4bb608e905ea5d718d48c652a7878607528ebc0491fed1bd61888efb0dea014c02a8fef23ae406a37ac6f5254d4b8e14b82ec8deb1bd482f806906223bec7408e7d256a4b8c012802b005a009c80690471e9e18f4226841d21e6233c28a849325894ad61888efb087e10d495a9064a5c741b437a905f0e5a01a41888efb00f22024403880b215e238c8b2881903e6406c10492eb1e9e025c02092e3004604c47f752eba5d6011c024900d25aa411a975d2eb09994b2e12f92caa5d711c423e90470c76239a971c16320da07cc80d82090dea417c39680690cc2025c02092e321ae0954011825f05fe098c0e48371071e0e6c15784cd08e203728f5c4ab23d507ce32b81f2a5c7010483686f520be1cb415c82ed051e458e0e4812323451bd683683111df63dcc02882c502221bd481692e725d6238c93e92e32036198c13180eb0122024c7a7806f135a09541ac82df05024bb40e4804101ba11c482f872d22c601e4266881910154bb67b986f5205a0c4477d906d25d6238c971901b02ea4a4a975c6f5205a4b9c1888efb02220144403807925d30c4477d91e51f82443482391ff20ca10fc82f510d8622443477d52e786223bec012802b005240347e092e584d218f48ddc32b04611bd61888efb0dea00b401490471f8247fc8dd52e38cae222a96cc30f25b11bd683682c506223bec088805110ae202c8b2872b05dd1bce37985fd0de9215e1888efb00f2417c21a843f208e41948ff890510ad4b8623892df8c6a453a96ec19b20594b663198214a5af0c3459952d58c6a375a966c4690a054ac617c8370a55b066c7e052a7a3ca3f02952c07922da08f2949c5211fdd49ae330920388a21a4a8f2c3111df6063c0ce8fef120a41928ebc3111df605d448291c3a05a46ee0d09064a2c70c4477d921d208e443621a905ea17b01ac965491186223bec0ca818f205a0cac7e048e7889a106a452c66f04a914860c78fc086231484188806308a64742188c911062240b4130901b11ce3fbc02d826d20d6194c133900d1e9e00bc14b888910a2238c8fe88a49223417c29080631222022e229808a92233d3c01f803d208e403415882971221239e7a7852111ce479482390bd085e117482f906b126b046c49a51019032133285ecf4f0a42239c8f29047238600f480682b1052e417c488c47d09422c62473c311205a099c1368261201a41ac80d8629052e2334428885511c645942808f7320be1cfc08d92a705d9215e7f781911f810df68a7909b0cf10cee02c88568623148419d901b11ce41ac22e83110cae41b4031890509663fbc7b9805b068a417c15f8115047221848d880eb23a24a4a188c37d06212336017829722950df6290862106fa4034319863512210df6473906b0676406c290803d04d644341188fef060e) (ReplayFast.packedGroup 6 0x191420d529b80ce0b7a94bc66502b5231642188c4a52b0ab4949c64304614a4610c8336a51f1fac63b525f8852187a7fbc60f1fed479636990b0a38701b4869518d857e0d3288dc6650f4944668a08786a21b1e4465c50e7828a071284bd097063142f619e83a1055d41be1cd82aea0d70f8c16f506589fe1662185c2f5110d0a7e185829ea0bf411c0d148cb919624da823c83b106140b6156901b850a1b7a806c63f0f063fde30c86de8457011c1154ff584860b627f7c82710953dce31a88cc9e9f18f401e822e9df711547fa48d389aa234a740c5f50479235e7fb823290af019c94d40b58056045c429865a80e702d425980728c63194c31483118e7e19e214ac4f121cd058603388d6816b3a041888efb1ee6014414a9047005a419403c880711c6058480d91fd016a3a041888efb1ee6014414a9047005a419403c880921da42bc42b8161203617d432986bd20d6139485e900d042a0c1c04788cd03923d3a2fdc6190f0d02d681685fb1d020c4477d8f7300a20a54823802d20ca01e4404881510ae06fc0e48f4f012602d423e905e8bf73a041888efb1ee6014414a9047005a419403c880921da42bc42b85fb008e403431a86bd252208522fdce8106223bec7b98051052a411c016906500f2202487690af10ae17ec0ca8fef02621f9488c84e5201a1af4199863120dd17ee74083111df63dcc0288295208e00b48328079100e238c40490af10ae058480d808f0f1613947f785fb0d79419688d8f729d030a5488690468a4305c43fc429590ae058480d83111df63dcc028829520ca47fc8358e81201a00ac290511b86224a5c77d4e8190ae012414a90650c920b0a14ac8571ee60c4477d8e8120d6417c08992b505293a061888efb1ee6110c94b82959d020a547a7885700920c4477d8f7300a201e40cb81a100563fbc81692f520193fde069808e9d03058480d83111df63dcc40388e31d0222448354e81852a3d3c42b804900e63a0473e863b089a239c20e8493095e227214ac8570092058480d8f7306223bec88d906b0ca646347fb906f0c4a0a54832844304b246d6302867a852b446c8358857009246347fb906f0c4a0c4477d8f730216024c01380510a1e107420c864908e240348da8809052946d61888efb004e205487680b5042a06fc947518d885e058480d83111df63dcc88d906b0ca6096440388e31115446e31d88570092239c23388570c760124226841d0a2a239c05284a2a21700a421c918c9f830c3410848579f82479442b906aa0db1924976485782c2406c1888efb00523dcc02885218222140443291c5052b46d403c416186223bec0b0906b10ae40b40ba8fef0a4205848358857205a05d485e900d052a41b482350bd808e4b92836cfef06223bec8ff911a852b05848358857205a098c973829506223bec7b9811100a241b442c91c500f210bc34a506d80e60a540b0906b10ae40b4885906f0c664b9c1888efb1ee6044402888cd042a3d3c18392e900f20724404808f215e139435e485786223bec83683111df642f4806802b02c241ac7b980510222215c40490ed25b241bc0d0819b20ca3f048ff8511208e47cc31a88cd1e9d446631a925ea17b0c4477d816120d63a0473e825f223242f402392aca2330c448368efaa21718e41319150a1b70eb483cc759056d39fe2f085169223192402592c88d371cf433f41618d360c4477d80730cd205847e089110a324b72488c3111df60584949451980d60d7491b4161a52a1a6c1888efb1ee60444039866900a23a0473e816100d604c412a923705aa0b3c1ae8363075a40b428c900d005618a473f8079101242bc876925f25b20854823906f060e442a28cc047066208ac1e6878a82c34a5434d83111df63dcc08880511fde058428c8911004a00ac016900d258e411a488c3111df63dcc0288111052a1a6c94a8fef02c2146403c880921da24448068e7f0cb622247a7828f20f2411c0e4808f02ae007482f80dd0e7e102c5a45079a52a0c4477d8f7300a2044403c880921da24448068889051e196c7a78e7f215e05848378625229e497c238801d25f5244694a83111df63dcc028811100f22024857869b1fde058428c906f0c4a01cc3348047045608c432490470d7a1394047815d079a006412a81c9211514668378625060e41e440490ed1222085428c49118622244477d507986223bec03c891180561466488900c82c33fbc1888efb02c20cbc88c41619ee61a6c408900d1cfe058428c4e7f86223bec02080491e9e411c32d843b10b2471412c451986223bec015815d02ae139428c85110392411c83290791e9d20460238647066608c20b0cfef0d360c4477d80730cd23a0473e8013003204cc12a923705aa0b3c1b883ad02c2144488d469ba52a0c4477d8f7300a2044434d9047005a204273dc73f0cfd10162e484d508091a6e1888efb1ee60444028869a911f011420c469ba52a0c4477d869b102301e48e288f5257e19fa34dd29506223bec012802b005240347e0864920be1cfc34d82c38896436a14acf7325e20b0c14a469ba0ca4b441888efb00f200ac0d091c32019196e31488cc86131924025841e858719c43a742958e320c4477d8111046a014403986eb1cf639fc835868b0d0e097c131905f201a40b40ff802b10ae202440591c5215e43b48b292d905e2))) (q (ReplayFast.packedGroup 6 0x35cc855818500a642ac33e915d0a7e066c0d08d96a1571c8434c8d1f215636ba8aec7210d3234a470590ab8536120c8554d7380a636846e2819b0cfa387a540c00715b22a045c9d2731c6d2b6669684351a612a06390829b05da21bc40a9341016d261699a8d211bc6045c39082ed10de23f44468dd51127012432acd85045b06ec0dc819b031e374c6d380e586ba060a03ac981072a0e9c159822d266a03943908ad90caa01d46758117112645746e84893845a2b6403a865519d60e541d382b3130203943909335112619bc86b898504c62a046e94b77a2ca0bc2540c1a1032a376c4828da6930b0094675811704ee37741ae8da700a6261403c843b031e37540248d84930b188c3908699101223f435d847f001125ee302807891274d2458f40758c5e195456c8395074e0acc4c0822d01ca1c8434c93350426215447f86bb08fe33e432a8395074e0acc4c0822d01ca1a6499a87210c5e084c42a88ff0d7611fc8b28859022e0bb41608def268207fc99a8981004a0e541d382b3036e01246c9866f04aa224c54080a900ea10bc22686f51c8d01d64c281b715022e4c0a080750fa5224e6c9874904c6066c707465595b20e541d382b3130208b40728721266a16142c685970b26224c0128d2119b618bc8a5885111c635cc32a8d250ddb01540f946558d321c84690862f004a452c87688ef10a207fc00a839507464d3469d866304c6435c69486ed1a5a0fec32a87f50ea2187c31c86871a8e0cdc1878b888cab19546a59117034234d2376cd291a4207fc00a83950746012431d8d19066a187c186875112f62ddc3fa86550dda352c3cc8b8ca69b193c33c843b088634b469a804925f24cfe68c933d831e347a6b9c395074e0acc99e8b1f2692349256cc395074e0acc4c0822d01ca4cd456c8d210c5e00fc3908699004a35cc8a54ad98b0a165c4c0803f094a0e541d382b3045a03943908699266a2b6431782131ae7215447f8b7da6821aea56cc03f037a06e46ea848316fa2c64162807d020e3552072d3351bc618bc6a180250b2e1614109885510b242ec878933f007e01246848da1022e128c727847f0b2e06ec2c685850b2606e45be8ad9016e03946b9819d031e39846e2853f24d94cfe6a180250b2e06dc2c284a51c6e120c53f914f081249cc684803b2673051c6d05273886a393a116c981072a0e9c1598597037606dc2c281bd21fe011c252822d1c6e350c6d08483053629fc58c821f028a2e12480c66304a908b62c28597037a06ec87f84a5130200f40128395074e0acc34c87212672240466d92731a4a09543268663045a34ea480c72105364cfc241862d111a2df45ce8901058243c48a7934919da10d46f7534984aa198c3a4533f85364cf44528deaa67b0b0458a53398e42011c01e81bd037643fc012821f26720a6c99e8cf51b1e045c99f8deb22bb0b0432b805505da457411e533f837a06ec87f825b0336382a99ec29b036e120c316888d16fa29fc5c28901058243c48a784090296361c671825f0876366299cc7210d3200f466d92731a4a097c69d864f045949ce160865700aa49cc11e4981a68e4ce41ca83a7056606ec1ce81bd267e260480582da93034cd40dd81bd266e4cf44c08e730582402c6fd4981a66e26040dd81bd08fe393c160900b1bdd4cf699b81bb037a350c160900b1a494cd699e93351a7d4cf614b829b1bbd4cee99d82c5057e37fa99dc5970b1a16142c98d57058235ca99cd347073a0e541d382b3267612cc16c9339037606f49a4933d00454d2e6f582bf1abd4d266928d151a420afc14c9336a67b4ce414d8395074e0acc99c933b12d218442cb85850946260499e9340a68f06ec0de9342a68b45b403c5343840e008a4c0c1bb037a26040115341a68211fc23d8d2ca68334c42418e26a6730e541d382b3267606ec0de8d3f0046081c3088ddf052e25a499c933d1c654cfe2cb858509454cf62cb8585267a128c20d533d889e11341395339872a0e9c15982071bbe34fc14b85970b0a0ff4252933913014cee0dd81bd20154ce623e8e4aa66f06ec0de897700454cd614c8d20845b06f40dd90ff1a5a00f40238cdb1a3210ec49184f11a8e191c0cd8d2904b608b2999c16b03b522162dd83cb11092446337806f122108b6196822ca66302c40e346c18d821b3430f532f8c8218fc28d46a38f7e1a8c2cc532d8b46439a995c17902fe008a994c5cb0f6a06bc2d187faa64f135c2ae851ca64b0a1c16f53238d961afc30f53218eea1dec30f531f8c2a182c3c3531d8b464c6a8ebc64523ae1074067c0cf03a94c6e1db80ab038d4c6612182dc925b169c3b687c9125a4c5298bc3d1080d4c5626a854f09ed4bc62e192f085c315dc23984f485bb0b841cd82dca62703ec38382dea62301a4216530f8e0a4c361f890dca61716d485853098eda0c62983c4df02794c161e290b0a607073446a836ea603177489652ff88de43a22fdc63f0bf61b8a29dc6150a754bf6122824b07094bee1ae806b21a54bd62f0912c90f7191c32182408af30c644398879110e21ec2bc84f6a5e30f44858431787160a4418b52ed8e0e03ec25a47ad8c7e1eb2974c57309ed4b9e36786c30c3d47961e791e48177031405d8022a5cb086413752dd88e613ca96cc49f2593190420e52bf8b6a101a95ac87f109147962da91e4a55b) (q (ReplayFast.packedGroup 6 0x42bc47c8dd508964ce451946f58d3603946e486710b2e06ec0db85850b2606f49258e43016a376c10390ff004638ac24f845f008e11f428e8d97153e051c63640b5816a1bd40288e610966359a925c0e50d363724338924b0e994b4630c86e6a2c34b4447790af22c223e40c78a7f1b654b4692891f51c9d492e38c8ad925a2374a8b0c1bb037a081c87f8023008e364c47c8d8e9ba7009c12c807900a629fc6e950f5816a1bd4028805314fe37146e9c4b31aa1372656c8d35130a3484015897b238a23d438c867e92f701e4029897a930b06ec0de82070046011c68c818f12f729fc68f493592f6246a34dccdb0d3633d449a8cf88d37336c0dd81bd0d350cce29e90f481cb06ec0de833301ca336c67a869ba1fe33ac32d90ed11de4d42072c0e51a5a1a6c08b802711de23d487691c50cb601e46ea81a1032e01547058daf0cfa37aa072c1bb036e06f487f80e51a4218a4015898511de43b410a8307032e067468f8d1900921e2a4c2c67f0e7e34c2072c985022e06f40dd90ff01ca471447a91610cfd039601381bb037201e40d0819700aa374c6d380e51ba1261632d86f510b243b48e288ef130a19fa6a3cd4b1bce02d437a80511d0e12cc6bd43338666471447a869a86674d3c1998d47215e23bc33f9251130b1cfc6988e4f04b226126a3c02d0c4e0ff444186bd23c213946a38d2911f2383a6a3cd47022e01e46e48055036e380c9258d869b93065c0dd81bd04124bec12d8dc9009a008a6e4c1b7037237226a3c1b71a32492c6a352fb836e06e40cb93531b934bec047832f1b914d4e4688d7ea69f0ccc66d8cf1269e193432786510ca634246888ced06be456c86b885704b60ae466f8ceb021a0a5c39e9166a69f00c431381bb036e19ec48f88ef19c642bc87686bd23c23dcc2728d0d19d60cbc023815e8667189c0dd81b7269e19ec48f88ef215e43b40d08cdb19c600c47b986bd23c233ac2728d0d008e0ccc0af534fa69e23bc0d093518cfe1cfc67c534f8ca606ec0de90af21da220c0d08cdb19da338c7b9820919d6011c011534d8d3a45ba8d3c1bb036e16142c98159234e055a9a4c6510cf546760dd81bd23394d060a08406a66b184c3734b4d89d62d32739c49f0dc5260631b88e8894b115c3494213823611f45054007800e0e541d382b313024d0471982131a0a00f499a85850b2e129469f8e4b08fa2e7a109c00713024d047198d3f004a4d246ef80470426399c21d934d096639cc393864f1256392a9a6c00713024d0471980251a7e4d246ef80470426399c21d8d6f04b2202485788f91c95084e6ce819d031e084c72e53499ee62164878934925aa392a9a4c4351c954d0601f80491a0a36740ce8e5d031e370453fc1bb037214fc0c24213920a370203ac093021a02da003c395074e0acc4c08075000e4d2414d85970b0a29fc2518cf908fe046c1094a7fa692165c2c2803f094a4d3401f803b1b1e0a6c9a08a7f16314d362c28597007e129414d8483173d29fe0db8a7f007600f41ca83a3028a2e141c18334a693165c2c28cdb007e00f4252933526822e7a0a0c6390d19001e0038981004a06ec0de8d310e7204740a090ff1a5a4d0431684352396453a0a0c0071a62047439c8981004a4cd4690862f028223365bb885482834cd48a58d20800f001c08b829b00e201d44c08395074e0acc2cb85850946233423f93411c8e012c00481ff0cb6214425981291ac601440a048cd8b2e16142518117053601c403a8395074e0acc109d3391415001e03a89810426165c2c284a30c5e233442a90bb10a207fc08b829b00e200941ca83a70566001c0a09339896604a20a0c025036e282c4e5894108fe4d040548049001a05046c94007800e014405b847f130947c60ce8e42930b12cc6b1421380ea0a6c4c08395074e0acc2cb81bb0b0a06f44c2821321fe011c13484a5173e120c705819b1b1d084e08b829b00e212cc1094b7da29e2a068b48078930b0a6c1ca83a70566165c2c289850946002423f8b18930b0a6c1ca83a70566165c0dd8585037a43fc2529341163123fe24191f084270e541d382b30b2e16142518129001211fc5054075874e01d415c8981004a0e54159898504262a046b982990c5e452c42a88ff16fa342401f8e3696fb35cc31782990d321c8435d90ab007e4d02540c395074e0acc15c82130b2e16141fe84a515022df4855ccdb023633e25bec03d1a42046c0044a818c5a00940db82992296215442c88ff21e22a046a18d09090600ec53f933908112a0631683fd0d321c845be4213804a2a04390821319b600fc01e8d2d266a348431682ed22962236876886e84271c8414d82ed10de23f4876888d042635ce6b9804b007e33aa6b9ccf5007a3752540c5970b0a350c684829b007e129471b8483163201f45054985874e0e7403a82db057226040128a81266a2614317914b10aa459456c873705d92a061d3839d00ea0b6c4c083950566165c0dd8585037a43fc2528a8115b3047408b8d309503011c0de81bb21fe0ae401281b9150235cc39090ab15b20a6c176886f11fa22346c7818f033649ce6d78e0b22bb0d748d650ab8e4206f40dd90ff00f2202440590af22ca0bb414d8d2d0c5a4d048a74d738572350c71b829b09062c6412f8e6b0e6610ec8b34a81837a06ec87f8a8100a606f40dd90ff0372) (ReplayFast.packedGroup 6 0x113487f866f0b1a0e7488b87e7035a098c25241ad8372038433781ad072a06dc1d183350422435c07d89e313a628245118a3714520ecc17a87b507be174c0ef88470fc60a441498d20825b02a41ca83a7037a06ec87f82ad02822b641048023009204b46988d19087e34d4482933c825b16342cb84b5037a06ec1048023009204b46c991f1080b24140c78db2825b06f40dd82090046012421f812d0146229413182111b2e100e0cd8e1284230e741d19117120a0dc2096c0fb080a0ae40de81bb0412008c02490ff004a06dc2c6839d0e5a284414b8ddb1b0a445c48287e71bce369c029812d0fae254437989dd129a242c05387ce828306f40dd8209004601241fe802519b633e46848d7302361cb414b921d19c6098c67888cd1f8102a61d381bb073a06f444580a919b633e4676811b0422050416d8d090582195c396840321fe33ac017829705da21bc43690ed1206245c8a5440399da33e466d8597073a16141d1849f19ea10c423e8cfd222e2414688837719ce0d2c5e54141842210bc445866102822e4c8a64211815233e466d888b0cc2001c31b8597037616142c981bd04221a743a18403040e43fc011849f19ea011c0a086e308fa338c228821b19fa14745a64403800e222c10887430d3a18dc2cb83a7072a16141568c6d1ce508460548ced19f2336c44583a703760e541ce81bd05b63424160872d042243fc22682ad19d60a5c5bd421199f2336c2cb8585093e33d423e8b2717ae1a2c5f24143833a37ca054cad91116001c31b8597074e06ec1ca8585037a02a469280550422100c24f893f00f2201c47181f30286350a201c2110152349402a8ad9037606f487f8b9302ca350c03c916d03e508460548d31111610d421f8d2d1a6a47fc482933e8153222c33080a9080608446f7843f1be647fc4828d87031e36a2108c0a9111619842018b930422393c21f84049727222c6368006880b39848ff89050809084602a8395074e06f40dd90ff055a009c56c839d0dd60b0432b81f305b6217c87682110d231cb49264211837a06ec87f81b700120a5c1088a7b266e05140248d92880710bc56c80070b2e161424f81411726100c02a82c103e6217c43090ed22ca1a445cb84351ee600225cbce271baa1cb4971469180aa195c16081bb037a081c01186910e324932348c42f0c6e1a4410d81ff0dc9100e6f784351bd505060038637074e06ec1ca81bd0d3a1d0c3718691055a086c9a140a995b2222c00386370b2e0e9c0dd83950b0a06f4054849f0282050e34e87430dc60ab41038023043647720a0c0270cc206ec0de8143040e008c0238b9700aa01e44048807101642bc471881903e6393c71b8da108fa0a542018e831cc211448778140972f050c0de81bb040e008c023897f9b0e063c0ce8da9120a37ca0a1c027028637bc6f58dd112fb3dcc85392d48287009c02a80791012201c87688e303e6378c7b98e3681532b644458661000e0e9c0dd83950b1a0e740de90ff089a0ab463680a900aa014c6ff8dd11b520a5c0e687e71c0e1f5c5cb40a9837a06ec87f80270c6e01e44059165015237bc6ff8dd10e5a0a5c17840a9804e01e44058819100e238c40490ed037a06ec87f81b7040207cc6f18297042225fc4be8a7d004601246d0868d02861c643fc80a9099a393a636c743245d222e03a83a703760e540de8d3b1a02391c6fb811718da39ac4458e2f21fe0ab46ee8273052e4ce44f6488b98da39ac02a8117004e11f421a80791012201c85788e3229e17d405ac88b016931b602a8117004e06ec0de872d058207cc430886522ca47141768079052e10d46ee90ff1c5d2a7e0cd8e16949b067472c49df837606dc02392f2928345746de493f804e00b469646f5a28602da0ffc3950b0a4d020b2c02b004e348205ac4b31ad501d600386f50d3a02d421783a703760e541d18593037a261432090ff055a059466d8ceb19f20a5c017865b087a046c42a8cfd2176199c259891519be04a429e8075127e11c430f84170dce1dcc2a24165872a0e9c0de81bb016a261487f82ad0dea10bc0dc844308822b647218d31239200240ff82970cb612cc48a88510252358c29f894113be024c02881651b651bd605a81bb037a1bd487f8985930a10ec2208e26930b33e42198cf48deb02d437a8cdb1a1233ac393864f0c52196c4bdd0ed112723bc33b46f5837606f4221843b08822b647138e431a62393c0048727052e196c42a916505da0b046f7820925f2008c6d980490d37063c6c944738162280a202cda1031e3712072ce6124a238aa05ac6f50d3603940d68ad9016a335469a8d310e7e26146908629005625ec404880b238a42bc40c88f50cf2193c3288d431a8e14f448a844b096634b426784cd02521af42ce8473080a293205ac5970b0a06f40dd80b521fe127c0038643040e1a6c56c86f50046224c34e86e304361cf499c89fc9127165c2c281bd037602d487f849f0d362b6437a80e50ce2224c39f8a9f1c56117c23e8c6e953f039434d8ad9016a224c39f81bd0376081c011804721fe45846c789ab831e29fc6d74893837a06ec87f8e431c9e389c3939160816b1a6c072889321ea02d2449c69b0dea039433881bb037a376c004873f153e378c327892b1baa112c4d58b490046224c1394a9f80121cfc0728ddb0d362b6437a8dd31012))))) (q (q (q (ReplayFast.packedGroup 6 0x59623c87fe814f06dc0dc81fc80ff01fc0538ad919b5057e0dd81b7005205949798d18814f01fc08d811719f101fe03a805d00fe345408d8d6280ff043408a8d3080fb024c02c88e080eb01d400380a702be01f403f8e4704ca477203fc075014e08240dd81bd12fa01f469880a702be07fc0b08d63021a19a412a82b900ea082453e8e27000e1a742cb8585093e0e9c1ca81b70b260ab432a80090cb6245c58c8855007627dc8b28b1711a20ffc3718b1b0c7e148a03ec5970b0a01d4053820914fa127c1d381bb072a06dc1d181bd00fe046c483826504c209741568023007601f404083351412084c21982f11b1e272c0a28a04842738bc6ee82970425241e483873f014e165c2c28075041229f424f815f0cd2095403f811b074e06ec1ca81bd004600f4156892d23ea00f40db82f113ee2c5a496c73f08661c1c1788b1e920f001c05385970b0a01d41048a7d093e057c8ee807f074e06ec1ca81bd1c5e11f4011803d055a377414b8b9e80ff057c00381ff00fe477469d407f814e057c0ff81610cd2095415c8075041206ec0de897d041229f469684330e7e345408a81bb037a008c1048a7d1a5a01fc8ad8d4b0ca2246c478888ba2ca0bba03fc03b1a3234841ca83a31a520cd41868b3300fe27c20ffc075014e0e541ce826107f1057e03a80a7041229f40dd81b703fe222c130825d120e24b46908d3b1a8634b469480370c5210cc92888ef215e43b435e8215227e13941838d190076057a496c075014e082453e81ff111609744838395074e0ab42cb8585093e046c12e820914fa165c0dd81b70b1a06f40dc802300fa020450484b5020e0ae44c882130866260a483cd311c4e393c72380091ee6193c393862712f5222e0ff85970b0a01d4053820914fa127c1d381bb072a06dc0de888b120e34c47278e470e4e229401182b9007a0ab4004865b14d62c6442a80ad25ed241e03a80a7041206ec0de897d00ea029c0ff888b0b2e16141048a7d093e0e9c1ca839d055a241c012803b114a0ae416f892d0236264407d8212932338bc6ea8e37172e223432d492d9a7634b4219892c920f06ec0de80229117222c32a820914fa0bc448384331a76260e14b8ddc920f082453e82f1037606f40118025007624b408d829708fa377448391cb228924b60db8d211a76350c68c86350e7e193c491925109d623bc69a90ed08a608540a58a6e83ff01d405383a7073a0994331825503fe0b7a32acd31052e0022178ca291a5907fe22a92648153052449640a7814e2544053812500e9029e1ca83a713060ab40ff8075000e28e4053933b0caa208414b89570cb6215442c916521e202a447c934a8153046c53e80a90e320bc24abcd6b057e37da410cdd1057e355232ac9af0e861952053c1ff1472046c1ce83a705b20e544c182ad000e165c0db858d149a25dc4ab82970162029c6e88d55132201648a684b501d620844328c6d1ba214046ee4a4d83fe28e408d839d074e0b641ca8983055a01d40038597037616140de8a7d093e29340118a9f162a0a5c6ea84331bb92c56501807d16292a7e2cb858d14a129f60dd81bd007e008a526c1ff1472046c1ce83a705b20e544c182ad00ea165c0dd81b70b0a06f424f8a4d004529464d784b4949b27dc504807d164928e61d3839513060ab40ff8075000e165c0dd858d0b0a06f46928d15096a2934011803f093e34b451c89af124a34ea526c0070b1a165c03a81ff073a0e9c16c89831a4a345408a82bf096a0e54156896b1286020c4c78a39149a31b469d4a4d822a1cfc9614a398b2e161424f8d2d135e10cc69d4a09945e274c0588a0893ef020403f89ed939227dc05889ec94530a5c6ea4983911601d20ffc075037606f40ff820712fb00f401141ff83fe37bc6988075074e0e541ce82ad00120a5c09282d91ac60afc58a807d266d07fe69889511ac604340ff4951874e0e740de81b9020e253625982da922f06ec0de89690045234638c82ed052e0024445c03d268d07fe6f78d3100ea0e9c0dd8395073a06f416c8d63057e250c011803d055a002414b8a02825b18dc34e87430cba07fc37040a98e82260a03ac075015204b4680888b037a06ec1048023009236640c78dbd25f22932445c075025a391c6808d3b037a06ec054820900460094717888b1bba011c6cc88d1031e36f2468c1bd0376082401180251a76391c4458ddd008e366433e8a9e911710d44be412d8152001c1d383950c6e04b434e874323ba097c15686e30cab48bc8a641ad84c64772096c0070c6e02a42cb83a70b1a0e742c28593025a127c0d6826311a22294935915b05be1f9c2a4929f0caa2b6448b8e4f1c8636cc4458e54922f16342c98549073a1f9c48b8e371c5638fc4458dae922f16342c98549122e34d423e8a3e922f0e742c687e7122e065c6e64917947e11f46a18d1f111714a43eb8a508cab16342c985490b2e161424f8cdb19f233d467390ab19fa344423e8529147112962528e2b086a390a252c439087e389a0d6c395073a0fe20a0cd1f032a34a2096c0070c6e06f40dd80a90412008c2cb83a7072a16341d190ff089a012415688d5096a050456c812d035a129419a888b122e0a5c32a4917836e29f45c18145119b365c0d08d8a911734640cd8d28894b16342c9826311a242242a441ad837a06ec10480230092) (ReplayFast.packedGroup 6 0x23d485790ed238a1af403c8053045a35fc8ae8a7f119908b64c1822c911306e46ea8d8f0c5238dc327867911de43b489f818f24e518c639f8045023a010c0208007111237546c78d5f0c52014403c8809238a43b447a82150cf20c4c328864f1c7638fc3188e3691131cfc08e8043008222240dc889f215e203c47780791236014402986511aa235ec1b591ac91131cfc44488ef0cfd222631386bd21da19fc47a91c500f201446aa89831a9d18c634e87550c7e45ba0a1c11d001a1a6c020800f0a1e18c403c805500a6361c6d48a7f028518c6006869b0086010402280150a1e471447a88890c62471447a8809215e001c6f580b71b0e1cfc34e8667052a246c70186510c7e381c3aa861e8c63471447a8630911337546e886270e7e194c33c469b8a1e003400381bb037a27dc44484710932047449e89df00f2202440390af11c645146ea8deb040e224401180690d35277e0dd81bd009e015401182071ba124f6006850f111204744fb8071041e09cc4ef807900a224f403c49df800e12642388809238a42bc47a91450c6237aa49ec1bb037a013c02a80231aae048c49e488993ee143c00681b7037a03748bf828f0212277c4448859238a01e402a80510246355a4efd17f0212001c0de81b701ba0aac14789f71ba21cfc02a86530caa01e46f18807238a238c47a8891123627ba287c00d00e2001c0db81bd00020094016802b005227dc08e873f13be126406e828f0556374432a850f22fa27be259869a93bf37546c7864314360aac119832b04e904de06e82ab026d260e0a4821492af0a3c06e488d8932389a287c1b7037a38dc2878de28d3706dc0de8d5f1aaa143e24c82ab01b909660ad858d073a145a109c627229d003603a807100de01a400682730252223205bcdf71bfe49446f5400d80e201d403789ef04ea01b4007807f001a10bc0388007016e11044c284431b664b24721850f0d3502de6de89df14710036034806d00de013c05b8d3b1b7a35ac6fb8957001902de007804f00de01b4034815f0b2e163405b84b482bf358c6d98d311bde057c0138093130502de00d80070d3a190c333861f00d201b4037804f0e7e02dc6ab8d511a2a194c0138079100e471447188f5239e19e46bd86250eaa35da05bc06f009e003c0af8809100e42bc40a88e30a023494013809311f237ac0038643001e084c05b8471084a43ca0afc07904b2057a4f7c07500d201bc03f807113de255c5268069084a04a44fa4a4d888237bc15f8d6293df0e7403a8069074e01bc16c807f00e204a44f74a39831e3662514c6372405286e0218a1a83970e9c1ce81cb2536456a3fec7fd2501286e32182ab045d2826007803900e928161ca85850dca1b8c31f84069407049c03a4007800e392a4e5c1670ff10036013825901260034403468fa0f6452a300c3a7072a06dc0de80d701b6010c15740078c02001c69f868f074e0e541578127132118066828601139527de0dd81bd041201bc01149cb8d1e377c01589cb1ade044c0288079101620640de80071a7e27dc02281b7074e0e5415780dd08e24a324fbc68f1bbe38cc31a80370b0a165c24e89cb1ade001c69f8395036e06f44fb81091406341421a805100f2214c404828f215e43b406e86bd042a010427283071b3a0a5473b90b10dd1280e1d38395036e06f401c82af01b927de34780071a7e0e9c1ca89f1855e2642429c635006e214c8a549cb8d1e001c69f83a7072a0abc09189918b2e06dc2c281bd01b60354022849c8d1f001c69f81bb037a081c0218023009e26444f88dfb000e34fc0218597036e16140de806300d201b46828d6f1b82044c4e58e33093a00b406e828f057e249403c8e67100e202c31e866111c6459411c82ed068a1c6470d82690d1d272e0368dc100d235bc0318d05009e26444f88dfb074e0e744e582d9057e2c9422581971cb9272e6b781131b8226444f88dfb000e34fc02189cb1cce065470d82bf11221cfc430886522ca47141768079051e00a43e5832b1b39272e6e08d6f1bf60e9c1ce83a3089a09a416c8e1b06da0afc1a28bc8932326446828601888210d421f86011cce38cc72e8dc123fe272a4c8c063132127c603789909397063c6ce4991800e34fc0b8c043268d001e0b88d6f014a01a4003417182e234140528063000d05c6052817100de01d20b8c0a502e2165c2c284a3088210d47338e330c76239c007800682e3024c08780511bf605c46e0802704b2260e40382bf001905c66fd802700a2180412c8809100e42bc4c188e30a560d040b849838bea194c32c8e671cfa07342268dd71c651806220843f1cce241472e4171837606e40368182801b080493e88e3047a08e4073860102e200324bec2bf143525ee2e981de926b3ffc8a7492d8c4619e248bc985126a389a483c5eb13f523a672781f31bdd229603788a491c341cc4ed410b91c223a4085810f19f123a666d81131a61238666f8d150232358a468c5970b1a12d2446c07f13fd215644682ec8cb733b468482c124991956160927b03e50bc631b865d11d107fe03a81ff00d2337a109c28f070608ca0ffc07500de33b415f839d01c20e9c16c8cdb00fe0e540ff82b31a0a0a6c0948a0283ff07fc07085970b1a084c3a184b4842701d421281ff0c6e198434641ff80ea01bc6768cdb012601fc02791e91a01)) (q (ReplayFast.packedGroup 6 0x357a199c009022a35520e5c0370c6a452a0afc1bb037a25ac0114143836e06f406a80b58daa035a006c00d000e165c2c680b500ea01a40a0c50f096902d605a89f7028201a40a14141828210bc0039241016a27dc0068661074e16341ce82d911a21a743a1850f0e2e129488b85168283050405a89f70a42050c05a89f702be01540288d5682bf0e7405a89f7074e0b6419981bd037614840118207233a050400680072486057c3a181cb1abe37ac71382bf0e8226520e5c207001a001c92180b513ee00b403c8809100e42bc47181cb089a11c496f914f10423a02226c0b513ee00340039243040e072c0168079100e238c3308637036e06f406e828f0d1a214c2108821047a08e432c83410f56379a0e5c1b7037a374422681cb10a514860a0800d000e490c05a89f7036e06f4027806d00d20ccc287933b02be286c155826901ba11c4290802d00f2202440390af11c6240c8a788e90bea08f46ff85f70e821bc2290cdaf032a382a287c6610c6e1d0c212868c82bf0ccc287815f1c4e23a401693448a1f06dc0de8de31c6e00ac4298079051e202406e90af25c1057e0db81bd0e5a057c14780dd08e211340f9910110c111366e88deb00562a0496f415f8caa37444298dea8283001c00685970b1a01d42268069028245cc5284141816a01d403f815f089a013c003800d0c6e01c41d3839d13ee01b403488e705b204a449f8079101222340a083a3073a0db40dc850f1bd636a46ab83fb08fa024c4a289e50a4228aa287c889032a36bc2878d50911b001c13491dd11a122267058d5b0a1f11f44be415f809e27dc03680691b66057c0ca8e0e889b453403a807f016a001c0068071074e0e7422689f700d20b640948a1918da4cea226d14d089a0032202c25f1435100e0de81b905ae019c0834333823a143a12cd14f214e452a0e5c47112ad04de330800f00ea0e9c1ce8137035b12cc16c40b78b1a0e7486e40b5801e01d400680070b2e163433080b7046a02d42288981096a050e0918950816b0154330804300820114012800f000e129405a81431b0a364c08e807910a62024403828f215e238c96f81f308e226bc6d04143808a129402a8043004a001c0a18809100e42bc47181f3035a04740e5910b229e376c730847110a60a3c4d741cb8086001c2fa8635047a378c15c8136835b00249758e42828701e40ce811d1c8504de00a8637072a161434e87430e2e096436f80d10dc102de09b80b7001a003c03a80430082011405280070b1a0e742c2859302861474201811d1c4e364c721833309d6098c0d681cb21ba393c72a87d716bd100e003800d001e01d40528041008602dc09b8143080a18a40ce84028d3705240a389ce8c53164c2c2800f00ea0114020851d000e0e9c0db839d04c606b445282df253e27e40a389c8880b00340078075016e04dc00380a50082010c0a183a70b1a0e742c28d931b2e06846c58263035a229416f85f3253e241a199ce271b26002470792a31c85050e330800f0c6e165c1ca858d073a0e8c88b890508a2260407287e7096a0cd410880e1014603ec0a1811d1b26002472a8db31c1e074e1868349180d050e0dc81b7146e274c4f18a230ba60f7c1d981df108e20ec0a281c0826f00340078075008225fa05bc0b7001a003c03a8041008a10d425284051b250396131926a816f003c03a8041008a02d66c7819d135638aa006c071000e003405a842f2482261405a800d000e10bc9208e2f086a391a05ac0b7028637dc02a800d016a38bc0168007036e06f40e9800f00d2039409b8d6b00f237744048807055642bc47180dd23fa11c480041d3816e00340dd81bd03a63774116c2070086008a0e9c00d028602dc6fb8055016a38bc01680e500f2202487690af0c6a04dc35e8215008205246cc4143816e00340dc89f700823664072819b0286385c0298940828702dc00680b51c5e27dc0218ddd0c6a01046cc806f005a01e440490af21da08b435e4137816a38bc31a802d036e06f4072807910a6202414790af03a60372072c11d1c8d02d600381b7037a011424c80dd22fe0a3c1558ddd016a27dc6fb40b58056042402a80791012201c87688e3229607cc2fa80b51cd502de0068071000e06dc0de80e5016e0094016802b111a04da05bc0e5001a050c05b88cd13ee011471340b7801a050c05b89f7008a01040218e370e4e222205bc0e502861a6c0dd81bd016e43fc0048e4f1bde18a431840b79bd60ccc02a8d5f022201e499d80b68d37013c0378890828703940a1869b009e224603488911bdd1a6e0a180e50d3623366f78055096622466b18111268a224234dc1430c4e0ff4072833326761a6c02880b7113f044403c40b7900e471447188f5123a02da34dcd571c9e18c602a88b4866701c44a88e4f0212193c3938def00aa245a0a1c0e5001a27dc02081431b2618c44fb804300de189c72783330c9e1c9c477892321da08b2318c4b30a1f04446b14143801a27dc02080e51b26003431380e50286202485790ed0d7a01bc4fb80430c4e08b20a1c9f70082010c313889f00f2050c2598333a4a2393a0a1c0511ac50396006850f0d36003c02280410086050c08e873f0c6212cc4448627113e494448d8da10ca2066c7438e1f06be462c15c80e51116226a072d251052a220c741833301c9227e00781b911de) (q (ReplayFast.packedGroup 6 0x28ae1e38a2a94df011420f4a51803a06223adc75b0c3d29360708163241d150e2f085429473102c24e4a37813a0a32515c2af14470c6c1d64a198bca0fcc3f34a0982aa0752502c7110c3d280e3cc861e93f30a1496649f58ba2077a4f7c0e30cb5279638592cc87d70fac1d649e382e617440ee49df8b5e4c6a4e9c945045e00f422f49cf8df21bfc30f49c9843209da4d5c5db0969264e1e38227125b0a0415746fb8df61c0430f48d78082235a444c5d7111115be329892c85c315bc170431787620c5a495c433125523a632288e891a3119c46848218b922082178c64f05e118ce3129348826f18cc09b40a9876a02a24c7c5d1266523fe08688fe930b0ecc8734983878e4a424c0c041246525fe032926c85930154164497d806e4b3a409c05923f904be0d9812e8f6f1edc40947e183661f823efc1b50fbd02560da8094924b0edc492496b8bae43424a8c5d7238d1bc61dd86f091cf16cc90042958872485201ac03505290b0e02482c28997178c47343258c86132a099c32502650cce3228332928b012c95d4943878a4c2a4a0c5c3262d24fe1358f4e927b116c86048d580de23523e5c04b0f9524962d69330923b43cc92082ac82a7054c0ea49178b4e051c1dd81c4920f090c8cf48e9882e17048eb45938b5a164a473c3ef020a07aa468cff9093d233612387012129227638280de912334e469a8598911b060486c452f8a5e0772444c4b50b0217ca429c5d102d60772410c54d210920261f48ff4900f17941f9851690031c0c06f46f18b5e071a32dc16903b1148629084b48c53012444e92c88bef1b743534593815a071a290c0692321143e1f88705214113ae1f98f5e8997010c1558232894b124424a8598889b18fc9a644058246474a099c13320f1100e02a891c8667012491142f18c46498a12cc5b908ce4b120e9c05f2205057e0b5816f15e1050e29e87a8828318fc8f1413786260852027d1ed047900360038597074e06ec2c6839d037a0034027814303fe33f40e98cdf19f209649218cf508620bc467682d9057e04dc0af898f0282008a0afc1d305e2096400381bb037a04dc0af82070665057e006804f028609640ff800724860e740e983a705e20b6466f8ced057e04dc2018425073a0e9c16c815f234e09ba201ccf519fa06ec2c28593037a338c28e84eb13260cce2128022826f165c2c6813709690bc6027800d028633f467c825903fe001c9218cf50862074c66f811513ee10140208ceb19c64a8c3148cf084b3013c006814319fa33e4680843d0e7e074c66f811503fe001c0db81bd04b227dc67682bf124a140467a88610932459406e828f05d9096667e8cf91a0210f439f81ff0b0a164c0078045008233d422f8ce30a3a249440084eb19da31cc49186510c9e3444684870706be462a108c627086e22d20e9c06903a625440e9840302860034684804f19fa07fc0db8cf90e5a27dc01280450082010c67a8ce319d610c42758635259e1af4147889b01b6206423885eb0995074e0068143024607fa0a1c14300c6280a0a1ca09037606f4031900b00c6254403180751412001c28781d3085e45fc24c81bd036e03541478471074e06ec1ce82d90422050c41089430045050e0e9842f000e282403180750a1e45fc2388499037a06dc06a828f0422050c0dd80e508aa38bc71380230e7e251a108c44d01ca0cca0e9ca09025b018c04340e58c6a0962027c04f00c6114c290404f801a001c0db81ff009e10bc228844b19f2340467a873f0c4e03944fb80250082010c6718ceb094a343431f812d03a623bc92886791a12194434e916f0eaa34420e9d0af21da45140e58471051e036a096c007001a013c217844b19ea1144680862701ca27dc01281ff0082338c0218ceb094a343431f806f041233e439f81bb0176031c0968d090c9e494449188ef09ca43b410a83070f0e18643a68a04825b00340ff804f01ca27dc003842f089633d42288d010c4e00940208ce3008633ac2528d0d0c7e33e439f869d22de1d5468886511236248c47790ed130503962258cf508a234043138cf90e7e10bc6768653124a246c66f88ed11c612cc0348ced0ca610bc0dd81b91a1222d4160805b0476108467383410319013e00681ff000e06ec0de80e50212074c680821119d6081c02184050556008c676812d009e342467c872d0cae196a108c00d01ca07fc091800d000e03940e98d0103fe165c2c68cdf042204b425a4211920a339c02b8007248233d401b8635051e03148a589f710a233b447181f305e234220e9c00d03fe001c920898503a503960e9800d03fe001c92080e5130a3402072c1ff0c6e198407281430d19039631b81ff001e0bc40208ce3120a339c2cb858d096a2544072819119e1074e00681ff000e0e541d185f71a0218dc4828ce70de201a4091911712a234444fb80e5080a0104678821119d6338c19a81d28de3165c2c682f1096917de006800703fe33e49208cf50ce21cfc37889f70bee33b4091892519bd1bc6313800f0de223bc92886791a12194448a853d1a2117de00681ff000e27dc2fb480199e207fc1ca83a30082010c671833519d609dc96b46f1a1da42bc31380250082010c35e8ce3130633aa2fbc1430a1e09cc5a44521a3a201d2287c1b7037a0aac06a4259806e0962252c29506262002226ce27022a) (ReplayFast.packedGroup 6 0x21040e04d4f87020fe2688c3df0ba60f8c12183811a9e213449b83f907220e4c1b78d1105b5353e1c083df0ba625ec0ee80e102c6241e483880898bb0f5c4149075069a076411a80e105b1241e1d08906957f2afc6c742d19caa20f204ec2d101392afe6638b6718ba2afa662c6870e9d31765d88e7d23160f941fc83910726241c0f08808957f2d9c8ce8abf176130b6414888704f2132c082816305b208d41a64abf9cfa2afc38a83e507f20e4c68c8c2c957f1c5473e8c5d158a331455f4c5d9cfa3174662837b1a9d33161f2917d07f1317673e83e507f20e4c68c89df100a06bc1dc87b305d2317466282f507b2440c148838ca33f0dec62f4e7d9cfa46765d8918b85c62fda895c2f518bd39f61c08bb10e2a351c6178ac12256277c41c81af07721ecc62f8e7d05ea221c8bfc2791a3145f61c98d18a2ef0bfc1d65173855e010c8b6c63d046135560a28d54a2c318f4158515b82964c228a1c5af130944fe1d985a9029607124f1c3d713c539de14083ef1ced440e1da910313bd442e02592c6a207051487ec83d105a0c5287ac1730ba20d4495a81dca1df351c61750e784f2221a86cd0a3063124be49788051309433e0098019010930b66a38c330fd230b26bdc5af077635ec37850c585660abc02190f696cb2d9459550c1803e005406b50bb98be33243c88cb2a15734a4853d219124928163858a04a113003c0ac4f4f8fca3d3a842c4d90b3142062e983df03b941fe1e5877d0b7609024bdc3df12f535fe0828d7e9ff7238c2178ffa9a5b34b463b506f8e0e434282fcd0f0f86341a649c6b51925206e876881aa01744ac6635001820a4002580c16f02d22c02800c70705b935fe38389ad05b9186630c86130f55351e6bf8d469fff157426b8ff9881643127fac63f0dc13f06105820905b53a060a88e809ebf11b496247e78bba1f9a7a7c3351c9608ba760c7910fb91c4e3df92168e1b1c34389861e9d0f135c2ae85b90816146a0bec6130dc105de0be8177004539de08284cb1cee01ac16c4d479a8e3a0e1df8dc09d030b74992824b004539f666483d918bd2a7e3de8a9e9cef0b7c16c8669246d39ce2dc90fc813b02749504dd5a11a170c9788dd50d3a037a067c5c10792033a735c68b0e99399e2928d7703a9398626b85230a3e15749204e5d89be166272cc8491cab20cc0d34e4f896a11b492f4e4b866a191c19c4e4388da1b9a6f7c467096a1be46f743eb85f20faa71fd075131d365e2e8854f1b2d38ee426838c89e7212441981a2890b155c1ff84f30aee1212030c27104ee018486b4d4797ee351c1718bb09c6f0f5c5e7487790ee122a719c3f907ca07f2717c33707320fe2715c0650305387e02e80849c37480424e8e17808a468a709c5df03d5383e2338ec09c17464400791a29c0f16e424e4e03907a20cc0d24dff8cd61e9a6fdc3d507ba318a55fc7e9157d35ee4218d7a9bef0f6c1ee8b0c9be70f9c66f4def896a1bfc30f86c10c8a12726f5c5910b0614726f3c83907ba41d45404de38aee13da6efc4d50a5f17442974ddda08e06aa6ebc5a91bad376e8c8800f2301350e6bb80391a85375e0a381c486470e8419182ae9bab201c94b80de9ba71b4c6e8d06f07f137263dc83c714560abc2c2832d048124263dc83c70b862504978832f063e24240ea4dc5828e4c526e0c3e307f136f61f383f89b6719a438b4daf8bc2437428b8709140536a61e3877b0db20ca26d3c6d30e8d368605681c29b3b0eec2c94d8b9b1621226b7c3bb20fd351e6b783f51a8d366633182769a8f35bc1f2839b07320f1c0848d4716cd2d7e9738b5f0c3d351e10c8d469b2f13542974d938bba4c326c7c10903f9362e41981a89b0f18e43a74d6f9afe35ba6c2d0751a5135fe1c18b669af724c43e440b5816a0ab26bbc039010935ce406920e9adf0f1c1fc4b6585ce2d926b5c6830c3d359e89d91910565358e02e80851abf00440834d5b89c616626a7cd4f18b9355e46293149aab0eec82f907e86430c841d64d51905220e26a7c7e918c5352e032913a9a8f0cd495590869a87005c06b4d3f80c24a62599c3f1166534ee1408d1893271b3c4c94d1987de346269cc0cd055934d62a790849a6305a41a84d2d8aae32aa504c5bd141134a62e991329a4b034c2e092009a4345dc3b848578bca0fcc42b4d1f87420cf268cc707219d34561e58cfc9a231e3437587dc9a1308641584b338e221c2c5994d058daa0ac244ac0a5038d215e44a8857143133f636886a699eb1b541574cf19582164c64a4ced8bc61c1c08290d099d70e6419a4ce78f7e0a141d64a818ba62a0258fc0d3163d301e1f685e121b920360808c0683bf0f6c0ef415182062032067c151019d27d607183db13e9338e066802299bf178438190dc99b7153c6554cd58b7228e2639c40b0941248e278892298db1a741574c0781fa008a44ac1e3112a019c275485790ae225403581ea97af0e841c983a7162d2e5e1d08393066d2e4e62a816b15d92e0e17e85448ffb1ff401a4b7b8d622e6a5afc46d0a052d3617d802296670f1c840908d05fa187a58fc5c103a9280e3cf8a0296370b6c56c82de932316142cb899109452c5e846926707592c5602191a295b3019c91b4a9f85fa0eb2540c0e303bd192e0b981d8881f103c3bf864a94ff183c30587aa94fb0eb484682850c3d)))) (q (q (ReplayFast.packedGroup 6 0xa5c7a04f31822e3cc299dc11b1d294c269848a34a67318ec20e5337828e069a99ac3e107c6028a999c5a30b3e167455353319d22046c765532587b62f52191c3c706454c5e749930d9dc2120c768530b87964c841204d5b868e2d0217dc2fb1ab54b4630792d09ab70e9417e8d5aa5bf081c96f5309896e28fa10fc21f00994bee20d80150c3d38fe71f88d8a5f3031c011414f85f6053a97bc6110c361b9a979c60b26691dfe3bf8336a5d716842d1859f155d1d863bb8760a0cb004400781068a1314248324a7d878e29f2971c5a10b46167455b52e184321b9a96fc20904dd42f61e390bca5af190420b4a6f8c8229ba044c063007a0222511c84503b90c9e1938a22a37b1eec17c91bca5ab15645a552cf8c9e19e2963c3a107260cf268fc63d0c72461415882af0082347a95dc5550ab231d294bc3c9036e2d368468b4d0759463608881151db9402e30a860b0f01349636a8d249c6f155457f4c638b42167c2ce8c8e97f715442aa8ca894a3005c52842c787b606c41634b6588ce032c8884b0d896a166426c870c90fb0f6c42947ad92821eb497841d983b22d9a2b5c5bb2262101a0ecc1d90e2a2d940f881f70ad630bc1f3837907f20f145fd919e8ad730bc5b281f103b217841f385170e2a318c2b583c5161221f41ed8e3690fb2b043c68c5f05ea34c44148b0c8ad71e34584900b158631845fc83d51a6221f4440856b109a44ca805cbf716122b041ed878d0b5e317c43ec87d1a61318e38a91a7078a2fee5848bf7198e0f6c0748ac10b5e261441c907510a632ca0eccc2f199207645b281f706f22fec80583c518c60bd49638d2898c707c45844bfb8702317a586c83910e64aea0ecd29716ca402c61783c507f20f8c1e981f103ee33049678ac5161a2fec631837b05ea05a41728bb50bee32642d68985107241d4414918d03b14b3e0f881f71612317c17a83c51a520dec963c847107621d456092bb876605144c283190b361d8c20352b5907241d489942c7a0ea20a444381d9058e0d3294bd1a7078a402a73fc24301f60b625b2c00b14a91f3e17a922e86a70eb41a982d880171f3c005871516c9353e1e18d4e80171f3c1f3800b1cfd2e4e5808b92a46f170c0ad400ba52e002c1e191a70f9e0f9c1fc83830f1a1c546178b0917ee317c1ed923713dd4aae1eb9236a5430f9c73f529f8c8e1e0a94dc38107060ada6afc05d1abe021a3c4c6470f114a663218232a52f07b40054d39843634e26eac3f3036e1eec1e88dd4a5233a4c79e819d1e1d4a0600e8019020d1d6e3ad8598a4f730742a78c268ebb1d7415b50f585ea0f5c87a5273835e06c45324b1f879a2c7a62ec16918b9054e2de83cd019a054a936c06b21a9499e0ea881105593b061ec8ec08f9f1f3c5b34a8187ba2a02558c145156149961ec85d302d213ce27981dc985b0fbc61652638302132a48cc201123208ea84bd0971985497e26e8598a49b16f4962524b8bbe06dc6b981c909be04f41d28598a2a719ac8a9524382924c5291bc84910fe34c2919c3d707be318a917c27b07621f8a698c2f506f634c2661c3b50f91324e305864300c11f3e805800b25e225041e887b919261b1c3e7863f036e0f8c140908d075a1d6430f82470e1a4252649ccc105d22ec25d7c37b06312dee5bd8c9717661acc6614b7b975e1abc5bd4baf99262eba8f6c21b23d9488e1e783ac9ad71a1c6b552178c861b7a4dbc3b3136e44fa4fad21913e9485636386d91405363e23485988017002c38a8d8ea3fb0dec1a847cf8f9e2fda43ec87d107626126c7c00b1b1e47f45fb430b87aa0c2a8fec2e723f915c60a283b3035e43f418a85710fe547fe8518984a1fb0ecc0a290fd130947f64008cc0a3e301040ab51ed81a20ab28adc3b3227e428c8ad51e98ebe137c15b400b9992002c5b350ef8da6431419447f78afa1fda842c4e10a8933c63de830307592afe00e801301ad05b600e80d6801704240fe8ac11a8e30bc6a38abf02da47a400583b319e22afc0b691e9078206e41f182810f720eb487782f31072467c1d981af07c61ed462f83d91859002e1e081b907c60a043dc83ad211a42440058759210a1e1a8f4c2811a32402a842c5b90372178c082846723121c343de9084a2570dec18a50ef850204144044ec18b9e3b020b6c16d1b1d2ac60a48ab08bef0f3c2fb4e7d8ece48ea4ddc207041209c23b5c3e5070a0fe20b6cb6721de2b0455f876b02da467c5fb83c107661f3c36993050652166c3b18145130a20f4416912b063126de0a590d88f9f0b9c660478f84360344158416d9a8e05b4617476b957e18261e091a684ff00e406b427d8c161c5a0b6cac1157e0f048d383e507f20de480583b3035e39f41f28abf078204246638bf718be33244dd89b70f6616bc17a8145130a20e441e8829110e20b413c827d04fe0c6418a876b0ece083c15782ad0daa0aec1a6834f02c605b40b3878f241e18248c080250f9d478e3688304957f2afc5d851d382d6069a8cec68b0e9d32de2e88cb69aff1d543d34abf821207f455f919d23a60d761e28dc123c6132c800835d1afd478e1e28dc10e0e40048ebc2630e99474e1748cc0a393428c0e051ad878a101a8d3c3e11a9d462e330861e9c3716fc36884671c3545f61e283f8a2071d5498f87a68fe720b43f94e7d9bf62f3c1ec8bfa9cab) (q (ReplayFast.packedGroup 6 0x207447180e71c3237e40e98dbf01f249c42298e7106de4e749ba40f981ce09ac40e88e304ce386412e8df903a636fc3de87bb046e35b415f8059102608e48bc864d068203e4738423784d6097413380e7273620744718e191bf21efc1d485950756162c1cf8583040e12cc16d8e6d0cae0b0411d8237068e454c73842379cda38c472d85830b22190c3238e691cde146c27487210e922faa0e9c05b068a07cc11c80f190c639b2073c81d11c6099c12e891b11de42bc07380f10ca614040e9823700b6420c0f98d5d0966388211bcdad1aa636ec11b8dcf0f7e16541d5858b0b06081c33591531232190c3238db11b86372c3158db483a7140432981d31b5a354c9388dcf046f0d1c11d82c10966371a0e9c6532106473c9388e2481e3039c12e8dab04ce37a41d2839f06da207491a803d0752074c33586671c120b6c700834901e2018c2298bc9058a49bc6ac41d3846e018c3df87bd040e187c3238e0503a638241a487530f2a149c294842d08a637d211bc6511c12074e93880f1833237d2073c25d123623bc85780e70c9a194c9cf40e7903a238c3de87bb046e039c280823d0a560ae41a080f10cd603e62a387ae81e30d0413380f105de3572078c81d11c645e41778d7c81cf09741338237103a246c47790af24fa00f41cf83a5040e285c1b7939f0cce039c6c480f11bda113c33385950b1603e425a40f1923e37d444b936a81cf199c700805f03a6434c995842703ae0244043810901e2356416280e6a73f0e941cf825d04ce285c1b7803d0f7e1ef42c18591040e246430f8ded0c8e088470280351b12074c098853f23bd285e3df85950756162c2c182070cd649c48a989191bea190c3238ded1be237f43158e04846f097440e891b11de42bc47187bf0b2a1ef41d5858b0b061eec1038001046e19ac9388547039a454c48c87af0106191c1a08a171bea37b48f08e04942f140411d82b9113235a46b091e11af108de1d2839f04ba099c1b783a9046e253625982db05df04944514237929a0974133881d123623c48b288e3046e0bbc2808d7d068e3572177cd591be21cfc08a82ee846f08dc9cf494d874a0e7c12e826706de207447187bf07521ef4103894d05b2285c9cf8501058235d433389190c3e3584321909f1ae211ec6b2539f8f7e1ef41038d59058a380433389190c3e37b4321909f1bfa11ec6f84a1784762f246ac80831be2045450b494d874a0e7c12e826706de0ea49d0894d273e2f229d0c2b9074a0e7c12e826706de31149cfc083114503e621480f8912f114c29f80f8903b23b444b825d1236207248cc7bf0f7a081c324861e8c5718ac274847b08012076135825d04ce1efc2ca83ab0b16160c103939b1c622074738915324e2188432186471cb639a473784e9080211ec724481d84d60974133939b1c620fec6fc8e190f7e1ef41cf83a5040e1e3432c834706de4e7430f86210c86191c7348e6f006a1d4c6cd89191cda2074431c2bf096635b240ecdf9068e1964031823b10c620743ca8527122a074c2298dbf0332396a48cc2c10d3224629cecdf9068e0ea41cf866705b639b41608bc9084e114c5e68e5b0a52067c6df81d31b354e6e6fc8e190f7e0ea42ca87bd0756162c1cf8583074a081c324844f22a6187c738836f0cce0d1c16d8e6d05822f2248dc7bf0f7a081c47b86490c3e199c9cb48f78f7e1ef410388f70c3e1934333891b223a38e247bc6430c8e4e643298dfd1c0a1ccc47b5399915e449c73c491b8e7a246a9cbd11d1cf639429cacdf50a0235a249ac6270c4a38f2268c47b0c5a24d426853938532452a027c059057e013a83bc2991e4929063229076947b290452d86b51479290635986b114814e4632e866904e519ee329867a809f194c027538f828e0b446eb4b338f762cca9c6c3e70a2d4e2e0b4913306f63962489c4671225085e31a8216a713015403c5387832a3f6a814c00920523e561898f94974b2e9435a8c8a8b0f161c2f94a33a70e28cc25b8a3ca70f131425f8c6e9c5f0efc7174217842e1022517c4c3099228ba844c019211137461e08dd0a70b0e6c1fc4b758fda2dd29c1c1c3270342a42f6532f878a0ca2903c59d0b92481c98a50778b62156c83b5099a65e1b7c3df9098a6ff35bc90c81dca6fb261490c8852a6f70f1467e50a18b46276a6d0c3f12141240636292cc80cf019c48049e58b5a3682325c3d70c9504de14489e4806700cc09b532d87664cb2842c30321094de61d3800d0d520e541595377805600227e1c64f1f854c0e036930299e306ec6784b45a2662d129bac53f26d13ba676984331dd14dce1db81c6a6e30e3c1b853478c764d1a583c5cb0b9a1724583536f80d6466a0efc0e303bd4db6088810d022a3a4a9b5c58b0b2a12d2745c11d02363a2a9b4c06d08594d9e00b800f01a94d96337861ea6bb15646424ea3a6ba3a8c08b8f02a6c726ac2164a6f893229ba8c6d18d26c204747514b5f8c3e0a145af5361a31a3d9a9afc60b08594d7608681111d294d6e1e58240a6b33edc14d8f10a6af01544615355803a004c06c5353826a05629a2c207268928262e1824087930f2450453518ab228d20a7c4db029d1d8603b81a885fb0bf43b0534f887640ba1f5c1b907d54d2e369907ea68f011420e534584160aba9a1c6430dcd4d0683684a0a67f1aa4006533d8532) (ReplayFast.packedGroup 6 0x6546d8854701cd03e62fa802d08f6453c44d8819023a1332077c09504be01f43df85950f7a160c1038d030cde246430f8cf70c42190c323821d0442341c68787330cfe23bc47e90af19f6127423d840101de417c35b40ef8f72327c3b686ad170902ce2a080b281cf1ef43dd866d06d61eba059c7bd0f7619b43d2409580fa039c07c809519de02cc6f6843b01de37d43488e05036a382431988ef11ea42bc8e281b309ca050a0dac7bd0f7607ca077c43b0f7e16541d5858b0b06081c0da8e0922a6190c3238dfd1c0a1ccc0778294836b10ec313802d0f7a1ee43289349123e23bc6c490af065606cc8f084e50f1238120a1c02d006a3624023832b011e05740988dab00a6072403c81171a4d02ce03e809519de039c07c8df1012324643338e010e4e162c10386490b061efc2ca83ab22a63824220811d012237d4348844b1c0a43cc3198471220223c2048c11d088224643338e01009644744778815032e06746d58d89026201b4195815721fe1f2c0df81c901220a3c69380270165025603e80f90ca60254073821311da238c2808ce1036a23bc3488d0f0c4a050c67f82bb087a33ea15dcd0f06820bdc689875319fe42bc10087bf0f7a160c3dc8591040e0aec48c861f19ee146c32183fb09d2341c91d8caf0d56100215dc34105ee344c1d4839f0cce0b6c68582bb0582109c5ee42f78f7a1eec6ff414381f201f404a80e70ca6084c47688e30a0233840da81431a26473c674853f09660aee1d4839f0f760b6c68582c118061e445f941b584760b040da414382860d041b0833f19d1050e3dd81428427025403e80e701f2194c10986770c4a1a4468742138e7e33ea0f9c66b025714f43d24095812a238c4768865238a217c85780f90ca6039c3de87b9025625340d3c919034e074c2208e7a82571a4409541b38c4e10ec8d441a7834e110418841a78cce46bc728412b926a04ac220843b1c5104ae329867902561cfc714412b8ca619e402a802d042601e426088b5022204aa04ac05501f2025422081678a0207cc095ce510966359204ac0e70f7a1ee44a6805501f207cc280812b012a3a142598d788257015407c812b03e6140471c812f8966358204ac05501ce03e40958a1711ea471490888ef215e23f4479893508060aec28086530a560f5410083790f620fec0168213235200d427784e723c24e240d9811d05ce0b8c04a923b05ee1d4c3b287690d7204bc23287f902ce1f84253412f8fbe122c1c688b1077a210c0e1409581ce03e40958a1711ea47140169389023a23bc85791e100aa24d48d484e709de00d410983fb2422243c20182bb03e61404329852b04020de430184630f6e1f7c35486ab11021dbc17a8351239e069c4178095025e1fe21a8c20f01f2100c07382bb06f2194c02a852b07aa23d48e2802d27120bd42b882e31a620d440b1816f075216541cb839f0b061ee41038bbd159a2c4465d821b24960aca3efc8350fbe272c0d347b788c621dc3db4a17926a19ea348c7bd0f722532095c05501f2194c07381f30256394439f811d0d220cb41958e851b46189401486058cf218149c4469180aa07cc32487bf0b2a0eac2c58583040e1a448a98e888d2301540f985011aea1ef43dc91cf1b8e01a450b8d452422471447a86330d21285e02a8325012e39d487f856f026223d46d191c5005201e24a6c32d253d1a4694f8e8481f3039c134807d1a0637e402a8e49023a253407c865705821a424a6c0e704d237e472487bf07521ef41cf8583040e0b646b6936b057e199c48c861f1c62190c73491c108f62f9a48dc4351c91225e390865490c7063c6cd4861851e246402a86671cda218469e82ab1cd23924390811d0ca9218648c86671cda0a3c02a81170caa1cb4724481d8336366a3e9c2070c7a1e063df87bd231506d62598d0a836706cc0da8cd704021f4a1a2c4411c510c7601380291a390bbe8e6922c8587198413a425d8906453a11ec50d0f0108de0ca8db48257199c48c40f1886633ea073c07d04ea1984103807d04ea18f43df87bd0c3d01f63de839f0f760e9412e8267046e0db46ff823701ce10bc01e858b0b22018c03e8549122a49bc9b5407d846e03c4073826704ba018c217803d075216541d28591040e47440438109024a43a4011812b027a08e411e8e411bda34bc6b0865100f908f61fd84331b6a37c47088d331aca016c18e82010062024c6ec42398c920b0a11bc0e7085e099c12e839f074a017c0e6836f046e14fc44b891526d508de07380f1046e08e471684331c8908e621b843d1c5108de12e826701ce10bc0e680f11232193433382371bea38547328e63068e1c9c160823b10c2238c92788ed1f8508de12e89190cce039c2178267039a03c421e83a9073e0b6c1d2836f1cae37c47088e51068e0b045e941d38c4a394a078c26b04ba37e4073826703a603c4031842f007a49bc6fc8e191b7e0d141d2839f06da0ea416c936b0f7e1ef42c182070cce246430f8e491c62190c8e08e6908f62f2a0e9c06304d609746fc80e7085e00f40e98861236208dc11c8d6d00b2021c0848127250e34f211cc25d04ce039c21781cd074a0e7c1b783a9129908de135825d1bf203c616080f083a709ac12e8df904ce3864073842f039a39c41a38659102608ec6b682c101f312cc73640e784ce0974135839f074a))) (q (ReplayFast.packedGroup 6 0x22943838c8a840b001423d87310d5203bc059807d0f7e1ef42c18591040e0814333861f0c8e08ac702823b1bea146c274874f191508ee70280630b06164422992771b12148c801422b8ca611ec3988623168e19e422988ef11da23c485788e3103212cc9ca862b099a04546bc422980c6022a109c6a9000a03bc03e8d0319ee1cc423d874f169d0806002820119ee11ec38f86eb0d5203bc03e82058e922d3a100c0050e3e1bac35480ef016601f401e82010e92081423d8b4e840b188c031871f0dd60ea41cf820525520b7c6b088a5009e37b2102c6a907520e5c1598d2f08fe0a6c5ce4201800a1c7c3548e3108f638c437580ef0166160c2c8874918de114c72d82010c8e39bc28d820389d2322a100c0b301de31bc375807d073e081c0a189d31bf242541608be4836b0cac115412b85720b044528cee81f345a49c44035822e01549524031836a01ca002c0b300fa1efc1d485950f7a0eac2c5839f0b061ee43dd820701de38a43e98e490806001472686430dbe4b9c0a191530c9a199c6f882db1cae3944160925116622c94476842711c62ca43c8823a800b100c1478e290fa6392431383fb016601f43df85950756162c2c182070d520bbc72980051ca21a6438d864f05e223bc47688fd0d721d244b787f50ea61d9c72b8b39044e454a002c7d31c921ccc20182070f7a1efc333861f0452089c3e98e49006238441778e53051e38a4059807d0cfe23bc47690af006a365400286530ca237c472b88a500de08fc15c8db522ce0654084852519f500167298e29215e00d46ca8e490c4e0fec2c187b90b2203e40958e450a364784274800508022d7459a86ab1cf903e67088e491ca638a431383fb0f72395c3a980f9135a37c410088a9068e1fd484f86ab168503e61cf83a506de0dc4037821280631f4c72482ef1ca6100c1478e290c4e3364059807d0f6200c46f889ad00de19f41a0835f1b6a395c3a9865101f239440b08d650e66015c33a88ed11ea48d48e287950a4e14a448a8e4508a633ec016889e81f319443a9862707f61a6438d82f10f2623bc47687db0fb223f4857923b246a03e435c8203000a08143ca847709021f1c46986bc80630bbc7298e2901de0d443e98e490c4e02cc12b88ef215e00c46998733009e10146b242578ca6095a1a8c7d31c92194c31380b31b2a0d4401a42ef8fa6392471480b300fa1efc2ca87bd0756162c2c182070c8e20440a191530c3e365432686671ca21c6c3488e571be2189c1cf83a51c220dbc1a382ef167a247c67d84531c89100e71487d31c92189c07780b300fa1ee410384031a6611947268483006242bc47784631ca6191c0a18b53163237c4358856e88cb1efc3dc934288c738a43138483006242bc47787c308c606d472b865104ad118e3b18e290b061ee42c88e450a3613a4647440380fa010c11786471ca6286c72687b90f862dc2095c7bd0f7604aa1dec627006a1ff485785ff24710d4685788ef04ad0d163df87b9242d0cfe72f8a1b11210c4603e87bf0f7a1ee41038a1b0c8634f430f86810dbd0bde2b08b6684bb01f473c8a1b1a9100c6018825c852b495c6a042379b3e286c68e42238f7a1eec336835f0f4d074e02391ba81df01f42ca8583093e286c24e40b3885e02cc07880ee83670b0459640f180fa46e2059c0b30fa603c471881678fa6081c32481431bf201f4430894481e302cc220844301e2081c71486491232050c3338df11ca2246432691af00aa23b4471816681f31a6438d86ba81e302cc21787bf0b2a0eac2c58583040e18840a191531be238a403e839f074a442c83681d3065a14341b78e151ab63992077c0b30fa610bc03e8d0319ee251487980ef0c4619cc68386d516d503be10380b319ee192448c86671a16162c2c187bf0b2a0eac8a98d130fa6340c67d842f20da139448c864d00fa442c183843d0e4a33fc2868d0f0ea61dc44878892812b342c67783a9073e0b6c04a40b3816610cc21d842f00fa46e467d40b380fa1f4c48d8d03085e46e204ac2c1164501f603e809504be02cc337891901de03c448d8d0281e310ec07840ef99ee0d1471840b3840e02540a182210446191c321806f036603e405980ef04b6097c14a82371c210a567248e531c9a084c3998d950cfe426c01a41b381f202cc71440f9812a081c0d940b3812a081c0598647028502ce077809504b6097c10380b301f219bc0a189190c42088c110829505ee1cc433c88ef215e07cc70681951b610bde7188dbf023a00b423d805316f90aee398867911de42bc0f98d91031e36c214ac06f04260a5470c8e0d1c4636343988922852b047439c8295116e23d4457881c852b133423d819b1b21084e2c185910262008c8ef83a90b2a14fc8cd878b01fa44f20f9c02d23a903e604a820701f206ce324814281f303e405980ef012a096c0f986430446088470e8e351cf24e6447790af036600d40ca84e51b3e465c6e141f3812a081c0a1c7bf0f7a4d9207cc09504be1efc3de82071cd219bc0f940b381de025412d825f0f7e1ef4103864d123203e405981f31cd102ce04a825f04b603bc3268919040e03e40a180e70f7e1ef432880b303e7190c30f40b39c3a01cc73c867f11de42bc14a81951cbe02cc6e141438e7e025412f87bd1cd21cb4321934d1cd903e639c80f901cf383471886511c82) (q (ReplayFast.packedGroup 6 0xf841b64205828e4e0a101c5b524c10806135823083e70f8c8ac41b58c5e4e4a0d9c5b5034f17542f94167903603aa0a1c2971e9104be01b8216825720f445f84f481f30d6490640f18d3a1a8416f40ef8c16184c37140e7902617f435d40b3829205145394095966a051c536407d8d3a09f436f40278b6a46b2002c04b000227dc48840018002192400280271c8a0254708807d09ca45540d08cfa80fb001403e87d31c9101f600280951c22009c722807d016620440cf8d948167001400089190c9a02cc7299127000a000448c807d22160c1c729862511de243c3b887530cd6395a04ac027000a391403e8001221619242c18591065a074c729851f1b2a13b45ad40918fd62dc2044cc850fd6320a027c72f11c9009e002804f004e394a027c0010c921ef43dc823c804f009c000807d22160e5c1d2876304720ce2013c00500fa0004885832d1ca6013c48c80270cda395c31287530f7e1ef4324916f1ca2198c3268307128a02cc3dd87230fae19d4477890f0ee21394184929d16dd013e0008919004e198c0274027800a000448c807d128a009c724865d08ae43cc9228694804f009c002807d0002395c885832d1ca61d4c6f883070166189433d88ef121e1dc4272844b20d9013e0028e4880532dbc3f58b6c804f00043358918800b0014000844f01e10016000804f02ce081c00086490286013c01480910002246439f807d2216013c1038649028604742c585830f7e16541d5915300520cb4002864d016601540138079238a23d40d3404f80fa00040028945051e24640598d0714361f4c3338cdd1a061cfc685811b0256459a014c0011232192403e87bf0b2a0eac2c5839f0b060e94103802919e6050c8a9866719de0dbc6898347012900a60008167023a000448c807d128a0a3c05986670e7e4e5c5bb88f0804f19c40008649016601f40148027143601cc6cf88c303a63872013c0010c9202cc03e8027063a074c027400580022464324807d040e1aa400287d30112340c39883a9073e050c3338cef0e92342c16d81b2811301f400089450d520ea41cb82b300fa00044a2844f0112032c879408b8ac217ca01ac4bf1935001635480350009013e69e8d271a9a4d5c6954035800224643e986670e910016000800502cd00c602a8896800b000448c8731084602cc03e8b488003081c01a81430c4200c43e98001000a02cc0278e31005a11ec8a7811d0e72472a027c07d0062000400280ef01661ee43dd804f08f600b4398811d16aa2d4c3f584d0809f00140188731040e00d40a1862100fa229415c87d3000202cc08e804f01ce19e447891652409013e0028001023a00c43988207006a050c310807d114a0ae44d680b30cfa0d7c720865122ce0aec14781b4806b00c43e98001000a02cc01a87310c46022c6f6804f00aa358445a84b31c71022e0028031016600043e9803503e642bc47788f6806b38c46fc802d0c5a11ec08e80f9229d00c63e98001000a02cc0188e351cd200b431380351bfa194c08e873f0c0900d601880351cea000471a802d0fa639a400280b300fa22940b082b91ae2047439f805100f2222c405403580621f4c7348001000a01f41d4839f0dd61c9401a8dfd114a1d2416f811d01f627f201ac0311c6a1f4c7348627000202cc318403180621f4c000800501de02cc03e87bd040e286c321834508ca4b9c0a18667006a11f469e8d451a4e189c3184035840e190c0a187d3000202cc71882131bda0154456403181de01f41d4839f040e00c471a82130c861bac0a182db040237b2018c08b0fa6000407780b30f7a081c01680311cd2190c1a2846525ce0c440a1864d0cce37e473682c1006900c6000802d00e21f4c002808b08be03bc0598627228a42bc4778031068a08a438c92ce8063189c05980310cf637f2018c0b3040e050c3238e790c6600c2045c0ef016601f45a340018fa60014077807d025e080c0008d0719ee286c1a2822919ba1c64327892a8003018c00082130452022c6a0807d24ad022e0008213011608a472f82070f7a1efc73a86670c3e191c73c84e9040a189c00280ef08fa23e485788ef0e7e02cc33a8653045637f2114c00501de01f43df87bd040e286c32183450c3e1c64326866712563512109c7bf0f7a081c71a8e390c860846333861e8003001407780b300fa081c39280011c6a286c32184651a5e050c1478ded02360b048b340018c9e001439280b300fa189c045867511de42bc47c82111106000412e8811046d084603e85950b16160c2c8833e800302cc32780050e4a189c33a88ef215e23e4031807d040e478400082951436190c0a182111a4d081603e85830b2237ac408851a8117018c01e807d0115080e097800501de01f43df83a90f7a0e7c1038e691c62286c3218d3d0286187c23e8df90cce39b416d820185822c9a097c0b300fa0804109803d00c604bc7188085024a35b409388ff1a7904be1018e39000a02cc1028ded0e62188c027812e840b0014031807d114a058415c8d61022a001439880b300fa459c14d92571a5d080e01e807d0452081c10281430c8e018c059807d04063a140b08d7911fe495c6a44203840e08140a186470b22160c28d800508f61cc435480ef04761d241018e628477018c059807d0b2a162c2c1859102c208ac2748d6911fe495c448422b80fa) (ReplayFast.packedGroup 6 0xf8c4c6837b05ea0ec41e98875062e1f8a14ac08307c20a544d383d313421ed40d882f5245e261a14ac083108e0f8469489a6834f008400a81570c22082430e8207003e0afc7c4900f0ed21e0c9bd80dd1fe60a5c795418d9b0a20e20b9c98702e6020c1f383e107c60f941e989a1138a259c4d3899707621ed40d882f504f648bc443884710722a044a481f712be249417289b126f626f20b9c083130e069c97b89c3034e0f9c1f083e307ca259c0d889a70f66021430e86170f4e1d8c1e98209003600844d089c5132e0bd49178847093a26e414a818d136a05cc3c8864b057e3f2214ac5b9073e0e7426b851b0baa12920d3c3e707c21894042839f073a069c4e187df052a26e23efc95111ce47042eb87b189fa48fa14ac3e70939069e31281a7010a1d8c30d86170c22187497d82951372146c4e1861d0c2e1e9c4d886b500e627144d387911369189604285b10c0b26e414ac49d1385069e0428763034e102c51c84a10b1e148c0e48294834f021430e86170f4e270c4d886b500e627144d38791136a15743f581a7137103562b092608107035404187bb0c0a12744dc460581061ee44e1449d8fd6271206ac987093a020c00a801f0f6207ec0fc80d50c0a1aa43ef89491342081c4af80ab1af6189469147df8f72268c4a589610156051468e4753872e0fe224ec083072e0fec4b84237870626ea041c0150416006c106801f01060f143b783ad001a01d435486a701b9020e4c382370106082c00d820d075a06dc3ef807481070f0c1df823701061f7c308861d040e1e0c3a9829b09391f7e00a801f024e035224ec2991e5108de11b80830c22082c30e820d075a0fe44b883830f0612743a9c7c31385127601081b7002a055c1038da51bca0a643b44085810a270a14ac015004216e4205849d0b1e0a52042c7531341020e006908d010a020a3b2c73d25851d4e3b689b2810708dc4b883c3077e184430e83f70f06020a370c5af125e1f22041c95f138626ec4d086e1010626e2370c61b0c22005400d82070f6207ec043868b028a1b843a940839376252430b861101061a343f58cdf13891d4e7cc8fbf061e3e1211bc209040e1d4c4b84085801a42341e183bf075e00540108207003e042406a8157010a1d944a9896d12e625a437885af028a210c49883f7046d02160428209040e1d4e1fb826e810b042400a801b010a1d4c1fb89ba8ea70f0c1df875304da005400f810901aa186c308801b0042081c0438157085e1a2c22e845b0dc23cec7938f331e924a8c78a47db841608341e09345267e0eb236ec6dd079e4d123ecc3e5078a42323ebc61b0c22082c10390c10dbe0ad205ac3c1002a082c103801f016a4d123e9c14512b51f1e4b0895d0fd2258a3dbcf8f1f2213a47c547b1802a00840fc81568f5f251c07189948f2b1e44398479385ea456a3c5c5b1034d1e260a3814912b11dc600a801f01aa17dc860476f836e1ee41e8908c8ed325e40a289548bb317649874767871e0db23b2c9690156254a3a9c95f0156261a398c2f523f9140e35f873121ba15f42c490b10726140a398c38f073642c42c085028bfb1e742fe45f587d20a0416f81b7079a0eb417f83010bea02fc6714725a6da3a2c75081171e011c7e05780ad15091c6e51e8a0b141e1abc50946bd9a8e28c200bc017001e035a35dc2d11add1ae62e685a30ab20cfa2bbc5ad028e070c1ff883f107a21c445f8487890e15dc27a428985122402242c5a509091ade33a85168d5b1e743cb861e8d5717340ef45f5850217d234cc281218e17d616c908b0bea0ab2348c281017e03fc97f468f8bb24e3233ec71517a119ee72c81dc8cf30f2c203425d8b52052c12e452b82d6365a154c70f0e12187a02ac02b00aa1a3c29542a385460aa41d646758cca44bc85842118d3a0842339c5cd144617b2336c7ab237a1e92177c3bf05dd19ae01f8063089e10b48aa8259083507a603581e906ce434a100c03d0401194e02091628c9f00fc20c46338ca2193c7444251a4fe0dc41284631826223222c1c7bd0b061ee42c887830dd2191428e462da5be35aa315c7bf0f7218dc36f423d8f7a1ee4322823c8c4b0c4c68e44cd899a3932302c0010c4a18146f0462585320a5c6a046238072018c88f46058536348a301c03b2291146e26b855b0a3517fe0ea851d0a3e011432284930835070e0a381c28bfb0f9c3f340c387420e4c19a40b9817a4be2059c0c30171025605980948beb190c9a6417182e201d22b8c0132355139e1f084e68adf0dfc887452987ce45f2277c3e3212913b61db8dd689cf0dfc95844d187be214a266c00105320022253c3970752000415642e189aa051c17087fe89033c1423e8f7684530efc1144477815a08162aa820488cb172c19f437d8c4e00dc1be4463824601d2201d0eb0a2d100600083a9072e0aba1fdc38307f1066e0cd8f7a86bf168c19f4359946612f451743518aaa17b48548dd6868b05249c5433f8bda42a4996432b908a17b218ec3db26f90c560b7938e862302949b942f187ea0eb2177cceb07f10aee36892f0852b055c291427d879e1b4c194425da27e231427b425782d20dec7ac40c981920f2211fc5bb04771b4c98242398fe60c5211bcf0b1e0e0c3c14c87c884631b4c496422b87a20752114c37f2511085e1df82f906fe0ce2109c2f906fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34c476466d953e19b24a3c7eb197924d6614932d157515be2b78cbe925f4864996490f925e293c487800a925f243c495ccbb12471fbc65c491f82d219ca487c90f1be632f248dc70709dd24665408d291799244610c908703920bba487c56f196524360b48c588adf1fac65d44e789ce4dbc2b7422d846e08b2484c5c30475240695a892491ff4aac89948f9829a3fe247bc5e1118523d638487c691e70f142b548ef8d964cba476c467226d23a626e8b828a071bdc28148e5943212cc27548c98bbe082c0f5455d8b7a135c2ae477d836e4b14215846f02e50f26124808482ab135c2de88c90efa41fc0aa83c92482148a440c1250b86398444048d38b861eba2fec6fd0bf923262e184d70efa05542aec55d0a3d23162e188b0918716ec3c548b78bca1f5a45ac5e10fad22c62f0878a915f10ac04348a792820f444744837906e229a454c419082e003c9af4865807e04b2208c411264d207e2da85f28adb23146eb44fb877e45d227cc4f90ada13ea02ac34b00a920566a38a56845b0a041c882ff055e08b4845480d8b7a05cc2914731930a354439847fd80d2233a3f0cc2f19561db466347db8c72197c3aa8361102a207c3c38d7f0b761eba0b6c04102da05623ecc6d521491f5e1f383c50b7e1ada35ec6bd181d1a6634c8c7b0fde321a34cc7ed0fd231e210ac3131a42085200ac0150d311f4600a88648d6f005435b478b802a1e2a3d7c0150f5d1f1e00a87d8851300541444783802a1f6a108c01504210aa600a82a88d5b00543564675802a19d22fac0150be902ce00a80b28173005405c4781802a1e021d1c01507451dc600a930a8eb700543ad456b802a15aa386c015246d1bee00a8b0c8d8300548a946bb802a48520bbc01502ed192e00a870c8c3f0054502461d802a37ba308c0150ff9181600a89ce8a1700546b9449b802a1f820a8c01502a1117600a880c84af00545014237802a4b9a106c0150df5082e00a932a841300549914207802a1b020d3c015264105ce00a90ca8177005405d415b802a44c2072c0150fa102d600a815a810b005430f4023802a008a041c2a3045d016e02d9212803748a4203401592e2020c14788af07824d14042801b03f61dc405a87d7046e11c424d8499085e03940d383f90b160e0c2f98561002903964b8808307824d144578085003607ec3b880b50fae126c11b86a9001a1aec3e381f5014a469c104820707c60fd412b827104de192c22e86f10be620e42e390751151006e4b8808307824d14354800d0d7622bc104820b041a081c00d8605024e0cd41fa826e810b020c1e093450d52003435d81f703f2006e00d86048043142c2b240158c2218743c180150042055c1038173010a3e1c0728fa6915f082c1039259010522b61e58786805f024c01748a992ce44cc4d3408b8b62022a00dc01b1291227e3a6869d0e9d226e13a803d04e1225e1b383630759224e17f9306912318f433084550d252076037881c90ab06d414c88549117096446a488389b2244a440c3d1141121de31c863706090cb619690f686cb0a9c15083648313004c007818890cb06ec05d937890c30ac4250d10b09411a661f4828105b2092c3dc83cf0d3202ec0dd91768d330f3c3dc83e905024de48898698908b3e5c0c78ecc8fff0fa43ff42a380020a8a0e1c5a9038520d61f48e7e903b000496540d58b62035240dc3c11b8115be1f0856e8a3716c428d4631808218c240ac63923411f7e1cd87de840318f410048118d9227e21a9c3e906a5202e1e692668fff3f0474047fd8bb6393a1d1c9cf16bd0bee1d182fa8ff318dc64947f5836e2422193c001064d1fce1f08d4e8fcf0f5c69847e187da36ba3efc3a917ad1f6e12c81bd037610ac05c8023082a4532144c5dd22460a2435647d98bba1ab428b47d396d61fb45b947af8bba1e2e1e283e70d6d1dbe18085448d6f1adc89647698bb641ba37ac4db0a391b760658d048d77082c10687bb07ce0eb2325c0b512960b9c4df43358f72488a12bc999132a1fa44cd423187ce460a017c02f0dea452a0f3c6591219069e3ed8082803f0f3c118401b8f72020c3ed81a701060f3c3b48109040e007c32583f507c60f846e986bb0dba079c00586ef066a1dbc08482e70042006c0c18c6512ca1e2c12b899e8edf0f8c4cd87ed1329069e1f38083079e069c3b481090edd079e00d801f03ce041a3b7c76f03f91e2e3d789648f130ecc2c9476983f204243b886bb8416081c1e282ad0105192e0dc87b90fb118b60a286ba866b083410383c7066918964fa89de8c37135412e46178b9a44ca0d3c1b9034d12762df91e2866f156c3c542958156070211bc6170c22082400a801b040e021c115c68d04e5069e3dd83f3211905ce3c487d3133904962e1822a81070494041838312e1020e4b88083024a0f9c00a801b046e4b7c0b981a70d16021c0fd8604834f049430892df046e185c22a868c82e74b7c0928237040e020c1c7820d066a0cdc00a801b00421df40ac81f72571049604183e512ce0a5404183e707c6266c4c48173093a0b944ba89c1034e0fd430d861d1376049431641a787ce0f8c4cd898905ca27044d283e113520dec0b4802100360f940c183f503ee069c7ac449d93360b8c4a7429582e6020c1f1829512ee0f841f1898d13161ed40d88169093a211c840449d87c2) (ReplayFast.packedGroup 6 0x2d6a60bc63722c104f61d0813d22f52db67b1810d1e5d298e8068a62969f078483283c11146352c03284fb1ace464494a4a7796da29dc6ce8b4e981f3d8c0888eca97eb3b7c0888f6897d734940fe40c38432030c8434be589ae04b45f0c03f007614725efc4dd17bd0b0e05182c2947322340fe898b0392224e0bd889285870b0c51c4bdf8f361dba51cc275147209ba5ebc2732722435a5e6cc1b0fde305a536c26714da0ac25e4c26723092f1e21c897c975f08741394bad897e13146384a33a14a28cc1574b85a2e60aca34cc5e70d322e125cecedd022e3cf25c2cc7f0fd632025bfc7bd0d9210025bac6c919a900a601487ef16e92df69318e7696ef0a041e0929521492dbe305921e93530f041f2920f02f20adc4d44b63911a07f25afc1e103f92d7608281fc8dbf0f8c14083c1214a2cc407886de8e4f1ccc829872720b51cce390873320a9216e0dd885a96ab40b41584b53802e4b025a3cbd511fe2f1a195c5cd06561aaa351cbe10fd62f7a314c42108ce176c31490d10b2210a43514b438fde1fb41738c04967b3eac76e818f1fb51a8e3518716945f176c30884a9145e288a59cd1c3142d074e1568b3103a52cd6940906502b92cc6159864305592cb62c891e907592ca66738084964f0334832872482972f145f6814b15152c9617a8145175d2c8e22184371da10d462d18350961b15643394aa98aaa247a154c0df100e1e5c1544a858bba4c3a539ca2f02a127ce21483a2868f0d1c4f9440f844e1a142074a6d807246123b8c5bf0ee1187e30f828894c74a7c1584a5b987a32c489f8ace947b41b415849df879e15fc26e840713be42c251cc63d0d1928ce021918090c303443c7886088bb05fc22e4a139426291a518c4a92449117622e8a04945f06ec72e4a05940a03040114a258d3627540a28a249103056c4404a238856262a181c303260d27064e08afe806b132401a4a0982c2282250bc57f25b5284e52f876d144d282e2aa8a4694130be41bb46c98db61b240424a05940a008a314c49f0c52128a190c0010641082e0bf820b22f643a2502d17b1e45280e14089ee93fb03344fcc03b024927d626e854493df0f3469c498b817e262a4efc6d90f0d274e369908a939f155465849cb993e320c1ff8cae938b0a0415649c381f2093411b840093831db457449bf94be1fbc52c49bd96221fbc58749bb94c226e63f58a5e936b2c4c4d9c7eb162126c651f84bd14b126a68bd83ac934f269c53187ef14b9269e3f587ed14b5262615682b10c6e406a4aad1a716c10d6e1ad8df30bce25bc11d85bb133a0f1409985f71312293c55e8c9112aa259c5b04955897e25542f685cb19790d6e09991b706b626824b3c3831c650d6e1f281b912de0f143dc880701be19944b3828106b6206a4d2d32d1855255646d883b0f1230aa099c13316c11ade07c89190b8f083416d413392de1adc2e1894104764dec0fc81ed036e0f143dc91a712aa37041c1813326aa171c4d141338d6e25bc1e289551b820e0c1f191a70b86250411d81f903da06dc3dc812502660eb42e3c2791be632cc2e38b0518562eac62c8cbd036244cc1d882f507ae1ed471d49a387ea0e0c86d495592de1adc2e1823b12aa293a458c8b11341202e140880a8d6f07e452786b707ce268400546b783f225bc2e186b71966268665c87ed1979267e79e810d1ecd1ade1e285e10d6d26765fd8cb29337385c8e049998c0a1a043a649979e8a3cd42788f0e932b108c0d3498d803210b230ec46722821872408c8110109262e066802291f3136c47c49898b46167c55449878db21b1c04247cd8c1e1f324bcc5990ebe138a4bbcc2b0eda32a22e3c5c7261e2c1a4bacde71b3925ce3f7800a92e30864177496f881a32ea4b6c7070e9625664b9874c92331ef4889468f814a239a206c90f12b225b4206868f123225a6383910712a1259636a913492331034487868f123225b24b0d279030924662eb89608d1f25b4487840d149e246434789549233243c55e896d081a293c48c895592ea2eaa48cc1f5149e0f0436a874b0e9e19746f98b050b66254447391c10aca029420986f10d2620e48d3907512311a3e36a874f0b66254422b91c0891f13f4489440d92d22554487896d149e2af40fa85b30f76123c347870f0e122594582896f093610348e086db19722fcc1728baa92df119c2eb85b314fe1d6c03f80a50de220e483a8bf312e231624b2c90f091e25b45278abd03ea25442d98565160a259424d88d10826470436d896e92cb123c384870f0d1e1eec23385d70b6629fc3ad807f014a1bc441c907512ca2fc44b88c5692df4d9c48a496d992225b44878abd12de293c6ce883920ea07d42ec83e30e0e1d343a58637160a25cc37380f101c225ec65e49738d52003431b83c110360a048c484ef0d86098c3318ad9010a1ef407c496f9922293c6ce883920ea07d46f98975160a25cc4b7497585c62fca4b9c9190782469c5f98a8116c5246648c8c5b17ea25c61eb89ee92df2dfc5408bac92db259c4b4c71512a9259e5278cb912cb0b9c5f949638b4e1db466149618e0e41bc3fe874c929b239c4a690de86b70d6c8644825904a047a2bbc0ad0976155c2bb495f87ae25760b4895b828e4dfa4acc1f9121d255665c87e91979254e4bd894f9fde047a4a6d0652591252e36a8c729293)) (q (ReplayFast.packedGroup 6 0x1d742a491db09ca25f47688ead1dca18d410a4981a60208ec13e823f0afe15a48818548812302445b944778f7209f46d38da90eea0c7c3408a7c87171fac23242bd80760aa415e834b8e9a1d2c31b842108521a4a19fc55917b90af61f285df03d600ec1e083f905524c043a6874b0d1609b4369853f175a1f0c9b040fd855a01a48bd403b857a0e2c0f682bd07ca0aa4980899f241e03f413f810108420f042f38967234e0aa4980803518b6021c23b803b13020d2c3f685cb186a326c563859f067d0d2e01a834b159632745318c38933f179c5af89ab0b1e160423788c904fe00d429f899f17c22f221abc79b0f460d5a3fbcc3d21fa2b3a15ec2a926020f940f687f703c21f4c15483c118b6179c4b3842105790d2e1738c02857b4c048d38477006a26045e684ab014614f459492eb145e21045a18eb71dc63b1477382bd06962f425e6cedd09562ca451749818f8612ac5944477806a179c23b8569139e028c82690130e560b045ff47f7806a177c4d581eb0e4a1fdc92a846f1302035c29f804526c214745e4c9cf08ef00d423b4baf8036261a5a7c68701091c5e34e865d0e861c5a0b0c3e102c2477434284010c0a2d3c3cd8b4786020dda598c9b50b9a0cac2f688d920ea25ec8998bd4855312cc1544af980ba0f046b381ed14d9210623287eb159e300c0d7884088cb2b3461d846519a521063d987eb187a31a4567932d05ea0ed41ea884094c702b40a28f0e92fb01dc4be8a399f3a063c7e84a2f80ee28ae63e87ef1905288e59d932d14f126a65ee832b15e524ce20083c114560fe23e3c3e70f8d0d3e3f58c9e8597155464642a98782179c1658e3305522d8c1c2834f0cba477468f84210d2511de3f68476869f0aa41c582a90bce0f041658e3318b61c9400b81fd07ea28e43b5834f0dfe1d3c11b82a5153d0d3e2f383c10e4a005c51c81fd0ed610842f3835918fe4b54442856926c10aa62f383c1059638cc2ed8c5b055237cc1a7868b04da07f41fa8bad03d623d6254853f26c21f0c59492ba8f871564044434f8782469c165834f0552005c3a787c312651f6e1428c6c8b8b0f9c47a42a9869e0b2c2f383c112ce469c71985db03fa0fd40f585c50cba09a43ed869d0c6e0aa438b47db8cba058c15782850e2e145c3c687db0652321a2e2c7c3002e0f048d385c512670aac5eb47c3802e00e43e145c5957e005c1e08967234e38cc62d84010b8a07f41fa884b0a7626a415b804319ce36cc139484b8552215c5d745c580722f221a7c2cb0bce0d3c2fc87430b8917e61e082b305620e6c10d85f88b8b0d3c37f83c10bce0b2c71985db18b60a3c3a78725046e1b4c0fe83f504ce212c3de84dd03d6082c5d6803f0012176c2f384a90a7e16644cf85c509ca15644be8aa318e222460568f3490970f041338081055a0e6c2fcc20b03f90d3e16585e70782259c8d38e330bb61c940fe83f504ce07ac15682b102c60a1403e86d90f8e14ec108407d80fa4bac28b878d18f10b2e2f382cb0dfe0d3c2fc87431096072421086930c7a18e46e890bd070a10ac51c484b8e4a224415845f9909617e2435c3e1123117e616586ff0e9e08dc3de85f9069e108462d808d25aa074451893608bf30d3c392838b884202321a7c2cb0dfe316c1a7838b0d0e1d0c2fc83a28fbb16842cf8c9e8bf3137420085db03a217e21c5c2cb069e0e2c155874e87170d3c1e091a70716033451180190f871084043438b814609ca1a7c2cb18b60d3c3a1872505623424100434f83da24246f989b50782469c37f874f046e1b3c3de87250fba086413383f907320e2c3c6884b0dd60d3c3e147dd8e4a34fc37583c1055a09c41d0838307161e343aa87dd109710845d647dd855a0a0c39287c302a616f465f81d5083601ec0b947c38b9a318c34b832b0bda23645a3893307be1f7234bc9cf0fd61554657438b8f7a27d4374834f89524932165c2cb0a7646641c58c7f059614ec8cc834f071601f4200853b23320744517434f8e4a14ec8cc834f07170844978434fa3320f0403e8b550566099c9c242cb8bb60f9c28b83c10e1e1c243868c7f0782176c38783e70a2e1c2438687c70f1a0fe407481ed0706087457c82cb0d121a5c60b8637039200244de8b3101c63dbc7b58f5305ce1f0c1898c36859707b407485db07ce145c3c683c10e1e1c2438683f907062be43e3821d06f21bac4de8a63014a2cc41ed86ab01c6253c425884905ce01c4435887f18ca09cc11a82cb07160d3a598c5cd17a623fc5e2494f8d56038c4a74a6387ce1c243e3821d056219041e08b310506176c28b879707f20e0c387870d14c607b4074878d15f22f3266bc5550ce52f3665f8421179932fe26b842b10192f362f392bb0ad2267a57cc4c9097e2be46328bcd0b9a23fa23bd333199e326c56384771959324e60087ef17f9323e85883290b764c7a645ccaf0fde32b2643d2eb18f3321c3f78bfd18ca30d463c8ac6990f30045668c6718f230ea63fcb6b0fde2dc263cc3d50e610c3e1878f9498e7176c2568a72845b092c1168171075917d60f9824b0be928ce14083c1146531be0f992fd1409316e006807f0c031aa4300422d860209341164327864e0ab2594c7b918b50d5e1ab8b2898b716ec962459d8b3e167464644778b9611da614c5a30409082e9078179119211bc1054c1b8aaa) (q (ReplayFast.packedGroup 6 0x8fc0148df31375058601481610bce07ac4ff416184de01f401485e702c207f448489ba82c3179c137807d00520f040f689bb0da609f4647816103ce469c5b191bf0966369a0f3c0290bce01f40f6808f1416289413789bb0da609f40b0856913be177c0eb91031f76152405188a31f1e079c7aa416187820f941fc81ed014e46741c2818116c608540b0874e84df37cc03e42458b76101c0f9822b8852056a100c7ed14b1033601f841e80fb01f401489fe80fb00a403e80bf94b21fb4530407d8bce0f0405f8e3300fa00a40fe89bf07ce176c86e87090a2e1ab43cb879d0782469c2fb898715f20ca431c884a817f01f40db80bf09ae16f406687b923d503360668200817f033403e81b70bce07ac01480bf134d082e4188833117a237497485ec80fb108403e42018052269a066c5db00520f041f3851721ba1e7438480cc83e71efc7af407d805201f42fb89be83d70f04100896680fb179c0f983c100fa0fe4719839b13de22ba03ec5e703e600a41fa826104da01f40fe81eb02a622ba0f5d35106b2179c2b48f6720261d9482440cd8e1a26fa03ec5e706b20e0c1bc85db00524d4403883c1234e07b40f590a114da03340b1807d035220cc46e85ed0b96298203ec16321ba230c03e41f38782469c16185e703e607f4105822b25e2250436c877304221842115c029137d082e2f381f303fa0fd41c180a700520f048d389bf25e2250436c87870eb20a8c11541f38bce00a41ac9351070607b406683f50bbe07ac0bc80a703e626fc1e091a70f7216ec9828407054a268a0f9c1ed0bce0f048d380290bf2082c10d89bf0db208aa066c569011e033202ac65900a905fe52e84bd148503365128faa805300940148965004a316c1e083e310360334014828102fe074c1c289c3004a246c01441d387c60a044c98933041a25620bfc919153e0e12066c3c1004a206c1f185e7005203340fe891b01ff2334140825b048a2714496898b19e208da066c0251a7600a6012881b05020f042f38029019a03fc0fe80d3963e034c0e940ff804a2df4066c029004a206c1f182810782179c8f680cd020a07f458f80d3138a000442d8150819b0e0c1e0828123da42441f1918903e631bc334825b19e21f6c0424029804a05fc081826f020a03fc38a8c5b0bce00a40fe881b07c60a043dc85c312820cd440581fd019a262c94b82ff070909be012817f020a040c62d881b07c60a041e085e7234e0e0c0fe8a0302a233c4196826f04ce09841368087125a2714277842f201a10140e8864b0aba31cc32080351b2a39247148e531916052439e83bc84df10840128715006a316c0bf83c1234e206c1c181050bce07f4137832d87820a041f18b2d0f72170c8f5426f8bce28bc3e18cfb1dba15a4255924c82ff00940f991890cd205fc5be871518b60f8c14083c10bce07f401487b925e2170c5d7417f88420f0401281f31036096c4e2892d18b60a0440483e307062cb41228261231219a438a85e706b224740bf81fd0d22262c0e481d119e2261c226826f101a15a20bfc02503e6206c130835923121c5462d88f50995030637b87c6804b0304012817f0bee0bae6f9809082ff030401285f718fd03f636a919c818310840608025248e030401283c1234e179c0bf8d5f05860e0c9409065014e07f458f80d3166a03f4000825882ff00942fb8a2f01820f048d385e7037207b4080896709664c0434c84c502fe10a45bf417f8f86119c2ed83c10bce39cc2b492e3108209e48f680871db903060bf80250bce2fac0bf85e7004a030405381fd0b822c7c069862882ff179c01280c10842119c2ed83c1234e17dc0dc83e503da07ac4b3817902fe1f0c50291ed0f1e09e41d486d51ce61a6497184c5108103062ed83e721ba171436d821d0f1e0ac406080d3119207f215ec3c10da609f415982b107360cb41fc42a99942334c6ce8ace825b2c3c3f68b12807704b46014025804a0aa4980834b0fa500962f3802503fa0f0401d820187064e14488412d8fd6300205fc7b90b86277c8f5403b8842009405f83c1234e038415493010bce07f401d8909175a1d343a58683046e1ef425587dd18b6493434b8b30817f009415493010bce07f401d8909136a1f745d680bf00e21734484871907820a3c3a6867104da08041fc800907360ab4052894f0d460bac19f886f0bda43b446f81cb10ce112205fc03b0552179c01281fd0782469c3a6874b164e1c943418237017e0aac152812c84df147434b9360825b10ac051802304de0fd4678403b85524c041e091a7175a179c01281fd18b60af43dc92f1128200ec83292811abe41e416183f513460a8c15280fc8077179c01281fd007627f409642bd937a1f7434c85590656324a01dc5e705520f048d38bad004a07f439280a500764bc436c82ab045710a4051822a807726f4517894f1dc61cac5fe402598b60aa498083c107ca0fe401d82bd03c200943a8821508ee02423a8c02500760aa43a6874b0c6e1984349421587820f941fc876b0e9a1d2c03386370d020d5c5a38236804b00ec1e083e507f20aa4012826d0e9900960f685e70782259c8d382bd03c200ec1f285df05524c047358bad13024bac3e1884104f20f044b391a718b62cb473583f9051e1d343a582690d0624741568009046e46042028abf0ea21ef401289a3075a) (ReplayFast.packedGroup 6 0x247c5c742858bba0f9c28b879d0f2e1ebc2c2832d130e0a1449947a181d21774461864707b617341ac82e50e660d7c5c546478bba0f9c28b879d0f2e44b407488c3078a261c1fc932f070a1e1c32386390562049c2158bd68ecb00943b281f116251d9643483dd004a1e841ed8765110a08a44e78c6902d219cc25e8cce8ecb173461e876506be10849ae476588421d92434c3dd10d223be2ee912d01821b2c6c388ee90d307c4012886916252106354884090d300943d085cd07ba00944348981045224066348901177d26062e68981132a2e344808c0c932b17344c28839132741d44c5d13318d126061e2897da34e2dca434c3dd078a009411f827d0da621a44b9cda90eea18143a54869837e17344348c692266211c41d8a5a92cb30944acc1470cf521a698f91a70e9e10848df43dd87ba21a448dcc9f0fde326a434c3dd004a37cc650429f87721ad43d98925016220e441f8d7b110e21a414f43dd87ba246c4a7c1f1137924b65de87ef176d246e01283dd122217741f385170f1a03a448d83bf07f224761c18c7e9237173448d8c3b11fe319a48dc5cd0fde319447f8c349223333c3f78cd287bb0f74441cdf3110523d60f88ae0910707c44da48818b9a31a44808ace87bb00941ee8df307b631a40b483bd11011e860fb8ace88ef17743d0912c87bb03a411481f7159e30f42e6842126ba022425b835e857b15541a24025857a00a4012833f947e0b8c5cf42bd804a1fb464d833f03e20f140128afb110617ac1ee8c8d057a2e7c5a891a7189a34a4423883b09da207215ecc8d078a172c484823b04fa1b4c556874f028e18e415e8c4d1a52211c41d938b038630640528d0916a10af62c285e707c208a41fc8c1906ae0af499643dd83e22bec0d883c507ba172c3da8885047e16ec60c81f7173e42c420383b1155a09ec35f8145265a056c9c58839189a41d444383e1234e1e8c84082f302c611da441c025067e07c457d83c511ea32342aa888291eb07c457d8885183207dc55686b9084231c219fc7eb193e0096012833f00521fb43ea88e5817e237e1718bb6915f1fb43f58ccc877b12dc586433f804a0f742e587ed0fd633341de833f03ee2b1a19fc4b70ab20d7c61a888503e208a41ac8b0e845715541af4025804a07b401283dd0b96149c115890903ee0cfc46f88af097e0b8c3e3832a91bf4bc436586bf1282170c48483c3036e279c50588df089a23943398549261123960b18169145a0f841bf87a32561237e52381d30f0e289c2378149051a4e2c4358a2c915f0b8c57047cf8ab239ac5ca422b8fd608ac45781f7137109161ee87b50f9d08ae0fb835a804b08ac01287db0b96237c472824511ea0b8c54148f5897e30a41718ba6848b0f140dc824491cb00943f588ae91bf04248db48af85c62ef23edc0af015a2a0a15ec8af107108ae1ee85cb0faa1ed42f3822b137600a450889db0f720f1413d8925076e06bc41d8805071a236c17982bd13ce06e41f283ad0fb6282c2f6886788424c223edc5bb165207cc2e242bd83ae07f2115c5cb03e208ac4d98a690fb638dc57f82bd096e108457947db878a16ec85884070d7e1b2c3b9815b0c0a1d343418ad484570f7442583c510ce08ac55a8555110612dc3ed4867878a179c43388a3110612dc46488cd124a20e483a84211a5231148d38b4a919b10845ca48c9847609f436987630e961d3c37f86f90c72069c3c38755115e20e445d89851842051c0e1847d09f122be83a8421210215a40b18a169147108495d48838b96179c2f688d920ea10844bd8569085610a415f90130146469c12a4867878a08ae2dd90b1080e1afc115484b8fd61f54433884b096e2206210808890cf1f54432c4210f85212e2328673045205a463342bd86be08146148ae915c2029436982b11a12089415e48418ec64cba418cca101d2313240ec1f7155920360f88afa901737cc56747db88422a8a3e3c555174d1e8606083c10d9e36f466283848f2b1abc60047398e720b141608f608efb2a1c4928b788ecb12dc25e8c808ebb27644928a0e8eb32b7c4928a6688e711cc05680af14f511ce23989cc8e3f1c7c4ee80b114291d4617182e7177510462dd84108e73405c15f8f6c8e6715545f68ba705ca32b2069c3cd01a517fe2338b74806b00d44d840838c86020a1b2c00106c914ee2c785fe81ff14ec07f470d8e721cca207c6cf081d0cc61d98b2486430cc4190440d8f82103227dc3e109f51bde3de88828c030f643004025821200921b1c36324d91b6e1e789d28db31c644b9435b80520d6a227c44f10c91a8e4fb881c8d33042462d45ff8b0217fa314c551240d18060b787948bf30f4438644c398e2130c64d45c581420a32194c503079611340d3857f06521b2c10486ad170515760a2937e8a934bc435f8995128111de4528376889b0f2c0d38406877b108463e435998ca2aa4656433f836e170c0f987b90efa10a4440432d9b521ab2102c59f01620812161c3cb0ef60ca2137c233008e010c092422d807227e20e9c5db1652446207fd199042101f601f8272805301f41e08281005208b454280ff234e08a487789ba81ff01f411685e7014e0f041f183f905021c1c69d84ef03fa03fc58d861503a60e12116c07d00521c5405f4215850208b20f3c1810f4223920b0c00d0c024de203ec07d02c2)))) (q (q (ReplayFast.packedGroup 6 0xe0c5788ae904de0f6417a83b100ba38dc57f87870292006c13c857882f7009438a817a867f0e0c6e0432d8bce2ee41ee417b82f60094213822b0052179c10583c50fa637041c1869903fa170c19f4285977e1fb45db420b915e24420bdc427004a12fc2e6822b0052167c2f38285078a07f46e092f112821b2c35f817b04160cb41c1826f00ba273c2f6899311b101761f1815b0f8e1c04341827305ba0b6c02e918f050e05cc092432d897e17342cf8385110a273c2f688d920ea2d12105c5e703fa1fcc5b9417b884e00941158699050a0cb405785e703fa25043b192f10d7e1b2c35483c51b8212fc01483df02f6082c1c1826f077a228c2e6859f0bda19cc46d8169105622f4629879d18150ef60ad87c70e021a0c13982dd00e203844a9420b897e167c1c288851836247c5a0417b87be179c0fe89410ec64bc435f86cb078a37041bc87b907c612fc2e6859f0fe60dfc35b83a1050e05ec59d8c1b16b605242f6820b11b206ac83a811112f505ee2f381fd07c6167c0ad87c70e021e8c16e837702c601940bd83bd02e61ffc2088b4a865b00a45df85e703fa4bc435f8941078a370425f80290b3e0f7c4208b8f065a05a4442815b0ce60e1438087ce9083179c0fe80290fe62c82142c025084e12fc115859f236e21044328c6902d20f5c33987c3050a0242432c4bf0b3e1fac1ef8c6702d2219433948418fe602422fdcbbf0fd62ef2213c22b017e009411588670b3e179c4dd81fd25e21afc53083df0bf628b40b4867314164d4421388f28bf734444ff433f92824bc431f833f0bf51f1e44288f3049a091c1c2426184c202323bec77d0049093e12782dc8f43170c97880ef0899085600082148d7324945db422b83ee08aa15ec5cd057908ae012822b0d721e8438a8b128f431f5409646b9950a26d41e28dc101f61c1c1a591d705b908ae3d0802504561ae42398715159d1ae62cf8a85159a1ae44648a9d02d20f5c1de88408d730f146e088750d720e0c1a546b98b3e0f7c54d8169077a2a8c18bc385050b1a2c942422b8f42009435c83170f8e08ac2e68025050a1c5448047f7976e08146564285878a03a44be422b804a1f1c2e6859f0fee08ac43488cd22660a144429075199e273c46c84bd0bd908ae2e6932d107241d48998c6918ca177446184bd0456314a466c59f187a30d460585dd118612f40b483d719ae30823fbc28107c60f141fc837901d208a400a80f70246118c1568335041e0bcc3fb47c787c60f141fc83790b3e1fb43e38c651a222daa3e3cd2902d2211c424883b1066261461a8885195a155499b4317862e1c5448846b98b9a2a1435c87c7003e212a464c3c5234e0d2a425c3c512fa24023e3ca8519a51ae62e6884b003e21d435c88850f8e12dc4668925107241d489988c88f8f0f7c2e6859f065a249410288391b0a314a196c7c706591ae62e6859f103a20e483a913318161ae425b88c88d73173483a91330d7223262108c4490eb34441a5c707069520764c289251715007e1e28dc107c60a0413e801f0da6207486282690e9d212e1ef859f109521a66348285181521062108aa4906326144928ad6903b1b4c6e446db802a048c36d455d82d20f5c2ae47a1804a1c543d087c10fd624423d0c025150a1f0401287eb159e26d42e6857312021df607d870726320d2a399c5cd0bda0d7c46c8c3d20ea08a44c5464786fe3a0a2b9c3e305024c4a239c7ed158d0c5e3f68ccc804b00945f383170bba00942cf87a10f5e230c2e1881d0c8e00a439984730efa2a2c2b98bec8efb12f425f8a1e8c8f009418b881d0f421ebc2e185dd118603a432388310e661df40f88ae48efb167c2e6877d0bd920c640e8025096e12f42108bda8c8f0a14323481d9be60c5a3d0c317004a37cc649477d91b2236c83a883b22661df23cec48b0292378a18bc02517ce167c012880d00761e7401483c5180628845c085cb097e207454581ed12822b943b183df062e2f144428bed0aaa19cc0b487a0862f0f7c0d887b507622cbc8d38bd31a520bd41bd8847109a0e3443a8316903b12fc1e28925040a20f45f6882d110a16ec5e28407165e1d8c8d3833117a520365fe87ed18051e7601281f103ee00ec1e28c0315162b943ce8b81124a20e483a8d290f432f4c8d38b2e8f3b0f7c2e585e7047e2fb42aa88c90ce60d7c0b48bc504522f4a19fc1f30dc50096012859f067e00a45cf82e30b3e28fa1acc59f0b462ab219fc0250b3e168c40e402586b200a4012833e8ecb37cc48d402586b200943b2879d05c61ebc2e185dd118600a43cbc7c7174e2a0c2bac4bf015a15ce0a38c29038615d42b9883f107a21c445f87968f3b0d64012876500520b8c6f9892c8ecb1d946f982e514b11e5e245884109ed1d960148a10804b00941ac879705c61d923cbc02506b229823b2c029177d130e35a8cd087bb2f0436c8bba86b300941ee83590eca23bc41883d5101a17744618169059619cc21084c28ecb0094650835986b21d941ee88690f2e0b943ce828511e91e7632388f48f2f07c458743598eca17741ee87af0b8603a4461886907b60d643cb84b7097a1084550479795362aa455a43598eca1734074886907ba0d6425b84bd0f3a0a143cb479d81d2191c3cbcbb7124a20e483a91330842310a1acc5dd11861e8414283db01d20d641728733065b) (q (ReplayFast.packedGroup 6 0x101c36586bf0ee626640ad4479878a167c40e883908eb41d441484d115d2180457891a715a9119646c88db20ea20ec26884f485bf32f41e28bab160a2af4492883920ea34a44aa8c5884c317ec162855105be17240f68260881f2b343f58ace84c3167c2078261159d103e2cf87eb159a0986492883b11b609842f642df8bf60b1458382df078626d40b585510b3e103c0fb89bb097e19cc1eb8c69234e0242207c16b0aa2167c1ef847485bf26d416f840f04522202207c7eb09a2429c56642df8aa2167c16f8acf110230f44c2814507c20c741af883d007612fc41989bb03e64c4c1bc83dd87260fe216fc7eb07be2b349be8c3a858b251c2b741eb8eda490a033c06705be0b140f886d325e2179c012823b0b762fec13e87630b3e0f740f58b5b13fe15d453c43dd87ba12fc4ed8a470c36289a1eec5c90b3e17b41c58ab507ba2a4a1c5c8db117a20ec46c898502ca308216fc1f106b50b162cf802503e225bc4dd81ed0b92154425f85ed11b620ec15485510bce0e2c0aac1eb012103162cf8fb71f3e11ec2f6406780ce0094162823b0b7600942f3856317f60b7c58986d325e208ec2dd827d004a2c1c2cf85e702d6103c0c38fe703fa007c0aa907511b217b423f847b0e9e3c7c7e98639018a107a207c16b047616ec36992f1079e07f436d83e104520fe41bc840f15722a3454b83db029219ea207c16b081e0e1c1ed938f17dd103e0b5937d12c90b7e13e8763047616ec36992f105be2bfc53484d504ba25cc57442df84fa1d8c11d85bb0da64bc42688847109a24dc3a586eb1d820b7c114846485bf134442388bd0b3e0b7c55a924315250b7e268884707be167c9be83bd18410b16369823b0b7609f458392f10bce158c5fd8763157a32a40a3874b0df21bfc0d384791856023c41e835f1f6e22fc23d84f880cf009403342c186f618b20aad133264a214a033cb070b3e26d4207856f0aa2019c56682df081e019c56689b509a615ba033c9b5081e15bc0b58551160e167c0aa84b7097e26ec2b98089136a15bc0b5803b07b60c74429884d126e30ec11481870f52334c63387911d821bac16082c50e9a39ac7e480671eb90556339835f07b60f7c1eb815518d5103e4da8b070b3e251c3f58551081e202c2b582df87c60a040fb870705be26ec07084bf1c7e17b22b5cb07136a251c3f5840f1016134e0b585510b3e00ec1ed84758ce612fc0fb89ba881f251c3f585510b3e1ccc25f89bb081e15cc601440f8b3e1fac4a385510e6612dc04483bb02d61ecc0d883db063a214c9bf8c3d108e051c114883b125232c43d481c7081e11fc23a87c90ff61d8c2698b8313320e8a2a4c6191b4113ae4428ada813b19b404e828d14a213aa28cc07106a70e0c9724177878205dc1bf928285b30f040bb837f21390a0e0b7816b13c108961df81870ae20be41bf91a71e9d05de10c87bb078e0fac14183ed05f206e46738227044a095c0bb8a19141213aa125c3c105020b641a9824b0fa105960d784d51bae070c0a3816489eb29a44c28ae888f3269455e446d959e261461e4465a696109e54d83bd18a50e261e0896716e5059627a838902c90f760a48628877b22f441d85510b3e13540a381c3265211e427a4317a31213bc519824d130d07ce2a891d282ab30fc3238c0481db2c4c0af8af10f223fa2012c02501da055438a8ca082ab055407681758fda326a0aac155004a2a140768ca082ab05d41e18155004a03b40f983bd0fd6370451f8bad193e152418b43bd82ea03b41ee41f383ee05d60768175004a2a146504175804a07cc26587071a3240043a6839302ea37020f9c5cb02aa009407691b70efa17a42f587eb15f62ab464f8c4d078a007c89981691b822e7c4238379076e20ec9c7817b110a32320aac025150a03b465083bd0052009407685cb0fd6327c1e28dc102aa07b40f98aad191a41cc6144155804a03b43f58c9f078a37041de80290bce07f44a092f10d7e1b2c213859d07ba0552213c0ed0fd6327c2f383bd004a07f497886cb0d7e2bec1ef8941078a37040148427189a05540b482cb0ce5109e07685e7077a07f41eec7f316a10ef60128a8501da07c465081f706b2172c3f58c9f15f60f7c1de8c4d226605a4423867310760b2c442817a877b34445a8415582aa0e14137805c82f72ab44c28c1881db05ec0f883bd01d909860f884bf137503b6012817b03da1c540f8802901da06e42cf80bf041609841ee8acf139e15d465843dd8b961fb43fb847284c30f1459485bb08da4c14077856a81db05ec01284cb02c61084383810507ba00a4542871907de075c15c85e703da346480080db07260fe41bc84270e3e4d7423281f30ad23d2c78186f31216208c07682611d4511969ae85fb159e26ec0448925208e1d82213c5cb004a1c1c0bd900109960fbc68c839307f205d43a3837903da058c21083dd00522a142cf842703e64aec20885ed11b6237441d8833124a06a44ed80771545109e3f592f30f8614641c184648823167c3cb8a1087bb07c40bd43bd897e219a0f9c1b90b7607cc3e3900084571904322932e82f708ac01285e702f60ef42ee83f1150a364c28b89bd0e161c442fc81fc877b05ec096802502f608ac01480a78bce26d405381fd15c22c4c4a0876325e21afc36583c51b820de42e187b907c6167c3da8ad5234e) (ReplayFast.packedGroup 6 0x1724492883b11b617b425f81f1017d08060128067018a12dc00a859f03e20d6c2e48201097a1fb42f688db1076167c2f3838908d9080625b8200877b20e4053883c840307c41ad85c90b3e02fc25f85ed11b2236c41d88bd02fe26140b284d282ff11cc56740c5802a07b400a80670b3e009406284bd0fde08040bf85c90aa217b446d883b125a249456642018fde12f42cf85e703e2243c2e485510bda236c41d83c103e2167c2f38acd130a30ec4b38c7e818b00540338025018a05fc2e485510b3e24b456389251076236c2f684bf03e226fa0bfc1f112dd031600a806703e203142f38025002a07c448785510b92167c2f688db1076179c00a81f10782019c2cf8485137e259c53b401582fe0054462806702fe00544de8201097e07dc4df4201804a0ef407640c5897e26fa00ac17f00ce08040128015018a0f4c53484bd0b3e126c2e485510bda236446d883b117a20c4492816509d5126e56e82e50e2a2b8a1e9c3c507ce2c0c3ac8839118e1784461851715fa1e34410816f15de469c56940c5804a00542cf85cd018a15440b583d3097a17b433988db070e0f5c41d83c5093615be54d91a714f1126e2cf8925103a375c17043d3804a0054062816b0aa2173424d856f04520f4c423883b0d7115be2b7856b86f214a227ac59f0bda236c41d856b1bae2494170c885174d0316012801519722eac172871517e500562cf8015160a17242a88b0f097a17b446c88db107622f4062888514d2059457f40c58aa2167c2e485ed11b620ec27a40158bce14a41bc859f0b9a03142a8816b0ae612f42f6867311b2236c1c383db07ae41d441d898f01c20054170888515364e3c62942e195360d7c605401586fe005417045738a5203140b585510b9a0de424d856f110a0dfc1c183d3109220cc0f9814716b1126e1f385e10e2a230c28b8a8b09362aca2b7c56f107220f483a883310a607cc1ed81450e2a2f0a2b7c16b0aa20f9c2cf89850bc21c5446185171786307c24dc78d07b6377a00ac01503f903162cf80c5097a126a287c92f0c2d126e2e68abd0936316430b83d702d2211c339883b17f622144d2449b957a14a41bf8c2b06be23dc5fd40c58a5247bc55d85cd06f20f9c2f385e10e2a230c28b8bf10ac6329c1ed81470cf605a462c837f09361aec49a808f045620ec46d80c48403019c0bf8201004a143c495456b8b3e17b446d883b06be24945c4450f925a26f41de84bd0e2a324c1ed8853108e20ec4928ac6877b05ac2a8859f077a19ca1e9d13310a60f6c33e42018782009449583e70f76167c4de8201097a0fe41e98847123a121641d8ac7130a30d21e9c853077b0f6c125c715192508064de816b0aa217242cf85e70ce617b41c383db07ae236446d8c9320ea20ec40d898f03fa038412586df112a2a6a0bfc067077a080424283d3097e05fa1e9c025041603b497889410c7e1b8c25b8b070b3e17b446c9075025a214c4c783d307b60384078880c890b019c1de802501da12dc2cf850f03ee00d2100c06704160ef401284b7160e167c0768485097e08040bfc1f702fd08060fb8200890b143c2f688d920ea04b43dc8853131e44cc1ed80e118d217d440643bd804a019c10584b7160e12144d0856b097a333c09684bd077915ae2cf856b0bda236c41d8acf124a0a122b5c59f0a1f04b4281c16b07be19ca242c067025a0094033820b096e1214012820b097a26841de8cce85a3051416843bd89a2211c1ef859f158e0ef49be84d3995a221461a44b78aa22682242cb07134204b42cf816b0bda19cc46c88db070e0f6c1ef83d720ea20ec4c780e118d22b3c4068593002a02fa23ac3c11b7911961ed895880cf37cc03340b58a520f14281930f0e0a143c2be8385016a0d46341874c85c32f144c28a8a85bf05bc3c88d3484c31c1c3ff40ed83ee04ca053c8bf035e0b82033c0ed03da019c07680a7004a09841e881f705be04ca02ed2f10d7e25041e8805d1b810b7e2a8859f162629840b584bf065619cc60183d71b8231a41c08b72814f019c0768025160e09844a0876325e21b2c35483d10b3e07dc099855105be22143ba8351097e17b446c88db20ea20ac45e84d1014e2bfc2428ad51352181473543518aa21ed42cf89e7148e06c40b583df09a213543398847109e15ec45e92dc85bf15440128b0704c2167c16f84bf0bda11d446c42df8aa2167c4f38a2702d60f7c2688673108e4c2445e924308f2291a076c0ed004a019c16f8cbd03e217242a8859f177e2b3c5308925097e4e0216fc0ed004a019c13082df0aa2009413085e7078a07c406d8351110a158c20884271c6608a41c187a91e9a1e445a04351804a09841e285510b960d442a885cb0b3e276c54984bf0bda236446d88291076180454d91a714450d4606d802504c2167c2f3881d20e620ec46d85ed097e4c245138479028a158c0478f1085bf172c5d58abd078a07c41db8925149e20f425f8351105a32a45b085bb110a469c2038c2b18b21d8c19840ed804a019c13082df01da09845838465159d11e61e284d288cb212c58940ed804a03b2213c0af11c103b62a88b0704c2179c23288850452158c112815f0f5203b47f484d10f22109c4234465878a15442cf84650bda12dc23c8a6915262a8c2688849106621fc3008a9b07c20fe41bc81f302922ad4269c5bb260a))) (q (ReplayFast.packedGroup 6 0xa40dc885701be201c387878d0f561bdc6458c67034a05bc102882e89a70e0c19c41a598ce32bc0b78147034a14645b844bd83da00d42f287d7159912de05a880103da0efc2f386d912ce2daa1f9c50712250886110877e813b02d440083bf0bca037c403870907e60dfc04e80250fae12864df849b85c624b21f9c0b5077e0fcc1fc409d8cca0fcc0dc809c890b1e4451640b583e202d223cc3cb0bee33f414240b580ba11e43f680b5079617dc67e88e488db0b8c05f40b588f226e423c820b0fd606e42f1847300520d6c36a846d045249146578c670dd602d223cc155079617dc67e8751017d05560aa89ba88ef0d6c239415582aa11ce17185fa82ab179c0aa446d88ce109c66a90d10ffa1d22232c0cb0daa4d0436e44278dfe119c37b86050827081c2098e06882300d46ea805c807300e48d14403857601721eac0cb0daa128436e429383620f5c3d989e3108e20ec3f182930de108e617a83d504710f463e684e2853b119c2dc9111053a43321c4c35706b30d6459180a686b310c421e843f1da90d5e7748edc80db01b40c241c5831e3eba05ac2df11963b0200fc01f016a2d9c1e7821907060fe47178dd107361dd48438987024e366497240b78b0a16341ac80b6803f071405a801f03b107161ab81d9185e02d41c4823b0b361b4c1e7919f19921ed45fb8dfb07a2317c17a81c487a307dc5604389847615f41e786d3191e09f423b83e708050d5e0ec8bf7185e02d413e86d3079e323c8d3874f237e08ec2cd81f103ee10845848ac1063a32ca1a8c3770c720d5a0e2c145076606bc87e81c5041e20e487382ae831b336c4ce40b5871202d41e58cfd03190ca627681470b52355a0c6c18d17610b7e2e782de831b02d444281f1045207dc1948b09031a317a194c0b507120d441948cc886a302d40fb822903e222145848ac1082248641e8418d831a2b0218ac3910ecd02d605a8bb0831b063420840b588da0e249bd83c503e2109c0fb80b50b76101c3b1831506a22a445738c15215630ca1a8c35115820cc4439887920ea2014694892515ed0d46562846521460cc218ac5bb260a1afc1e2840702b614a437e8351070902d60fb937b03e202d46648ac1082220e483a8d29161102d60fb808f03e249cc9bd8529016a0de44778ac11602061c1db8411062a201417a8bf7156209ec1ea8d81071911b62138c5e862b3074613927b0629119656289251931109e1e291a716cd0e261c48cc081df03bc8ec43eb81f6176c1f5438983e22ec4584842703b20e240fb8c5f1a52211c41d8885195613b4560438987123322213c22903b11046276892519110fae23392b70b32137432542898ba632da09bc1370d8a1b5c30f86ad0eea23a209bc5bf26b604dc3b8877b0e220a221e8cc5f13c632ca1c5c6d70ee10e265d882e50e2a2fda1acc6750a2d09be1e885c310f609ba194c5fd06510d3e3fe84b483bf48640ef429f84f60a7a19ac6cf0e9d09763b6825c86471dd4104431fa5ae44843a7431785ea0f6461642b7985a20e2123c027128618fc1e285b50f7207ec1f182811036058419a801b03f20c7c4c3864b09de0c5c12382b700262afc5bb42cb864643120bdc4a90df5029e818904908723b7a01ac067155a029c2a8802500ce0174168834f02ca0d6401a85e50f16166c1e285e7189a05bc1c48c1912ce2d4201ac5e5118605ec64882cb1832172401a835e84af15440b5825686b346dc1a7c02500ba0b440f8806702ca2ab464883590e2a154457d816b0b460e2460c88850b9215ac57d85a3069e0f5c64d87410ce50e261618c4c86b300940338c9100ba0b440f88afb0aa22ab42d18359045230621acc16b0ad6095a1a7caeb1796119462342d180ce1d9402e42c386f6095e1688984840305bc0b58aea82f71eec1e583eb01be0dfc40386a50f3e095c0d382c30c862e5a0bac175151e05245534175828a051c60941659be60176033805d19410316264862880bb0174033817480bb05940bd83d1018a166c033859d080e08ec44281f7173e28fc3bc82e304de2f9c02e8b5082f71f74062c0c500ce3282062c16500ce009406285c307a2101c85886bf02f603b40d381ed0aa22bec0fb8503147e13142118c7082f705940f680c502ca170c0bd855107a2101c3b1806715f607dc60c850309a228fc262884718e222f49218479191905ee0b2802501d9031603380c482cb0d64053817b02c90626102883882f7019c65080250bce019c06288850ac62ab42a88c8d028e08a43d48c4d02de1e447f48fbb03121f920b2c0a700ce03141e28ca102f6306441c88290c022d448d38c4c818b0d3c65040a7804a3244033c01503da029c25e8025002a031410081f100ce059406d85e51186179c5fd85630822109c79e4205918e34d2053c025002a031410081f100ce059406d85e51186179c8f78563014e276c25f90e51e79029e2f3856323de0e242e480a7097e10441db84f4814f17242cf8a45141e1d740588205107220f469b80a68713167c5278575194d05960f888070f1a179446180df078a06e42cf835b0b9215441c484bd0bda23644638165156a20840b7856e82cb236c45e883b11b20e2c0b28da91666291c1e9c2e717d90e2656381f106b615442f288c30b3e0e242ba8cac871307c452c4201804a019c25b80150402167c4d0828502fe) (q (ReplayFast.packedGroup 6 0x324c0d285a3063a253a0d2c1a518690cfe45a803485870b7c17985a30aa20b0a0f9c39126e102de0fb8357016e07dc2a88df3081e168c04e8189130a05141618839107a13d483a883303e226d44c781f301c20de40488dc107262022138c343067d02de00a81f7006a4dec1ac837d03ee00d49bd827103ee00d49bd80b7063a37cc207437d83ee00d49bd888286b337cc0c44357a6f600d2161c16f0585097626a825c81a7034c567434381fa0f5219fc6d516ca1192197d14121090b2e1d082ca865b1fbc89443278b5237120c6cbfb03190c462a5835883d7169c0f5429ba57634b2149c3c51b810a262e68288802b0c1c00a424f87ee268a117c3e90d6d006e3de801a84574cf40044225a6f608ac20b414382860a6c83b41438286401a0e9c82b117a121a0d3c54d1959066e3588ca282cb119c0e941378162281a093d10511c1034e3c88a9a819f1aa400684a48193119c97640c789fa129205bc5a10b462b3204ec09d03360c1c00a85e707c63a0c05b82d10fea00d205bc3c705020f8c7418155018e07f40659379064d027604e8165013a3454183801507c6055466f8090813b0274168809d060e00541e5805d01920be41f880b70e261e8401a40c9813a01740128307002a00d43d087ad0a9102761838015013a03241df83e307f215442aa8559191628ac093892a819322145fd8137094102761838015013a055463f409d819e07dc06785bf0796032444286a701a6119c04e40d3860e00541e586a70b7e03242f388850ad2101c0cd8155019e1a541f183f9065e034c11280fb0252126459e874116920d5c21a84412075034e1e586a70d5200342df824f0f720c1c1f58014819f0f2c35386c50b7e113432680c90bce22142b4824f08e2066c183801503fa055411480cf114e023434a822f01a604cc0c3815f1fb63f4c7f28fc51d721d04220837c81a7179c0fe85bf0f72234c05f80d3231903260cd81a70526032444289bd04520b7c30b8847107623b419682f3958e1fbc5664293834e07dc0cd8307002a0efc1f18229052626f464584eb07ae0b7e63287ef18cd0a4e1df86a70b7e0a4a0d3c5e7033607f41df8307002a17040d386a705271b14211844c81ef061c0a740f381ee118a05ec28701e611ac05e90e8849f182c306838a824f3a1c1978ffe81a7176c2338a72818f0a04069409d824e4b64063809c8337066c0b28307002a066c44e8d1502aa02420f2c701049d066e0f68307002a1c541058035060e005426583bf03721ee42df84070336149c44281e51c1d066e0cd829303e20b644b74293860e00540cd8ced0049066e0f8819b004a04cc01a419b833625bc45b89a08337066c1838015034f1c54105419b860e005408285bf0f72177c183801507de06e4709846721f105561df833e813b00fc24f4067850e3c8a014c19b1d710056114801504a2027403383db10a6211c494883b02d615441df85270bce061c01482d10686082c3d484f505be16e40aa81f7081e168c0d385671fd21e4466986f1077635bc052813f24021aa436a87c90bf61d8c149809105e6134a0d3c5a30416069c47683110bf50b7e10582d107b6214c4248803108e20ec25e82df19a6245c20781f71a4a11b21a1c3e700ce0f6c4298849100605ac2a885c90bc2145c3c68530865b168c1964029813a0054293818704a2019c1ed8853109220cc423883b02d606c42a883bf0bce1ee444285631b6e36e416c83f300ba1ea423c86a70bee3fa413d86c505c602fc0fb817f0b4613b41db93730fc6029417983431f9e06a41fa807100520eb21a1c34318a50fce45a88c50069019e03389b51be626f2033c06726f622d4096406780ce2bea014ca3702510056014801505b237cc16241a78196252a00ac09d034e11c400a41a7805224ac64885bf116100a601284b7005207dc0d3937b045237cc20784f507e6168c30b88471076141c05280cb26e617ea283c5b90bb64acc46886a9001a1e0c21387810e99140e366874e87e708a4012937b03ee173420784bd08420fcc2fd84ed107241d489984f598d21fac63344bd995e1fac65841a784a20efc1ed84bd004a0efc10585bf260a101c3628429034d12f62ed802503ee0f9c3eb80e9097a322c2aa84eb8b9a13ac3f78ac712ba3192275cacd18ce051c2e68169218619ea250c555139e1fb4656432d814a032c9b9892c80530944196802904a111b62fd82e3137500a60128df326f626ec0128df326f600a4239432d894200a423689a705c60cb2236c025094211b423c44a1804a17743eb8029094112de04e84b7004a4dec04e8df3136912de25b89bc897b1eec3c144b7804a16fc3d7812c87e711941ad42d9a6f60592128c09d04a205949bd82719be600ea128c251002a2f9a128cc93116a2032109c2510425027604e8271101a0b640338be685b317943eb8c9284e3200404e805d26f600ea04ec1f1013906963f78c3a813b027451381ed034a179404e85e7006a20043eb8c3b0db230d20d2c09d034a081661e87ed1869069604e8177031330f43f58c3a82ef4dec02e40c584e2226c94c409d83e2027205ac1891bad027605a81ed013a20042f280350fae26fa04ec1ed013a02d440085e50f7606e401a84b7034a05dc16c813f07e61d8c3eb835b199a031465741a5897a20040f680350bca1f5c1ad85510b92) (ReplayFast.packedGroup 6 0xdec899884910fe0d3411a88470b860f0c048800b2162101c36583d703620bd424f830b08061dcc3da83b1048a1f8c0d3827907c6171a137c2f502d20f5c1bd9133109221fc1a6823509ca05241a284f300e20a6c10585c30122002c345826f04e517061bd82f50eda425a2dfc3c119e916e617a81452255168e0b2809c8b4305ac1f5459f8c7619043a7459da01646fa2c6c70d0e4e1cb439f90668afb12cc3a6457b89be4c1c09e8391055d15e62e8816b12b5005600a8ab0803f005400f4575802a1f822b9c0150d790bde00a82f68adf00545c941d9802a07622b5c01524e5159e00a92328ab300545bd4555802a37da2a8c015216d153600a8c548a9300545fc4531802a294a294c015198d146600a8c968a2f0054561450f802a3252283c0151475140e00a87f0899f005426744f5802a3292276c015179d13ae00a8a9889a7005460444c9802a312a262c015188112fe00a8c5e897b005463044b7802a313a250c01517d1127e00a8caa893700545d44487802a32ca242c015196911e600a8a6488ef00545764473802a2b9a236c015170d11ae00a8c1488cb005460e4463802a30c2211c0151419104600a8bb2881f00545cd4403802a2ec21f9c015166d0fc600a8b2a87df005458e43eb802a2b421f4c015167d0f5600a8b68879b005455543cb802a2a421e3c01515810e2e00a89d6871300545ab437d802a29d21b6c01513f50d7e00a8a5686b700545f14359802a2a221abc01519810d0e00a8b0a8657005464c4311802a332a185c01519910bce00a8bb485d7005463d42df802a2f6216cc01517210a561db829484ff025c090827e85a318dc93442c58f7a1efc04242c3858629ac0578a70858702ac0568b18857b0e3c95e4285a1e6222c836427189564892053c389062209c40538435207509c6220934e84a3005463b4215981e045408e8e9e841700545b3420593822c420d3c01517ed069600a8b088017005400541898bae1662005c23b001505fe00a881482ef00546174165802a351a096cba50d621abc5cc40bf890a298205bc0152175027600a8a548123005400540898eae138a02ec467245500d61c08906804b0f340db86910e0e0a041f48919212a093410a8237055d005604e805d002a00d40128ae9034e081200ac035004a081438a808900ba009400a8251012217dc1ad8c19097e167c2a8832a8123022401282510d56211c41d8035040a0174048931d118a2a4a048c025171502260128015144d017601a8025034900d66f98177013a37cc0c48025804a00d4048817f0112009401a809102fe06dc10583c500ba16fc20386a70dae0c1c2e680b7234e0df447f80bf0fda059488640bf804a00d4105805d0bee0a1400a80bf05d2333a05bc025006a1f4a048c025006a082c1e2805d0b7e101c3b1932d107a1f4c4168331234e0df2044c1ed025900960128035080609c201dc70701c241aa012c025006a12f4048827103da1fcc4da82bd09e90096138803b0b7a0054044896f09ae0b0c0124089816e149c13883c300760f8c1fc80350aa21c1c3a680891cd60242044c0150bce02242b384c500ee497476e42c38ed21c1c89a874d0d521b34006878123d509c601a805d007600542f38ced03f9092e70d861c807700d401d805c81bf034c55e403b806a4dec06f824b0075037e69280de8497092c9bd803508e5095e9b392c081bf4dec1258035002a103c01d847726f600d406f84c50122022407e8472849700d402e937b016f00d400a89ba80bf017c0c24035806a02dc0d3c8b7082102de38a80b681bf15442e4835e816f00d40f68df3002a26fc64980b705c624b4161835a816f00d40f68df305e600544df880701be1994074879912de0b442a885c906be131451580b70bfe126a05bc015137e154417985c906be1324183808f034d00d601a88c5002a46da01ac3e71be600544df89bd006a0d6c16880b70bd2131451585e10e2a145c649878d07b60c7429582f31292322a05bc01506b6154416885cd06be0bcc58f813f27160b7c3f98c7e806b37cc496824b002a0b8c4df4015802a027405b8257034a08140fb80350fae17746154257816e0b6412b820b00ba0f140fb85bf234e05fc203837d07664cb40a2876305ea0dec86c425784ae09c43d785bf004909c616c825703e20f148d381f706860d5c287835884af0f9c0fb80b704ae0e2c17985dd05be4cb428b88390f1a20a43f3894e816f02741758df302ee37cc1388015016e0b12138cdf3078e0b6400a82c5004a07dc207932d107241d40a283b3035e02742f38271007617ec13d830b09ea0f848d381f107020e441ca8397136a17341ed81dd02c610ac12c836d06e21a5c04782490f36224c8ed820701724d621e3c7b50f66334a19fc6870a050bae6f9818926f6009400a8c2a85b30b643e982eb03ee0cfa175cc7f05b30b64175438b841603a412b437d98d21fb46324359802a31621abc01515790d0e00a8b0484af00544918015197502de01280fb0ed100560fb80b7002a0d0c0bf820b07c6168c1e283f903e20de404e812d04ae08121a1c7150029069e29385e70ac6069c18386e9191605147dc876d1999005605b81f7002a0d0c0bf82050b460d643f6835718050d661a180b703ee05fc00a82050b462ff41abc31d03e204b21a1c1f7067e005405b81f705e6))))) (q (q (q (ReplayFast.packedGroup 6 0x9ee2ba827b03f22ad213dccaf04fa25dc12a85750b5e261441c90751be632c413d8bed03ea0814694887518a509ee6f98cb10aea095465785af130a20e483a8a8104f509f66578291156a16bc13e8cb104aa15d40fa84c304090a460fc857484fb15d412a8caf04fa07e43c2427d8aea17645f68caf0b5e09542ba81f5063a081213dc1f5040909562ba81f9152609542ba8c3b0f8a308411c8dd7040a20e483a8df303f630f451384d11a522a044bb8c0b10ea2f1212acc3b186a095451387e9187a1c541738bc484ab07ec2ba423983ea15d211acc35199a1db4656417f82ca05da0adc05911c60b2a057c23506ae02bc25e834303e220041af835702b6118c17a81ed0a2e0ecc0a281af062217941ec817f0a9208e41c688050382279405280ab0a321f64208423986ae056c231835f02fe45fc2a4417f86220f642f2837b05ea07b428b83b3028a0d5c0bf8411078208e413c8255038220e441486010202121212ac411014a02b415985510a3108e61d982f50bca0c441ec817f082206bc1c68239100a083c0e089e5014a341428c417f835e02ac13d8e5482b707c40bf40af8bd60d5c11a80af121209f411d87630b36056c12a8479047e11ca12ac5ed06da08ec2cd827d0ec64dec11f825508d508fe8ff833082b70d5c05789090476166c11f827d0ec64dec11a85ed08ee132426984eb096e1e240a2883d117e4c54080854c815f02bc11a83b0815f007c0df81fd097e0d5c2f6937b015e11b42078789107220a46f9810105e6180424d40af8bda056c1db801f06ae4dec0df80af01b606bc1e282f506f605141a681c1107a201441683190ec64cbc20385bb011e346c1718291071a0f6428189391276240c4788351065622741ad43518de63c5c4d78f131e1e12ec33f423586ae0d4429485a307ca174c3ea81d703fa12fc11a817687cb37cc18541b187ae06c4443827918b90d661ac8b5c879b333c8868c6485d70bac5b842018b8e0804624439396261fa4588438b83f60d621bec2c5162d0d761e08ce6865b0cb41ab43598416469c1c9883486a3007c29443178b6a007a175cb5b0eda2cea16fc1f7078d06264fa9085030902c62d98467031102be057850701620e2a057c0af01560f3216cc2d9033a064c74742d99e0a065c74642cb8cae205a0f3c6370e9506060a28149156905e661a81450b7104f62d892c4823f1a0c5a7410183da179c2f48101027a2234070836d0302079c210811f02f2024208fc3bb0212047c2b9846b00ee164c05684bb1049047e8a1883f104e047c94782ea823f01dc28780ad0976047a0c0c5e902ee17a4047836d027a060408085e70596450c4218931028a16bc3e085750dd202441058cc31efa1aa40cc874f1f721a2c2b442cb8bd2023c1b6813d02021f040a285750dd23e6c1c0820a827b075c1d8813d0a1e056c08084bf0bce0dec1f282cb08420942165c0ad228620fc41384bb00ee047c5268d54827b179c048815b020233b40bc813d06b213b42f184a0852745b43a7421d8852081a0bcc4670bbe06e412c86f70852104c162413d8bce0b8c201810102b60ed41f285e903ae06e41e086d50802218412c81790a16023c00c84df0af604f4107821d05660df41f480a5069904062f382930a2e040416583cc85270404149850e843b0f0467885bf043a27ca0bcc17908b90a4e14985f70a510a4e08085e7052602ac16c42938202179c14982d98822103c165d37b01210a4e2f385e105250ade0a384648527179c14980910bce33b49bd82e30a910a4e1db81af020217a464d851908d605140e0883910020cac3da85e908d6179c171835b24c60a4c2648379062d04062f380910202056a12ac6d3079e042411f84650ed615dc8ce857282b717a40bb410186da04040ad852908e2179c08480db0766164c41e8833107e209c2d680ad059620040a285e7076609542658105052610840b18379034601dc08882eb098a345c1ec82b684ab179c08483e5078a38cc1bc825502c62d7c0d180710e4909562f3920f01c2047c03b82548597179c25d835d04ab108416c82e305bd056e2f3810124c609541e291a702b509562a482e30821040612a85290782179c08485e90da609f47198c8f020109562f3836d0a520ecc2c9883d105a09f43b18331097d040669d83e5037222340c091a702021d3c165825506a117b600f809c8bd7007c2d145e982ca179e0f8809c8bcb1ed43d983108bc70dec3c945e18e32024215bc1af06f60bd415b89848bbb32ec19b8cae8b9b3f3476581972049172e59d814514f1172621584250ac9171e100816915e916e661a8149156514c62da867889e74b5c51e44c387be4df2211c5d307be362c0ee43f187b614aa1f7cbb7177e1fa45de437d86fa07b41f543b1834a0db60f683c6869b05148e485b884df16cc4cd88e682fb182c0be42458b664702014c245005206840cf8ea8848b3acc7e7819d1ee908b65878b110d5e2bea0cdc22d0d66066a116c4c31939079638d89430a0e108c359853081e706ec07981e502a105be0b5816f15dd0796007817083171aa42c28395048234040278d0c82e301d40b883a7072a003435489f082bb07e40fb836d02b70fc417183ee824b08b40b28109219e062c092815d0786170c7338e1f012242c420386bf02b607941f84235813a09bc17a816907ae) (q (ReplayFast.packedGroup 6 0x461c2eb817a81331924025800113ee0a140b9809f017a019c20f8005048619bc335806f01f607c409483250556108404c80f7016502664fb866f0cd604a406e809920d503ee0b981a10139019e4fb866f0cd601bc24c812900ce027401185d7094a1384108896a817b0014121809f02e6000402589f7050a112c12d86490cde19ac03786a301f60b3c16a81a1013a04a409180cb017a1f2c1df8b4c824704a40ab804b024600a20abc04b0c92000419081c90466055c153885a8343175c324804b230e00044fb8285089617ca091c00103e204a486a8183075a007415381ce81f7112c3a4858d069a0d5a07ac58d0341027e07a8649009600044fb817305ae048c166809f06124b34337808502a203ec27080b10139048e07a82d3013e0c24000804b13ee1924337849523d60544270813b03a22c5c1df87ca81eb027c09180010c92012c35189f706120d74051866f00de47ac0f780f5004613840e880850f961a8427d41ef8002012c4fb86a3050a05cc04f830906ba12c422585f30139048e000864900961a8c4fb809f06120d74337806f042a47ac90080970246008c94081d103de468a1aec5b3092a085625987490b1a0d5a04fc001009627dc10a83cb0002012c4fb82850896001412d86490cde19ac0148001009627dc10a848113ee01bc011897f013e135c913421582e616c404e80fb000a096c0008649009627dc337866b050a112c28a85130afe0854014c02908250856051804b13ee19bc32481e106c608540f18545042e02141ae8232869b461c930421585a60d9c05141d189c212cc40841a18e9225ac1ab41738212000402589f7050a001412d86490cde19ac03781d102e606842398214834305cc0e880a50002012c4fb82850896001412d86490cde19ac2e6811d08d505ce0e88001009627dc142844b000a096c324866f0cd61a8c2368173076604248c6819f03420d34756446d83a20424000804b13ee0a14225800504b61924337866b0d4605cc8c6819f0332068420c834d08cb045474e434d839247cc318840b1392036a0b9c1d1021205ca0e8c001009627dc142844b000a096c324866f0cd61c940f4834d03a214541e5c50523d507a60f4834d869a4cc20e8c001009627dc14286490cde19ac22581d103d307a408e8117252107a60f4819f08c907a6756811b1d19074602589f700021924337866b050a112c084813f03a20ecc08e811b1d2a066423b41d183c207a48cb8607064105ce000804b13ee0a14225800504b61924337866b00de11b404b8023083e46040e8817308f100a61e5802888db01bc0258097004600044fb82850896001412d86490cde19ac24b846d08f30f2c240802888d70424000804b13ee0a14225800504b61924337866b00de08547488097004611e420584970902104c2358652890304e48f54479883e460426d81d123d511de0848001009627dc14286490cde19ac002806f08ee3a3474781e10842466a23bc46d1d5211ce0f09231232111b604b86490dde194c205846b8432235a232d33b1739118e2f8827088bf198422ec2710859106675681151d35104e01488450326065c7554411832e2f1c7e843b3876606849c3440f967a103c0c9819d1d6d103e7d58f79032e3ab2053c0a708be00d2044d1eb04e213fc04443ff897200d21f2ccad028e2b1a1e5c1910332065475743b78be6101c288856487673b740cc8eb6862f0c5c2da85a2876300b4313843b236a01e20ecc64122ad007e00f83e7041607641df83fa865b07dc04e401f8e32024404e801f065a14a21b6c3c5234d0d7e2cf841e817f02fc52740c98bae03221adc6cd040e0b1492f4351930a05146ee429b897e0dec0bb4015853615a4374808f0aea00547dc434d823a045c79742b396da045408d8efe84a3024404e424d87fe00d2125c173254d071e10c8e2e83832afc8f840f1a3ca1b444c8849d0b6a175c125403584a20d3401a8c83038231f41af8351190a09440788b9503ea2bcc4b68bdd150225d442382b318e103c61af80ab006a320c1dd85af038231f41a88c8504a2175c0788c7103ea2bcc0e3883920ea25ec54080e120de2f72078c251076611c40e08c7d051e00d464185af06be0d44642931b12ea20e45ee907507c61c1c4bd874d0e96038431b80f10dcd00d61b68aa306a23214128835f03ea2bcc2da81c118fa08ec5ca937b18e2249441c907512f642045408d2901c2058c5ee8c450e0e00d412641c186be0d4464282510762320c0fa8af303f22a8c1e585f7172a0edc05581c1107241d454083e517b907060e081c3028a0d6a1f2c25103ea2bcc1a88c8512f6420469480e102c6311401a8b4a879709441af83b119060b9c5ee824705d22e521d9c1f515e50ec61a887e919090d7e1af8a3486a30d446f98c7c86db07e4128435186be28d4173835086bf07ec128435b9822221463a43518e2a2f72126c2dd0e9a093443b8692869b07e455143318a9e051c7018dd6865715fc2c343198fb62a9c0558b9886230b6478842f989023de215bc24d251603e200ac015056e0f2a179c48308fe3e72159c83b0daa1a3c37842918836290420c421385f20f8410941d98e32076213ed13f211e258a11cc27b0472081213dc2550aea09ec3b681f9159a0ecc6eb883920ea09f460085d919a634a46338d1105d509f65408df319a5) (ReplayFast.packedGroup 6 0x157c93041f18416090c20181ed03e20e041e08e32848707c404e81ed07020b8c0d3835904860da47194263a34e082a120c54f09aa173c0b584d11092200c29641cd87be15e20e2c28d146e24820e0c54f148d061600b8abf030906d613282da83573fec280402b805601e20b9c1ef0426326a018c6870c7218dc31e843d006210fc31d8245236607ec6e881f901b608ac1f78715035600d40b941ab81b6049c7a0412f8d5e323201bc441206d00d619088df17f900c60188035087a09b431d8905006e28e47684037806200d42a5843d0c6e1a24305812f006e01560e283bc806f10f41318031120a04bc01a863d04da18ec01b80090c721a2431081b50532216487880670356102427285650a7a0154278844280ab3e347bc80551f6506ae21d81c1013904be01880350c7a10f413680090c6e18e47708ee51d5a0a6418984f1025e10ec0e082cc806318f421e826d0c7600dc00482630c6e18e434386890c4206ac22080311dc23b740da84e910b243c420481c1003d00c60d5824f2026412c0da885111c61bb482684b3231a1cdc01841aba05e40cc7689011036a0a6442888e30dda40d42598f651026196404f9039039a104201ac689249218ec31b91c10d1209043438637087a072c0d58034848314e490d41cb8f761ee420084cd07dd06ae31e843d001218ec31b86390d0e0e541d3800d1c4e090415782990ab207045cf40358c7a10f4136863b006e002413183790c6e1a241ae8021096a1ce423781ab006a40cc7688067088906ae80a8f61202e3b14088872110a900d62a5813f0ce2072c01a88370355072e03384451ed6416c376865710be0cec8768f41039601040e48956888b1cdc42a4021895228c401041c188761a2412681c10c6e18e48d94443831e3f82220cee5049e413a0e0c26d087a18ec31b86390d0e1a241c18441182e07e423880170382233c28d8a4700ce3b847728ead046a1abc1f6444188e218f431d863703f2036c115931700ce284221fc687003d10ee343843a80633b74809829910aa00c415f904d09663d9a21ec6890d0e18dc31d801f048a10f40f783ff03f628fa21ec6890d0e18dc31d801f048a326c10981fb14b110ee0fd801e8873071c209912120c110de21c843703ca078c7674439a03a3b2c1199026886f3b240e39020886b3f740f28fd4886703a463242e185c22e2a218c1e304663b92217d05303ca3bc220fc1e304663b82209c1e503a640f201bc00926ee00dc7684305860a2d821f6cab7028a0f2e611814715290ef682593751fbd0ee604f8a4687670fb466f801e875b074403381a8871f4cfc4c841df8e6e0032081c1df263503262eb85b3019225b4837870724c225a408180f304de1d34366878108bd0da61c7923c86cf1fcc0fe436582220454773430d861a3ec21b1c1c900510d7613887fc86af1ff42be4325813e0c921a6c4651d6d0cce79e8e93039e3cfa192c24d1da50c8e79a8f3f042a3cf2190c2e905ce2e0218bc32301e90c165a0879116e50c06392812901390bce32f875520e2301c3d542ed83ea027216ac57126ce2582169c9452272286c85a42d1891e1592167ce0b12990b362d181768597358c2298888857b02341098e92803745042e2801a85132dc41c08c66844f08a40f883c11b8211d41fc81fb1ba207dc15e8219044e02943a7874b0cba1a4c0d283c70e3202bc0d386f1107241d443e860505960bf421084f50512257c2a642cb88421ea20d9c55f03650aee333936885570eec1dc8a82850b17440b588c70a59012e126828500962282153d0450166418a03cc42f00f10a8e217928c854310bc267429f885e19fa01ac44700690a2e2228034850b112401a424f887200d2119c43b0069085621b8034842712ec01a41ef898e00d20f2c4350069078e219803483a710fc01a41d18aa600d20e7c4430069071e2208034835f10f401a41a1835e0a7a0bdc37f042505ce35481e482af0e0c0e340f1857603c20a7c43323e9048644784f28073048401c412380b20b2a07dc74305a103de18b844c81eb14c42f540e78b4a0ef206ec381049d032e162875a817b3ebc1798f0e817703944b740b3886200d204fc5570069026e85888ad0609007e00f835681330a6431782bf05da21bc43688fd11c6039a03bc28107820f8c1d6406f9fb200d421a8ebe80cf01dc01a404b8b4a074a002c04b0c920004037866f13ee0014335825b013e019c05180fb025202641508365054e02ec44b82ff266a0dc204cc09b0132000402589f7013e1924337866b01f604a403380a30f9607dc27d828b01b9026e000804b13ee027c324866f0cd603ec094806701461a8c06584990f9603d490584fa8133000402589f7050a027c324866f0cd603ec09480670146112c002806f0d46021404c809b0172125c2708599095e126407a409b84b6012c324841f01361f2c17e920903c60da40ab802881371924025841f09b200041508365054e1dbc44b8333005102663378649010a000402589f7050a027c33580fb0252019c051844b00de1a8c2c785810b12124c04d8023095202643a4858d0be60d5a04cc6490096107c192809903c6053a04cc3010c92012c20f876f05fa0ccc119900506ce0a8a033c09f02e6000402589f7050a112c002825b0c9219bc335806f048602f4033841f01320b3c16a8123013a))) (q (ReplayFast.packedGroup 6 0xb2e126809f205d0b1e0ed8be485730b7450e42a7861e0c3210ac215054e06bc0f1903e856f07dc1258221063d00de01b82ed1dda079481f4245848a3d1408b8ee4848b047408d8e988017091400542aba166002a121c24300150a6e169800a8193032400541b38366002a149c2cb00150a46167800a8407080c005428788c6002a13cc3b7001503c6078800a84df4afc00540bb8176002a131c32b00150986148800a827b04f400540b18162002a12cc26f001509562ee800a84a3207c0054247848e002a045c08b0015092e19b800a81ab03540054027804e002a117c96b0015089e444800a8443471c005420d92a2002a105c8e7001507f64a1800a83f7479400541f9a3ce002a072c0e5001507de2ea800a83eb156c00541f18ac2002a0f6c55f001507ae2eb800a83b716c400541d783ea002a0eac5f3001507262f8800a836316dc00541ad8b6a002a0d4c5b30015069e2f7800a834b1b0419741a38cc202720d0c1fb0015031e06392c8833b334c3c88c66832f002c0fc837f144905fe3dc86e91a1e33940c0825482ef4984005416582e60cec51f4129835a0b6a092d0df001502be0fc800a813b1a54018868c803f0efc19e400b8016007a01dcb6f23b1002e0bf87030015005634383348017002c04e82df024a00541c1820a802b005438c80af001602740928165007605fc37f8227046e1ddc0ab820a80771c6400a80af0016027409283bf007606942b384bf02fe17b4201820b070607dc1fc83c707320e741cf8165044218140bb850f25a21ad4094874e82ef096430287a905f9059625f803b034a0c2c2e9895f093d049600a803b034a12fc38c80af02ee04940b283c682ff1c6400a80af0016027401d874b0e9a1aa46f981a5097e159c105812902ee0b7c0b2c3590ab904a60b4800b013a07dc1e38129027e0d649bf41298b5e0eec1df838307f20e64177833904d61d8c6bd87c9014a249c094907501c20b32099d2d10f4d0056114800b013a05fc0fb83c70b5e05dc1c581a7007600540d2831d090d00561d9817f001602741c581a702ca100c0fb83c7007615540bb81a10a1e450c41c81330616176c83a800b013a17b44bd8421002905fe00585ed0a51005600a80e10f064adc1d5842682cb0f04131413380760692092c00b0659040632080a6816f119c2ed835a8123233c00790ac8077179c005c20b001604241b3800b034a12fc0488719015e1f04084800b1be600ec05b896f0bb605940bb83b5053600941e181b705ea05a40cb882f034606a409f81490a96127c2de84d70842147428f853b0b06445201dc0910e3202bc3d98df3026605941e3856b055616bc0d2817708060c2c25f85672636174c17a8839100a040c1c69075034e09e401d897a801702446f9810903ae07c40f6810100160f1c20685af02fe261441c88290616180425f400b81221c64057834103e20494084800b03f9054e94982928267042409981f103fa1fcc105414d84221d32099c0911be605340d280910e3202bc0b2814d02ee04240fe8d25097e0bd405b8133076a009414d8169032e20bc0d181a9027e05242a5849f0b7a054c26b851f0a3a1084956419782d21ecc16381a707c606c205bc16502ee0a6c29380b7034a43d425f414d81221c6405781ed02fe0f1c8a1830b097e20e441486010202121a092c34303e212f206cc393161d0096092810903da0834005896f03f209441f585d107aa168c1f9819700e20f0c08881db108e22f40f583890b7a00940a681d4804b07e41288109024a002c4b785a307e60f540f683eb032e174408881db108e22f40f58389045e06742de81c903da0494084820d0ae2061c0fc82510b4608bc033800b078606dc04b889912fe0bfc47c86f5027203648858d4b00ee0094157858b213108360cb822f041a07241254251845e04940f687f3030e09440e4820c84a304940f687f3030e065c125c11d022e3c720cbc22f03f20424092800b12de01c40f68163032a15bc2d0819707020d8c798422f84961fcc117424b8a9607e4084812500ce002c4b781ed02ca092c1f583f307d217441a282f70711092e0fc81ed024a15bc0c380670222047400f868b0afa3d6a0a6c14d039225fc392422f83f2082a106c071023a103a0cec071060246340e4818d833a0576088811d1ea50496210806680170f0c08481f904a2049400587c106d2469c1a5815c824b002c0fc8165021209441e187c106d2469c978815d036e170c203863f0f724dec15c812504c208342b1818d0f0e46343ab91ea841b06dc1e192f10b86101c31f87b90f820da41f083f904a208bc14383a10d7e4dec0f68773049623cc10680d9056e1d342b882f306ed098600c800f04c10da61288719015d002e2e181f900150d662e9830a86770ffc0b98a58837b06f40dd8022842b415c81b8215209d0bb6176803684f7284c13d820486431a54018909285db074c0598ed8837f06fc3f48a59147e0bb4190809c85db02743ea85d3145a257c2ae8d29148e289c423884d066e20ec49b8a4f0f52249476082fd14221bac3a5874d0d86047c4ff41bf8fd2296417689e707be02741148a3f0b5a06fc513937d028a293c19b8a4714261ba4047827d17be3ec4354847b0e961d3c7d3863b0c090c860fa89e68627422492d42cd87ae196a14cc18f1e3d04de09b89d08487) (q (ReplayFast.packedGroup 6 0x137426c8564858f06c487142a18d72326a14fc45108a63fb47f18ebf038f1cec0e3829f11e220640e3811d05410b0e1d28397047a0cf215ec1c914610ac60af890d1609030606092f480b73cdc7a38f2d1e3e3d3431a805a85330b6414c41ab812a06aa14cc31105323a520d5c54f0f6e3ed40d58f5482870ac40a142b98e9a167c48a8667058a003c058841a81670c8c16981af01663ce215bc213049a22420a1c14314210a9e16189ec852f093451f40e78a9e039a13cc3170555016e328867722be016a02bc06300ad093e4318dbe825713540a381c30b5204aa11dc18f1f5a08cc7ce420388ce07ac1a741ff9b1e02120b7c16f18ae05a458141f5886e013c0ca8cfa83bf0a9c81441a7834e0f2a0e5c73d1f59069e183814907d9062e0c58a60832f3f6423d8fe2830b07040cb8a131f71031e24892d6812700cc2b2404f809e340c0f18cf6809f071c0f28e30806707d40d0820312de07c404680c703fe02bc0eb81a703b6013c0038093010e1d342be8915057637cc00b8725006605ac091c2df086a08cc0e38fd08127024c9b4818516dd024e091809305bd061646a93690576119c866817d09de1482027c1df03e2068406381ff015e075c0fa81db0d52013c2c7859523d6002c04681cb00ce1c940c280930699072e354874f23f5013e0ff86a90e9e077c10181f10342023406381a71c0e05940e5850902460b740278ede83bf07fc06381a10b2e0034354874f1c0e077c34c8a58840707c40d0808d004e07f435484ff034e0f1405781f503b609e444287b9001a47ac09189ff0b9610620ffc1f1015e07d406381a103b649ac31b808d0ffa233c8e0801703a71c944ff41cfa6f608ec06d418b93b606fc52f40c7834207c404681a703ae056c90e81cf03ea019c06384150ae205940498eb6818f06840f8808d034e075c0ad921d039e019c057850d004e031c9208007031607fc0e98d0283ff13f40ed85990f6241f20e9c04f1a1d031e0d081f1011a069c0eb815b243a073c0fa80670a1a009c4b7936d048a07fc0e98093009e2b54003898f109223ac41980c7075a0e5c1bc839f07f1074e76f811b1d2d073e0f8874f0b3e1d343549241001a1c940b384270835059e383906482b706844ff413d8fb60af2091c06713fd024e5b0816b15a901660318058810f1d3c3a686a9001a109a02ccefb00af24543a6405580c628c448a403393d627a40df89c6800f001c019841f085d001e0198055000e015c77080b303923baa02bc03300aa001c12781e50392412a02acd0703ca3932003c05500b2235476388cf000e05dc1ae8ea5120a3af402b8ee103d6198404e85c90e321d2c08a82bf09521c0c2cc84d90f4a23ec039405982ee19840038a31012501560198177000e07942a58661077a07ac0c78faf013a00843a54033800e015402c8033041a002c23381eb0352123c91280868067015401980599cd238d431d87808067015401990430cc2016425480938e96027202cc03300b240cc2098055208624147eb81eb000e024c1a78123031e00847d1412380b240cc0e484128127001c087403383d6016402a80070066024c09e912120a6074c21c810f83924892049c007115202440ed90530b32074c27e9060806743cc02c8055095612a404988d51152024482981d320c2143497790091ee2419c80c90691f7a048c83d80328127160402c8055085205dc9ba81f525de44847de818f1fd5016602a8ed71de218ec02c84170836076c00788cf03ee07d40ea40598c76341c003820b0162011420e84fd0419015602a8ed700b23bac0d78ee080b3341c338800700b214f403981c91dc228c439d8ef70e8a150c7fe40599a0e001c04988d51d8e341c00390f325de22a47618eb103b6143427e81eb23d63be42cc8ea5006612a4428815b1ded01560e3805902ce015446a810f21e64bbc45481db0a1a13f47d7818f038e073c0038e4d202a002482e83bd23d600cc3338f6b10a2416c47182c8821f001c0874055838e073c00381f50a66015472680b080ab4bbc20b860b00a9059e0e381cf2095043e7268093810e13f40584087841602c4022841d0c1e182c4c684e280b3071c819403d88b2193a017c08d089e018c04392c1007a00bc77d8265024a02647a98f8d1f3a3c3c0048093021a0afc02c81671ee502660b28719021e3c3477e8f091e0e02cc08a8099057e3c4451f8f1503ea09343a182b8821f1c6408d8a3f08fe11f47d18f8b1efe3d443a18059052e19547d2402f9f063eb47ab8fa11e26043c0174199856e066403882fc83330bfc2a581a104060b1c180809f254202bc0cc830b83ae067e57f837907060e046108c53156a32c40a2926483330684031925b089e067c0cc42038a9606840e8820312dd0c0615b81a1011a0bf217fc2b705fb0bf482c81cf1dcd0bf60d781d31de90ade2a582b70a96083215bc1a1056e023449e826d00c6066492d819f816640ac0cf8fb2856f0bf415b82fe85fb0bf482881e5056e410217ec2b705f90bfe7778edb01663b9a17ec1d3049e40e215bd0ad001e233c15b81a28333408c0cc819f1fb2180c7d4402f8c6a0a5c017409988f6026217bcf9f1da6063c7e942f38cba0272176c59f08350b7e75b8eb503c63aea16ecef308623b6216dc06908b900be23e802e85a73cdc0f18f46859f4bcc373869f26c5) (ReplayFast.packedGroup 6 0x4f404840f1834228fc0788a10820305d43a640f18342001c35a8a008137464c3a181008037017c00d808d034206b40fd827903d6094401980f1015e07f401383c507f2073c04782090eaa0f8415380951e36094c7468f0f1e123c2c08e8346811b1bfc330874c803707ac128803303f6023400d86150c16184c0e281ad01361aa43dc8027078a0fd400691470f0d006e0fd81ad03d607f401383c507ea1aa435f801a811b07ec0d681eb0df21bfc0fe8027078a0fd4354801b8412003400d405f83420234229805e82f706840c5405f8342358c046805f084207ac1288455089e10944528d770a4a049405780d5012227fc0d0896f1be606ac0bd82b105f207a40a38a7883d32ad45f68aff196225d465741ab8e321ba40d58b5a834b02b455a405f8342433c046842100bd02061cf875280f7020403d8022832f06ec11b86cf0d8606920b7c7a9193605bc1e6819700e5079e051933507020dc20c7c7bd09c202c20bccec91f26063c7e5417583ce480a0a8c7b9035a01520a7c6ff04f104e62a392528063024c018856503b60d3c09c8598816f19840d4800b08ce1d0c05b834e82730b2430241378e7e046c0a74123999e090465641118ada0c9a07cc75503f1035e3ed813681a3296452780bf05061ca47f840c988b602e60d0808c812f1904108408987ee0bc203bc1bb00ea02e40b84069827204ec1b8405386f20a246578bbd18020bd489f83e3050220e40eb8c5d040900e629f81868027025c0d080af03ae004c06d8abf04fe035c2028ddb06460f041238281008a010c5198b6f1fee12cc2778039014e072440d915d011218fc0348591074a088c291801f02fe093c319807700a6063c6ca8d91023a0ec203bcd83062205e2034c0f305020f040348076811303cc1f182c506fa01a607c929b15b100e608880138966054424c84670352075c05781a103d6148406480f300d2468c01c801301a2048c31b878123d6022413141238352054424c80af03ae07ac23381a10a42032407980690072468c00980d10ca62c5497a80a7011216441d287b90f7e3fd4291801f02ea108429f804f024608ec0bf41758f72075c05781a105aa25bc0bf824f02ea36d46c1873b02f105d63dc816b01b1022614391eb05b6022406a802707a103460be86610f72009c04480a680d30f8c03482a521c203420a8c46703ae02bc0d081eb001609640228151096614820a8c0f30802054403b813b016103461f181d703420f04068913b0d9233c40a8412983d6044422882208223075c05781a101b6005c55f8ddb06460f040b08247227628cc40d862b01f63fdc03b84ef253603e44d641098e321cf43958f3f05e63d0a05dc1ad01aa090c5728c0317da09045f94029844e0a4c06a8421250241944bf8159005100960f48025017602bc084809119360c3c09492f507ce0f041fc826d22a2350c60b40bb822204240488c9b02520f0418792a107ce0fe40eb8afb084202ec0ba816b06c20c420bac1d705b2080418841118122326c1878111004a0424046809102e6326c95080af07ce2d4c09483c10c120fe4133838316aa29fc1258175011e072a094c0911936045e1748b9e82230094084808d012205cc13580af16a6045c372822b061a044208bc3c1131104460488c9b17461fa45d0402583d2024464d8129004a1d0439b872b1dc203ec7714025825204240488c9b004a096c97a80fb0e821cdc08b81111e8208c47b5425b81220c3c64d4231802e036c0eb8a33232104a60488c9b03ee009408487410e6e1cac39e811720a641545fa8f3f16de1b9434e81d7054a08c46ed82d7025107de3a0873d1dbd07d6321825b266a42fc8c9409183ae02420f4c1a1147d019608481e903c60fd41fb82d900ca22641aa822906c203541be86e90311078e207811b053102460488421012203540578df3035d07363928109015e03540b6415d82ba10620d7cc9f155a32346508afb039a3242099c383018606ba048cb51026602440d092af036a1d340eb8166836b09b40eb81b481230684099809104960c7c0578b5116a602641c182d3210e0c4c0d7c3bf07f20e641778e4b127e46543a64099815e2d4c51f808f02ea04340d7826b04ca02620d7c0af16a6043434c874d005e06bc0f18d91057a3e7a086cf0f021a3d4a099c091049602bc5a881330706023c0ba81f5034228fc033841883eb0244057824b16a204cc1c18175011e068451f80671d5a046c74681d7064504ce5a881f50d0600c41628091049602bc6f981d7034228fc03382ed06461a6416981d7049602bc0fb84b30e960a1c0ea81e9011e08a4843813316710bb651f872502da036c20c897102e907d6048824b063e2d443a6874f014e199c354937503ae003409182ed03ea0af2176c38115f605a4626409181222d420dac2d31abe0f8c38381b4812301f404888cf0ffa3bec05781a1062e28fa048c8d50e9a199c15d837503ae09d40918381040101f646a90f305da024403e4323815e036c4b68dda8643076c01981d4862f005c39243118e821cf47ee430f99421fa464f418d831a4632186c32105e6150a180c6af15990bfe566878515250bf656682df8fd22b3a16eccb10fd232ba09acc4d0f223282020c13526a645c4020812485b3075c0c342d387360f720cac09f049a407c0ca8fd280b7049c02d8f248593)))) (q (q (ReplayFast.packedGroup 6 0x68402e8063012a015c0e480af16a6139403b831300360094126874d026601d451886e91c5238f41098a12812b017403b8df3012707ac12880af004a0b2c109817a80af015c02e40778342113a02ec74d012613943a781eb0d52003404a805d018e01dc0ea4095814e013c0e48a310ac9024e3a681eb0126139404a874f063e01dc110409589ca031c3a7407783d615940e4906d00364b2496b800f00ee4e441ad4093814e07242728565012212a43a64091814e02447248e4724490246048922519f208cc713409199f608cc714408d94621d32042c1e71149020e10781de80ab114c02a407f88a6054203ec031250901e601d822480e7467400d406f81fa006a036c0ed157901960dd818e80bf17dc123405d83b643ea029c01b0d290146343801a80971a0c00d403f8daa1e3c00d403b83fa009c3b9863f0d7e006c08f814c806b06840934033860e023c3748033034e00ec55782ff006a2b2201dc3070066069c374808f007608d4173803f05d22ef201fc30718020a3c029881a80773334012803589823ec2019c033006a16bc01d812d007e00943578b59047e1824628403f860e04bc11a403b876a0c1c37082350fd232c438a83d2806b2ad4019c1a1007600d401980a912de03a416f8ac680670094019803b834200d43b683b504fa0444012896f0d5e1ad407483ef0c122daa01ac035153609f401286af18c900d62d3876d02920ed42e0837b05ea00944db80338d5e2b1a018c68b003500b60d086e50d52036c2a58127005a326c5638bb70b5a249441f883d10e222fc1718bfd0e2a07ac66787b5006607b40f88cb9195a04ac26a85cf07fa039c01840338342326c3dc81650912122c1268461195a00342848026805b1b94019802d06f20f146e080348067068409386e501b6152c0f681f1022e13041748a8317562e9c2d6812b09aa070c1fe883d117e00c62a5814709ee1d8c07a808f132d00b60d0812702ca045c033854b05d22a0c2d6835105c2051c39e804a8057068406b40058342119c0d481eb084210ac03381ef000a4b0467c8cfb244a0752002c22f0cce119c0d484a311a21aa410882c5001a137402e4003856206840c387a91fc600cc527803100763afc00180050056004c092402b8342102c0e08fe908ae071c7f6400583d6373c6e6819903ca3fa41688fd8800711c40f58fe31b9e37347ae90d10006066448a81e51fd217242478fd88007014415188b3117249f440780790056000c0168fc701d63f6415f80051f9100ee3d48187006600c40f5803b21a2199c031842d08a6088201dc1a10f52061c6e78dcd006600c405884670352293c009812511a245ac01f8fe9255e44dc0e040318342061c3d48a3f1b9a3f8c0188fed0e7e29643a6870700763f6409b8f2100263d7405192c31f9100ee37f8707113e167c042803701aa136415c4037803603341af8309001e2f5a019cfe30236045401940318f52061c7f1803100be00ec77d803680bf3f8c345807d1df601ba01dc1a1234900c60d087a9030e3f8c00d803114b2034439a91dd00e500c60d0801b0d2a061c01884c1019205bc077803b23ba091c14940318f52061c0188305006d010609a8c90806f3afc089811900673d740098f2080631ea41828fe280530684516816913cd006e00d87070e9a00a400d87070e9618dc9354029834200a40f5825100361c1c190822103aa089c2c281b1250a0414009896d07c61d2c96886370fbe1a4c58d842108aa08a4047806513fd00a60f58251003625b4019401f959a051c657401b83ae06840f5801f003606a423386d523824804290874f0dfe47e422b820c8037068400f80290e06058401b801b0e2e10040f584a908a2043c018401b834200dc00f802902c202343a782370f7a006c15e8092803700dc0f6874f003e00a404681eb0952006c03681c9032d006e0d080290966006c01b81ed12de023400f874f046e1c0c0b083c1015e017c0bd8725054a21ac18287a902be0a7a01bc1a10052017c0f581d503b600dc053874f096629bc0e94037834207ac0ea81db04c6007c0148703078202bc046801b00be1c5c01b8685074612cc210896f00821ba40478b8507420b4c2a28385030a04e40c6918d069a064c0ae40418036017c00f808d015e0f04014870303d607540ed8717006e08a40d08703096610843d4830513fe0d940e6818d1d4d00de0d081210b3a1a4c01b863d182e0abc0b692c705d500a60d08041003e1d340b0845103421d2c00f83c10e9a02bc1138129084a419489d8029055a0fd40a9831b0105010600f808d0e9a1a4c367874a803f006c00f80338dfe18543a6874b0d024bcc10e8202803f068400d805f00fe0834233838f053600cc04886f90082007c4ff404183521b342cf91c0803f083401981eb08ce06a405782c5010a02c48a0875f0082007c1758095048a004c0ae40918342083405781eb21a21d34228829080ff0684057801b00be036c03f81770b0a076c048809b044e1d2c83292810c6e05640ad86930842019204dc05f02b6068405780db09661c92048c74d01361d3a03fc1a1015e036c02f807f0afa074a03fc1a10036040437c80af00be28a40488685058a02144ff81a1006602bc06d801b00be07ac03f872520ca12b494081c902b24b4c8a08599048a1d7c00f827a8123068406d80f100ce) (q (ReplayFast.packedGroup 6 0x29643f48a5e8013119c0d480f32449000e01580af001210840f581a10036000c16c8609070200240188073045203141b591a703ae15c48fb808b002a1ba43a6866900d60e440c48207006a4a6413b8071075e0b544b781631be6062c0d781e904f60cc478c818100c500560018009003606cc1e291a705b1000e0f580af0006008400480730062227c3a6808b00fa1bfc0118015002e08a4004803100361fe49708060802f00bc00ac1eb0012022c0398003015e00c43a686ff004601f400e86a9001a227c00b8df30036023c37480372236181411b8643051a00542c8813b011201841f08068802b07ac004807300621d34001808b015e023c37f80230dd200dc302864300fa006400a801b200a114c5eb4037a4424212011c2790412023c2708f80800702bc0d08003004200dc06d801b001200ec03d802300360e0416992fe8077000c010800900621d34039801b0702469c8848277078a07d201bc0030c12006a001c03703d6068400b81fb12de008400480730d52022c6f9801b03ae02bc001803f0082067406f80ad1af61d8c0ab8238806f00ac010800900e600c444f8015003600dc9a180a308a609ca01bc02b014600dc004807300621d3400d83f5029e031201bc1a103d6002403986cb0f721aa400680150392005c0458df3003600dc90780af007e073c01383c50e4a0fe403d80dd0706028488c40378012008e018857c8043006c19f800900621d34039821100ca002403e81eb00360cfc00480310e9a005c00a844b08a601cc03786a9001a227c0e4808b0046119c0928021010a09cc13a8043253200be1c1801a805701f4004402383d6199423380ca804307ac1d28978802b07ac0d080091be6005c01187a9004207540d8825112de0884045803100361c64039874d012e084433380a70c860054038807d0146018406d805b0a9e0c2a011c021002e00240188df300361d3488d91a7070207ca010c1eb004209440048221003601cc30492d0804307ac0d0860f03aa06c400b825112de0024110808b006237cc3a68707006e029c038802503ae000c0af803f01a606741dd833103d1005e2108009834207ac00d8023001206a4110833f002e092c0108609234e0e041f08229071e0e441cb86e917be00ac18a81f3049214d40ff402b8352150429b836f08d20f22010c021002e092c01581eb00ce00840eb801704962bfc00d8009067e030429382210a96008c0578255156a067c6298cb10b5e05a41608d2907b2174c610884726fe20ec09f931b05de08645d3402b8342291a00bc0590036005c8d3838107c20e44981801b002e0e0446a9108802f06840f58df3001208842b2802312de075c0c3803f02be019c1a687fd010d00260d080af03ae006c00480db0c12005c015824b1be600fa00bc1a10046006c057800901b618240eb8abf002e060c0128b5300ce084c75b802f02be25ba017c1a1003602bc00480db0c12075c010824b15fe05a462940098012092c017803b00b21c9201fc1a1007d00ee6f9803a807f02fc001403b834202bc011818a805f00241258356801306840eb801b0056002401781b5255e059c3a6402f8056019c0108023015e009410981a51d2500ae0d08023015e008452489d5037e37cc525400983420c7c01180af03ae008400d869900ce1c940128313042604cc004802b1be6067a015c1a10e9a008c374872503ae020413d821503920152004c1a100461ba405787250626008400d826b04da00240418c20804707ac0d0803b26f600840fd80af00560c64011804b04f2023c33881fd0d52003400d83c5234e09442b281ad039e01e43dc81d7007209c4392826d013200bc159821303223c72015c1a1004200ec523402383d607f4354800d04a200ec2b287b9035a0232010c03f09ca00842b28df3041a024a010c03f00ba37cc04981a100ba02bc01080db02c207ec0528df3013e015c0258051058a19c40e49225146211843a580250d521694126848d11562174145806702f5008602b805d085601d46f9803f009601441628021050e024a010c05d1be600fc04981a100ba008405784e50626015c338802f028e052400d826d085601d40258051058a07249128a310e962a4c0258051003609e40618e42804307ac02e842b00ea015c0258051058a02bc272801b0046023c13c8047009a00ac0e480210e960b3c1c182d3210d00ae0d08725147e027c01f8057003600ac1928269032901360238057009613940578023011e10ac03a8051058a12cc143817700ae012c13c805d1be60144272801b0452285c3a590b90f4e055c968404780ae012c27280af0046023c13c805d013e14fc3f28131008e00ac0f082291c5500ae0d08725028603ec113402380ba37cc01f80230a7e024a011c1a100ba10ac03a803f00ae012c02882c5015e006c03f9117050e1c940118a3f009a087c126826904be086c34d837302f23ddc7d48f0d069200aa03fc1a1013e078c14b82f68047068402e842b00ea027c01f8057009601441628725147e093417b81c9244a28c423786110606008a02ec1eb034200fc02b842b02e202da01fc1a103d6015c02584e522424ce49a381a9001e00fc216846724020e3c1ad405783420174057807700ae049400586d504ad018e00d81331525015e0d080af00ba2d4c04a805700c61d3403a807e80af) (ReplayFast.packedGroup 6 0x152c0028009195e2d6c5f685af01160c745d38c210c1203e40ab400982d617442958387016900160008073002a2bfc5888ae515aa09741dd8ae9022201ac1c18763130601fc5704003800201cc38a92a10f1a001c00a8471000a01640018009010a2c445728ae91af60b943b18ae102ae2b52004c00100e600542e8816b00522fb460083bb0169001e00a8a8b156a0fc45344005807600c401f4001803607b400a8001000a02ac23381a90d5207b400381250012003400e40098c46013c048400788ce07b40ec92c909320124008800f0012001c00e4009a0da164416180bf00ce05fa003c1b900c200240214005815e0004002801b005a1b1c0f68015012a075c072805f000e02e404b80ad00d2182405b842900ea028c07b87390295001e0028001003600b41e7826f03da0054003809900a6198c1a9931e800f0014000801b005a017c07286c703da019c00a80951dbe10a403a80f71dc6023c39180c11d59001600d81ed00ce000400a92d7012a009402381c903ae14f4950800519f233ec7688a3104e209348c480c6800b006c00a81ed012a000c000807b0132011c03192d70172025c056815700262a4c610814703950006057801b039207b400a8001000a019c0058007012e02b400f81fd0049007e0098095002a02f40c0801f156a308402c82ab1e6a3d0435789ca803f00540c0824d014240cc54986af0556007a009c015006e0104050803a800f025400a80071da2004c01b824d0081004e38e872f1dc6029476f400b803607b40338095002a00f48929121000e3ab476f872f01810016233800b2402489402285c903790006000801b03da1ee40338401002600140058051047a01dc82f4013812a012c01a8d328003006c0f680230f720e5c1d48001015e00e40098095004a34cc15a80868047006c0e481ed00aa00cc04a8067004501560e481b704e1008e01181fd003607b400a81d7002601a4037806504163a4c0ac8261261a0092011c02301c2006c0f68715099602bc00981fd214a002404f803500fa0254033807101063d0201cc1a90067004c90040238a7e006e21080ab041a025400a8177035a06c4012801b014e4b5c447800706660164180803a803708340bb81ad004a06c42158095002a193c8e880b300b20b2c55a40158496005410680d503ae019c00d8013004608bc026803f0c460aec0b5809a8037049400d9275004d008e0098623045e019c05281f68037082c09284fd003601e40409311045d006e25380c2802b005407280af0e2a0094019801b00b200a4545401b81aa00540728715004a00cc057801b01624a8401c8055015207e4304802280ab015404b8006803700a400d4055812a042201cc0950096011c7a0872f1e7d00ce057803b0062016a00ac0d500ce025400a80af0066015402b80370076016401c805b83ae00fa01cc05b00e100ce06a801503ae00cc0148ae4806700a45f38c03151600e43f48b810056300200ac1d7002a02bc019807300be00e45d540338066027c01c805f15c100ce0e8806702d600cc01c8bbf00be206c04e8379107a20cc049403382d60f8c2118379103600e41fc83c500f90056033803f00ae01340b584d103a2108c42383791076206c05780c50075000e0018033002900b600a8003005900160028014818f07a400a40c580060a82061c1eb019d030600183e4817f07ac16340b7821a0052058c003061902b60d083128157000c0d140a980063fda052c00305e5028615b8014813f000c06c409d8552005204dc34d00290266001809c812f06845a94095800605cc00a4093875a0052046c1030029022e312801481130a5400a406780ce0052043c7db00290216001822c8107000c0cd4081800605f203fc2e3002901f600183ee80f7000c5b7407980060a7203ac00301fd01ce0d0896e80e3254c00a406f83424192035c1eb05f501a60d08d5e80cb0684940406380060502030c10b00290176055801480b7038c00a4059815a005202bc003199d01560018bfc80a3000c666404d800632e2025c1a101b5011e00186e4808706840834041800632b201fc003161d00ee0018ac680730ba400a40378006326a018c0150342000c0728715199a2ff46ce80e307b620e483a8853059a10cc4b7402f850a22ea015c01500be03940148c030056279441c8b2f20ea18246948bd2805705140a38bc5110a2fb2014c2e7002900866108b5b02aa2fb200dc79517cd00666888a8a802f000c0918b0e802b068400d81d7015e00a400a89e703fa009c35487630032293c0d9824b0006068400b8165147e006c5238021049a051c27c88bb118241d44388d29091228b4093860902b500660d0801b07be005c51f85ad26fa090400c40298342276a00dc1a100362982011c1eb0641006e00181a10e2a288400b8a3f01ca297c2d58a59015e276c950878d05ca284400d8a27130a20e4414815b0c1228b40eb87e713cd00860d083b8803b119c0d49224802f005c0d0801d01d2293c0d081d713ce039452f80af13b616bc38a801b14420c74513401d834229844ff836d0029005e00b81a114c2075c0d080af13b6039452f85af25421e3451689e700520f5c3988a27003706841df83e707f627fa00cca27110a291a00bc1d7002e075c01487d5007e000c0d0842103460c4452c40178072083200ac0030342))) (q (ReplayFast.packedGroup 3 0x1c00180050bee009c3b180e5035a02bc0bb854b002a00246588ba709a2211c41d808900fe0604010400989aa00bc1934007800600142fb80e503ae000400a8b05197a01b46548b6117560f7c2e985a900ba4dcc046883917e641d468882b103b9001600181fd03ae06b4057800102ee00b40028b05009a01b40158c90800b000400180e5002a075c0d680af002e05dc0fe802d00be159401480ba800702bc00181d7000201cc00a8017000a0bf400080730a9e027c2e8800904821e34669825d0776257c61e811118d21d8c2738216800b005416e4003800201cc00a92a10e2a1e340eb8007000600940d48467041a) (q (ReplayFast.packedGroup 1 0x75c07280050bee001c0048ab514d22b3c53c8a8309aa05ac1ef852f01be01fc00c4009800e000c00285f7004e1d8c0eb801500122bfc1948ae08013) (ReplayFast.packedGroup 0 0x8015000606b40bb854b015e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39353 : (runProg 6 (evenMask 217) (s39353,get4 s39353 0) p39353).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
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
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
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
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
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
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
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
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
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
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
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
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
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
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h24 h60 h64 h76 h80 h88 h96 h99 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s39353 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3328,(R Z7542 u104 104),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4797 u20 20),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1733,(R (R Z5584 u60 60) u124 124),Z1733,Z1733⟩,⟨(R u49 Z2497 49),Z6436,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z183,Z3578,Z183,Z183⟩,⟨(R u93 Z1070 93),Z5098,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1941,Z5785,Z1941,Z1941⟩,⟨Z2660,Z6684,Z2660,Z2660⟩⟩,⟨⟨(R u103 Z344 103),Z3816,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u93 Z1293 93),Z5298,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2166,Z6006,Z2166,Z2166⟩,⟨Z2820,(R Z6893 u104 104),Z2820,Z2820⟩⟩,⟨⟨Z557,Z4334,Z557,Z557⟩,⟨(R u96 Z1444 96),(R (R Z5428 u60 60) u124 124),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u109 Z2315 109),Z6171,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z2993 u124 124),(R Z7207 u104 104),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3388,Z7691,(R u65 Z31 65)⟩,⟨Z924,(R (R Z4823 u60 60) u124 124),Z924,Z924⟩,⟨(R u103 (R u99 Z1796 99) 103),(R (R Z5635 u60 60) u124 124),(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨Z2522,Z6520,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z239 65),Z3653,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1127,Z5153,Z1127,Z1127⟩,⟨(R Z1973 u104 104),(R (R Z5815 u60 60) u124 124),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u113 Z2714 113),(R Z6740 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z380,Z3861,Z380,Z380⟩,⟨Z1341,(R (R (R Z5324 u20 20) u60 60) u124 124),Z1341,Z1341⟩,⟨Z2186,Z6046,Z2186,Z2186⟩,⟨(R u24 Z2844 24),Z6930,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u12 Z585 12),(R (R Z4458 u60 60) u124 124),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u93 Z1493 93),Z5479,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2332 45),Z6218,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3044,Z7251,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3456,Z7752,(R u65 Z66 65)⟩,⟨Z962,Z4874,Z962,Z962⟩,⟨Z1837,Z5667,Z1837,Z1837⟩,⟨(R u113 Z2554 113),Z6564,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z283,Z3712,Z283,Z283⟩,⟨(R u24 Z1155 24),(R (R Z5184 u60 60) u124 124),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2046,(R (R Z5863 u60 60) u124 124),Z2046,Z2046⟩,⟨Z2763,(R Z6798 u104 104),Z2763,Z2763⟩⟩,⟨⟨(R u12 Z460 12),Z3991,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1360,(R (R (R Z5360 u20 20) u60 60) u124 124),Z1360,Z1360⟩,⟨Z2225,Z6084,Z2225,Z2225⟩,⟨(R u64 (R u24 Z2860 24) 64),(R Z7011 u104 104),(R u64 (R u24 Z2860 24) 64),(R u64 (R u24 Z2860 24) 64)⟩⟩,⟨⟨(R Z692 u16 16),Z4718,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u96 (R u93 Z1528 93) 96),Z5508,(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨(R u109 Z2364 109),Z6274,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3158,Z7285,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3501,Z7818,(R u65 Z117 65)⟩,⟨Z1023,(R (R Z4902 u60 60) u124 124),Z1023,Z1023⟩,⟨Z1871,Z5700,Z1871,Z1871⟩,⟨(R u113 (R u99 Z2604 99) 113),Z6638,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩⟩,⟨⟨Z300,Z3763,Z300,Z300⟩,⟨(R Z1199 u88 88),(R (R Z5219 u60 60) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2128 109),Z5960,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2782,(R Z6858 u104 104),Z2782,Z2782⟩⟩,⟨⟨(R Z511 u76 76),Z4182,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1396,(R (R (R Z5405 u20 20) u60 60) u124 124),Z1396,Z1396⟩,⟨Z2279,Z6132,Z2279,Z2279⟩,⟨Z2942,(R Z7099 u104 104),Z2942,Z2942⟩⟩,⟨⟨(R u80 Z755 80),Z4772,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u96 (R u93 Z1580 93) 96),Z5550,(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6384,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R Z3259 u128 128),(R Z7374 u104 104),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3352,Z7552,(R u1 Z11 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4803,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1737,Z5593,Z1737,Z1737⟩,⟨(R u49 Z2505 49),Z6444,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z190,Z3591,Z190,Z190⟩,⟨(R u93 Z1083 93),Z5110,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1947,Z5797,Z1947,Z1947⟩,⟨Z2670,Z6696,Z2670,Z2670⟩⟩,⟨⟨Z353,Z3824,Z353,Z353⟩,⟨Z1309,(R (R Z5304 u60 60) u124 124),Z1309,Z1309⟩,⟨Z2174,Z6014,Z2174,Z2174⟩,⟨(R u103 Z2827 103),Z6904,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R Z562 u76 76),Z4366,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1472 29),Z5439,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2319 109),Z6184,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2997,Z7216,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3401,(R Z7709 u104 104),(R u1 Z37 1)⟩,⟨Z928,Z4839,Z928,Z928⟩,⟨(R u103 (R u99 Z1808 99) 103),Z5639,(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨(R u49 Z2526 49),(R Z6540 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z256,Z3672,Z256,Z256⟩,⟨Z1139,Z5159,Z1139,Z1139⟩,⟨(R u103 (R u99 Z2015 99) 103),(R (R Z5840 u60 60) u124 124),(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨Z2734,Z6748,Z2734,Z2734⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3874,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1345,(R Z5334 u20 20),Z1345,Z1345⟩,⟨Z2199,Z6058,Z2199,Z2199⟩,⟨(R u64 Z2848 64),Z6956,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4510,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 Z1497 93),Z5494,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2336 45),Z6242,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3048 u124 124),Z7255,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3463,(R Z7797 u104 104),(R u65 Z70 65)⟩,⟨Z971,Z4887,Z971,Z971⟩,⟨Z1844,Z5674,Z1844,Z1844⟩,⟨(R u113 Z2558 113),(R Z6608 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z288,Z3719,Z288,Z288⟩,⟨Z1167,Z5188,Z1167,Z1167⟩,⟨Z2050,(R (R Z5867 u60 60) u124 124),Z2050,Z2050⟩,⟨Z2770,Z6829,Z2770,Z2770⟩⟩,⟨⟨(R u12 Z475 12),(R (R Z4038 u60 60) u124 124),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1370,(R Z5378 u20 20),Z1370,Z1370⟩,⟨Z2238,Z6092,Z2238,Z2238⟩,⟨(R (R Z2889 u88 88) u104 104),Z7017,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u80 Z708 80),(R Z4752 u20 20),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1532 93),Z5522,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2383 45),Z6282,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3183,Z7330,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3531,Z7834,(R u99 (R u65 Z127 65) 99)⟩,⟨Z1030,(R (R Z5070 u60 60) u124 124),Z1030,Z1030⟩,⟨(R u109 Z1905 109),(R (R Z5706 u60 60) u124 124),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2614 113),Z6656,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z322 u39 39),Z3774,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u24 Z1217 24),(R (R Z5244 u60 60) u124 124),(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2150,Z5968,Z2150,Z2150⟩,⟨Z2786,Z6863,Z2786,Z2786⟩⟩,⟨⟨(R u12 Z518 12),(R Z4254 u20 20),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1404,(R Z5410 u20 20),Z1404,Z1404⟩,⟨(R (R Z2294 u76 76) u124 124),Z6144,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z2956,(R Z7146 u104 104),Z2956,Z2956⟩⟩,⟨⟨Z767,Z4782,Z767,Z767⟩,⟨(R u93 Z1590 93),Z5567,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u64 Z2449 64),Z6408,(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨(R u64 Z3266 64),Z7381,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3361,(R Z7589 u104 104),(R u65 Z20 65)⟩,⟨(R Z904 u20 20),(R (R Z4810 u60 60) u124 124),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1753,(R (R Z5614 u60 60) u124 124),Z1753,Z1753⟩,⟨(R u113 Z2510 113),(R Z6504 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z194,Z3602,Z194,Z194⟩,⟨(R u24 Z1096 24),Z5122,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1956,(R (R Z5804 u60 60) u124 124),Z1956,Z1956⟩,⟨Z2677,Z6720,Z2677,Z2677⟩⟩,⟨⟨(R u24 Z359 24),Z3847,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1323,(R (R Z5310 u60 60) u124 124),Z1323,Z1323⟩,⟨Z2178,Z6022,Z2178,Z2178⟩,⟨Z2831,Z6910,Z2831,Z2831⟩⟩,⟨⟨(R u12 Z568 12),Z4386,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1485 93),Z5468,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2323 109),Z6196,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3018,Z7224,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3433,(R Z7742 u104 104),(R u1 Z42 1)⟩,⟨Z933,Z4863,Z933,Z933⟩,⟨Z1829,Z5645,Z1829,Z1829⟩,⟨(R u49 Z2530 49),Z6548,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z267,Z3679,Z267,Z267⟩,⟨(R Z1144 u88 88),Z5173,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u103 (R u99 Z2021 99) 103),(R (R Z5851 u60 60) u124 124),(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨Z2749,Z6759,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z434 65),Z3879,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1350,(R Z5339 u20 20),Z1350,Z1350⟩,⟨(R Z2214 u35 35),(R Z6070 u104 104),(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨Z2852,Z6985,Z2852,Z2852⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4610 u60 60) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1505 29),(R (R Z5500 u60 60) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2356 109),Z6256,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3105,(R Z7269 u104 104),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3488,(R Z7801 u104 104),(R u1 Z89 1)⟩,⟨Z983,Z4893,Z983,Z983⟩,⟨(R u99 Z1852 99),Z5689,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R u49 Z2577 49),(R Z6616 u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z292,Z3737,Z292,Z292⟩,⟨Z1190,(R Z5203 u20 20),Z1190,Z1190⟩,⟨Z2056,Z5871,Z2056,Z2056⟩,⟨Z2774,(R Z6840 u104 104),Z2774,Z2774⟩⟩,⟨⟨Z502,Z4047,Z502,Z502⟩,⟨Z1383,(R (R (R Z5387 u20 20) u60 60) u124 124),Z1383,Z1383⟩,⟨(R u12 Z2249 12),Z6106,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2893,Z7043,Z2893,Z2893⟩⟩,⟨⟨(R u80 Z712 80),Z4756,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1536 93),Z5528,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2395 45),Z6350,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3208 u128 128),(R Z7354 u104 104),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨Z141,Z3547,Z141,Z141⟩,⟨(R Z1037 u88 88),(R Z5079 u20 20),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1924,(R (R Z5758 u60 60) u124 124),Z1924,Z1924⟩,⟨Z2628,Z6668,Z2628,Z2628⟩⟩,⟨⟨Z328,Z3795,Z328,Z328⟩,⟨(R (R u24 (R Z1227 u20 20) 24) u32 32),(R (R Z5255 u60 60) u124 124),(R (R u24 (R Z1227 u20 20) 24) u32 32),(R (R u24 (R Z1227 u20 20) 24) u32 32)⟩,⟨Z2156,Z5986,Z2156,Z2156⟩,⟨(R Z2810 u39 39),Z6869,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z524,(R (R (R Z4302 u20 20) u60 60) u124 124),Z524,Z524⟩,⟨Z1409,(R (R (R Z5415 u20 20) u60 60) u124 124),Z1409,Z1409⟩,⟨(R u45 Z2300 45),Z6152,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z2970 u60 60),Z7158,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u96 (R u80 Z811 80) 96),(R Z4786 u20 20),(R u96 (R u80 Z811 80) 96),(R u96 (R u80 Z811 80) 96)⟩,⟨(R u93 Z1594 93),Z5573,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u80 Z2474 80),(R Z6420 u104 104),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R u64 (R Z3288 u32 32) 64),Z7393,(R u64 (R Z3288 u32 32) 64),(R u64 (R Z3288 u32 32) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3382,Z7618,(R u65 Z25 65)⟩,⟨Z920,Z4816,Z920,Z920⟩,⟨(R Z1760 u97 97),(R (R Z5622 u60 60) u124 124),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u113 Z2515 113),Z6512,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3633,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1108 24),Z5133,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1969,Z5810,Z1969,Z1969⟩,⟨(R u49 Z2682 49),Z6728,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z366,Z3853,Z366,Z366⟩,⟨Z1330,(R Z5318 u20 20),Z1330,Z1330⟩,⟨Z2182,Z6034,Z2182,Z2182⟩,⟨Z2840,Z6914,Z2840,Z2840⟩⟩,⟨⟨(R u12 Z575 12),Z4414,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u93 Z1489 93),Z5474,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2328 109),Z6210,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3038,Z7243,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3451,(R Z7746 u104 104),(R u65 Z62 65)⟩,⟨(R Z957 u20 20),Z4870,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1833,Z5649,Z1833,Z1833⟩,⟨(R u113 Z2550 113),Z6556,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z275,Z3696,Z275,Z275⟩,⟨Z1148,Z5177,Z1148,Z1148⟩,⟨Z2042,(R (R Z5857 u60 60) u124 124),Z2042,Z2042⟩,⟨Z2756,Z6772,Z2756,Z2756⟩⟩,⟨⟨(R u65 Z447 65),Z3887,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1356,(R Z5348 u20 20),Z1356,Z1356⟩,⟨(R u99 Z2220 99),Z6076,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨(R u24 Z2856 24),Z6995,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4698 u60 60) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1509 29),Z5504,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2360 109),Z6267,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7275,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3495,(R Z7806 u104 104),(R u1 Z100 1)⟩,⟨Z988,(R (R Z4898 u60 60) u124 124),Z988,Z988⟩,⟨Z1859,(R (R Z5695 u60 60) u124 124),Z1859,Z1859⟩,⟨(R u49 Z2590 49),Z6630,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z296,Z3758,Z296,Z296⟩,⟨(R Z1195 u88 88),Z5213,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2115 109),(R Z5922 u104 104),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2778,Z6845,Z2778,Z2778⟩⟩,⟨⟨(R Z507 u76 76),Z4138,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1391,(R Z5399 u20 20),Z1391,Z1391⟩,⟨(R u12 Z2260 12),Z6120,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u113 Z2928 113),Z7057,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z745 u16 16),Z4764,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1566 29),Z5546,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2411 109),(R Z6372 u104 104),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3228,Z7360,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3569,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1042,(R (R (R Z5085 u20 20) u60 60) u124 124),Z1042,Z1042⟩,⟨Z1931,Z5781,Z1931,Z1931⟩,⟨(R Z2651 u20 20),Z6680,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u103 Z335 103),Z3808,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u93 Z1281 93),Z5281,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2160,(R Z5998 u104 104),Z2160,Z2160⟩,⟨(R u103 Z2816 103),Z6875,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z551,Z4318,Z551,Z551⟩,⟨Z1413,Z5419,Z1413,Z1413⟩,⟨(R u45 Z2308 45),Z6160,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z2989,(R Z7180 u104 104),Z2989,Z2989⟩⟩,⟨⟨(R u96 (R u80 Z819 80) 96),(R Z4792 u20 20),(R u96 (R u80 Z819 80) 96),(R u96 (R u80 Z819 80) 96)⟩,⟨(R (R u96 (R Z1654 u88 88) 96) u128 128),Z5579,(R (R u96 (R Z1654 u88 88) 96) u128 128),(R (R u96 (R Z1654 u88 88) 96) u128 128)⟩,⟨(R u49 Z2492 49),Z6428,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3320,(R Z7523 u104 104),Z3320,Z3320⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3333,(R Z7543 u104 104),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4799,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1734,(R (R Z5585 u60 60) u124 124),Z1734,Z1734⟩,⟨(R u49 Z2499 49),Z6438,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z186,Z3581,Z186,Z186⟩,⟨(R u93 Z1076 93),(R (R Z5099 u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1943,(R (R Z5786 u60 60) u124 124),Z1943,Z1943⟩,⟨Z2661,Z6690,Z2661,Z2661⟩⟩,⟨⟨(R u103 Z345 103),Z3818,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1299 93),Z5299,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2170,Z6008,Z2170,Z2170⟩,⟨(R u103 Z2821 103),Z6894,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R Z559 u76 76),Z4354,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u96 Z1450 96),Z5433,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u109 Z2316 109),Z6172,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z2994 u124 124),Z7209,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3390,Z7695,(R (R u65 Z34 65) u97 97)⟩,⟨Z925,Z4828,Z925,Z925⟩,⟨(R u103 (R u99 Z1797 99) 103),Z5636,(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨(R u49 Z2523 49),Z6524,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z244,Z3654,Z244,Z244⟩,⟨Z1128,(R (R Z5154 u60 60) u124 124),Z1128,Z1128⟩,⟨(R Z1974 u104 104),Z5816,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u113 Z2719 113),Z6741,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u80 Z381 80),Z3866,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1342,(R Z5328 u20 20),Z1342,Z1342⟩,⟨Z2187,Z6048,Z2187,Z2187⟩,⟨(R u64 Z2845 64),(R Z6951 u104 104),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4462,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1494 93),Z5480,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2333 45),Z6220,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3045,Z7252,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3458,Z7754,(R u65 Z67 65)⟩,⟨Z967,Z4875,Z967,Z967⟩,⟨Z1838,Z5668,Z1838,Z1838⟩,⟨(R u113 Z2555 113),(R Z6602 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z284,Z3713,Z284,Z284⟩,⟨(R u24 Z1156 24),Z5185,(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨Z2047,Z5864,Z2047,Z2047⟩,⟨Z2764,Z6801,Z2764,Z2764⟩⟩,⟨⟨Z465,Z3994,Z465,Z465⟩,⟨Z1364,(R Z5361 u20 20),Z1364,Z1364⟩,⟨(R u99 Z2230 99),Z6086,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z2867,(R Z7012 u104 104),Z2867,Z2867⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4722 u60 60) u124 124),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u96 (R u93 Z1529 93) 96),Z5517,(R u96 (R u93 Z1529 93) 96),(R u96 (R u93 Z1529 93) 96)⟩,⟨(R u109 Z2365 109),Z6276,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u64 Z3169 64),(R Z7312 u104 104),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3503,Z7820,(R u99 (R u65 Z118 65) 99)⟩,⟨Z1024,Z4903,Z1024,Z1024⟩,⟨(R u45 Z1879 45),Z5701,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2605 113),Z6640,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z308,Z3765,Z308,Z308⟩,⟨(R u24 Z1204 24),Z5229,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R Z2133 u97 97),Z5962,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2783,(R Z6859 u104 104),Z2783,Z2783⟩⟩,⟨⟨Z512,Z4186,Z512,Z512⟩,⟨Z1400,(R Z5407 u20 20),Z1400,Z1400⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z6138 u104 104),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z2946,(R Z7120 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u80 Z756 80),Z4774,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u96 (R u93 Z1581 93) 96),Z5554,(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6386,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R Z3260 u128 128),(R Z7375 u104 104),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3353,Z7553,(R u1 Z14 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4804,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1749,(R (R Z5595 u60 60) u124 124),Z1749,Z1749⟩,⟨(R u113 Z2506 113),Z6494,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3593,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u93 Z1088 93),(R (R Z5112 u60 60) u124 124),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1948,Z5798,Z1948,Z1948⟩,⟨Z2673,Z6713,Z2673,Z2673⟩⟩,⟨⟨Z354,Z3825,Z354,Z354⟩,⟨Z1316,Z5305,Z1316,Z1316⟩,⟨Z2175,Z6016,Z2175,Z2175⟩,⟨Z2828,Z6906,Z2828,Z2828⟩⟩,⟨⟨(R Z563 u76 76),Z4370,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1477 29),(R (R Z5440 u60 60) u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2320 109),Z6190,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z2998 u124 124),Z7217,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3403,(R Z7710 u104 104),(R u1 Z38 1)⟩,⟨Z930,Z4840,Z930,Z930⟩,⟨(R u103 (R u99 Z1809 99) 103),(R (R Z5640 u60 60) u124 124),(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨(R u49 Z2527 49),Z6542,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z261,Z3674,Z261,Z261⟩,⟨Z1140,Z5160,Z1140,Z1140⟩,⟨(R u103 (R u99 Z2016 99) 103),(R (R Z5844 u60 60) u124 124),(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨Z2742,Z6753,Z2742,Z2742⟩⟩,⟨⟨Z406,Z3875,Z406,Z406⟩,⟨Z1347,(R Z5335 u20 20),Z1347,Z1347⟩,⟨(R Z2210 u35 35),Z6060,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R u64 (R u24 Z2849 24) 64),Z6960,(R u64 (R u24 Z2849 24) 64),(R u64 (R u24 Z2849 24) 64)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4574,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u93 Z1498 93),(R (R Z5496 u60 60) u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2337 45),Z6244,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3049 u124 124),(R Z7265 u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3464,(R Z7798 u104 104),(R u65 Z71 65)⟩,⟨Z979,Z4888,Z979,Z979⟩,⟨(R u99 Z1846 99),Z5675,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2574,(R Z6610 u104 104),Z2574,Z2574⟩⟩,⟨⟨Z289,Z3722,Z289,Z289⟩,⟨Z1174,Z5189,Z1174,Z1174⟩,⟨(R Z2051 u39 39),Z5868,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2771,(R Z6831 u104 104),Z2771,Z2771⟩⟩,⟨⟨Z478,Z4042,Z478,Z478⟩,⟨Z1380,(R (R (R Z5379 u20 20) u60 60) u124 124),Z1380,Z1380⟩,⟨Z2242,Z6094,Z2242,Z2242⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),Z7018,(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u80 Z709 80),Z4753,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1533 93),Z5523,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2385 45),Z6284,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3205 u128 128),Z7343,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3540,Z7835,(R u65 Z128 65)⟩,⟨Z1031,(R Z5073 u20 20),Z1031,Z1031⟩,⟨(R u109 Z1906 109),Z5707,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 (R u99 Z2615 99) 113),Z6658,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3792,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R (R u24 (R Z1223 u20 20) 24) u32 32),Z5249,(R (R u24 (R Z1223 u20 20) 24) u32 32),(R (R u24 (R Z1223 u20 20) 24) u32 32)⟩,⟨Z2151,Z5974,Z2151,Z2151⟩,⟨Z2787,Z6864,Z2787,Z2787⟩⟩,⟨⟨(R u12 Z519 12),(R Z4258 u20 20),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1406,(R (R (R Z5412 u20 20) u60 60) u124 124),Z1406,Z1406⟩,⟨(R u45 Z2297 45),Z6146,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2964,(R Z7147 u104 104),Z2964,Z2964⟩⟩,⟨⟨Z776,Z4783,Z776,Z776⟩,⟨(R u93 Z1591 93),Z5568,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u64 Z2452 64),Z6410,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨(R u64 Z3267 64),Z7383,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3368,(R Z7605 u104 104),(R u65 Z21 65)⟩,⟨(R Z906 u20 20),Z4811,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1755,Z5618,Z1755,Z1755⟩,⟨(R u113 Z2511 113),Z6506,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3613,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1098 24),(R (R Z5124 u60 60) u124 124),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1957,Z5807,Z1957,Z1957⟩,⟨(R Z2678 u124 124),(R Z6723 u104 104),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z360,Z3848,Z360,Z360⟩,⟨Z1327,(R (R Z5311 u60 60) u124 124),Z1327,Z1327⟩,⟨Z2179,Z6024,Z2179,Z2179⟩,⟨(R u103 Z2832 103),Z6911,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u12 Z569 12),Z4394,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1486 93),Z5469,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2324 109),(R Z6202 u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3021 u60 60),Z7238,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3434,(R Z7743 u104 104),(R u1 Z43 1)⟩,⟨Z934,Z4864,Z934,Z934⟩,⟨Z1830,Z5646,Z1830,Z1830⟩,⟨(R u49 Z2531 49),Z6550,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z268,Z3689,Z268,Z268⟩,⟨(R Z1145 u88 88),Z5174,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u103 (R u99 Z2022 99) 103),(R (R Z5854 u60 60) u124 124),(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨Z2750,Z6768,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z440 65),Z3880,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1353,(R Z5342 u20 20),Z1353,Z1353⟩,⟨(R u99 Z2217 99),(R Z6072 u104 104),(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R u24 Z2853 24),Z6987,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4662 u60 60) u124 124),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1506 29),Z5501,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2357 109),(R Z6262 u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7270 u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3489,(R Z7803 u104 104),(R u1 Z90 1)⟩,⟨Z984,Z4894,Z984,Z984⟩,⟨(R u99 Z1853 99),(R (R Z5690 u60 60) u124 124),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u49 Z2579 49),(R Z6620 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z293,Z3739,Z293,Z293⟩,⟨Z1191,(R Z5204 u20 20),Z1191,Z1191⟩,⟨Z2083,(R (R Z5872 u60 60) u124 124),Z2083,Z2083⟩,⟨Z2775,Z6841,Z2775,Z2775⟩⟩,⟨⟨Z503,(R Z4126 u20 20),Z503,Z503⟩,⟨Z1388,(R Z5388 u20 20),Z1388,Z1388⟩,⟨(R u12 Z2251 12),Z6108,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u49 Z2895 49),(R Z7045 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z715,Z4758,Z715,Z715⟩,⟨Z1553,(R (R Z5529 u60 60) u124 124),Z1553,Z1553⟩,⟨(R u45 Z2398 45),Z6358,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3209,Z7355,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3563,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R Z1038 u88 88),(R Z5081 u20 20),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1925,Z5770,Z1925,Z1925⟩,⟨Z2640,Z6674,Z2640,Z2640⟩⟩,⟨⟨Z329,Z3797,Z329,Z329⟩,⟨Z1254,(R (R Z5274 u60 60) u124 124),Z1254,Z1254⟩,⟨Z2157,Z5988,Z2157,Z2157⟩,⟨(R Z2811 u39 39),Z6871,(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨Z531,(R Z4306 u20 20),Z531,Z531⟩,⟨Z1410,(R (R (R Z5416 u20 20) u60 60) u124 124),Z1410,Z1410⟩,⟨(R u45 Z2302 45),Z6154,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2978,Z7165,Z2978,Z2978⟩⟩,⟨⟨(R u80 Z812 80),(R Z4787 u20 20),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u93 Z1595 93),(R (R Z5574 u60 60) u124 124),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R Z2482 u104 104) u128 128),Z6422,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨Z3317,Z7490,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3384,Z7625,(R u65 Z26 65)⟩,⟨Z921,Z4817,Z921,Z921⟩,⟨(R Z1761 u97 97),Z5623,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2517 113),Z6514,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3635,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1111 24),(R (R Z5135 u60 60) u124 124),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1970,(R (R Z5811 u60 60) u124 124),Z1970,Z1970⟩,⟨Z2705,Z6731,Z2705,Z2705⟩⟩,⟨⟨(R u24 Z369 24),Z3854,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1335,(R Z5320 u20 20),Z1335,Z1335⟩,⟨Z2183,Z6035,Z2183,Z2183⟩,⟨Z2841,Z6915,Z2841,Z2841⟩⟩,⟨⟨(R u12 Z579 12),Z4418,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1490 93),Z5476,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2329,Z6212,Z2329,Z2329⟩,⟨Z3041,Z7245,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3452,Z7748,(R u65 Z63 65)⟩,⟨(R Z958 u20 20),Z4871,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1834,(R (R Z5650 u60 60) u124 124),Z1834,Z1834⟩,⟨(R u113 Z2551 113),Z6558,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z276,Z3707,Z276,Z276⟩,⟨(R u24 Z1149 24),Z5179,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2043,(R (R Z5860 u60 60) u124 124),Z2043,Z2043⟩,⟨Z2757,Z6773,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z452 65),Z3889,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1357,(R (R (R Z5349 u20 20) u60 60) u124 124),Z1357,Z1357⟩,⟨Z2222,Z6078,Z2222,Z2222⟩,⟨(R u64 Z2857 64),Z6996,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4699 u60 60) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1510 29),Z5505,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2361 109),Z6268,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7276,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3496,(R Z7808 u104 104),(R u1 Z102 1)⟩,⟨Z1017,Z4899,Z1017,Z1017⟩,⟨Z1860,Z5697,Z1860,Z1860⟩,⟨(R Z2600 u35 35),Z6632,(R Z2600 u35 35),(R Z2600 u35 35)⟩⟩,⟨⟨Z297,Z3759,Z297,Z297⟩,⟨(R Z1196 u88 88),Z5215,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2116 109),Z5954,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2779,Z6846,Z2779,Z2779⟩⟩,⟨⟨(R Z508 u76 76),Z4162,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1393,(R (R (R Z5400 u20 20) u60 60) u124 124),Z1393,Z1393⟩,⟨Z2269,Z6126,Z2269,Z2269⟩,⟨(R u113 Z2933 113),(R Z7060 u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4765 u60 60) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1567 29),Z5547,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6374,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3229,(R Z7370 u104 104),Z3229,Z3229⟩⟩⟩,⟨⟨⟨Z177,Z3572,Z177,Z177⟩,⟨(R u29 Z1044 29),Z5088,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1936,Z5782,Z1936,Z1936⟩,⟨(R (R Z2652 u20 20) u60 60),Z6681,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u103 Z336 103),Z3809,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u93 Z1286 93),(R (R Z5282 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2162,(R Z6000 u104 104),Z2162,Z2162⟩,⟨Z2817,Z6876,Z2817,Z2817⟩⟩,⟨⟨Z554,Z4319,Z554,Z554⟩,⟨(R u12 Z1416 12),Z5421,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2312 45),Z6162,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2990,Z7181,Z2990,Z2990⟩⟩,⟨⟨(R u96 (R u80 Z823 80) 96),(R Z4794 u20 20),(R u96 (R u80 Z823 80) 96),(R u96 (R u80 Z823 80) 96)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5580,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2494 49),Z6430,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3325,(R Z7539 u104 104),Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3337,(R Z7544 u104 104),(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4800,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1735,Z5586,Z1735,Z1735⟩,⟨(R u49 Z2501 49),Z6440,(R u49 Z2501 49),(R u49 Z2501 49)⟩⟩,⟨⟨(R Z188 u76 76),Z3585,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u93 Z1077 93),Z5101,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1945,(R (R Z5787 u60 60) u124 124),Z1945,Z1945⟩,⟨Z2666,Z6692,Z2666,Z2666⟩⟩,⟨⟨(R u103 Z346 103),Z3821,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1304,(R (R Z5300 u60 60) u124 124),Z1304,Z1304⟩,⟨Z2171,Z6010,Z2171,Z2171⟩,⟨Z2822,Z6901,Z2822,Z2822⟩⟩,⟨⟨(R Z560 u76 76),Z4355,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R (R Z1463 u76 76) u124 124),Z5434,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u109 Z2317 109),Z6178,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z2995 u124 124),Z7210,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨Z35,Z3393,(R Z7705 u104 104),Z35⟩,⟨Z926,Z4831,Z926,Z926⟩,⟨(R u103 (R u99 Z1798 99) 103),Z5637,(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨(R u49 Z2524 49),Z6528,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z247,Z3656,Z247,Z247⟩,⟨Z1131,Z5156,Z1131,Z1131⟩,⟨Z1975,Z5838,Z1975,Z1975⟩,⟨(R u113 Z2720 113),Z6743,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u80 Z384 80),Z3868,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1343,(R Z5330 u20 20),Z1343,Z1343⟩,⟨Z2188,Z6050,Z2188,Z2188⟩,⟨Z2846,Z6952,Z2846,Z2846⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4466,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1495 93),Z5490,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2334 45),Z6222,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3046 u124 124),Z7253,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3460,Z7756,(R u65 Z68 65)⟩,⟨Z968,Z4885,Z968,Z968⟩,⟨(R Z1842 u35 35),(R (R Z5669 u60 60) u124 124),(R Z1842 u35 35),(R Z1842 u35 35)⟩,⟨(R u113 Z2556 113),(R Z6604 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z285,Z3715,Z285,Z285⟩,⟨(R u24 Z1158 24),Z5186,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2048,Z5865,Z2048,Z2048⟩,⟨Z2768,(R Z6810 u104 104),Z2768,Z2768⟩⟩,⟨⟨(R u12 Z471 12),Z4013,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1368,(R Z5362 u20 20),Z1368,Z1368⟩,⟨(R u99 Z2233 99),Z6088,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R (R Z2887 u104 104) u128 128),(R Z7013 u104 104),(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4726 u60 60) u124 124),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u96 (R u93 Z1530 93) 96),(R (R Z5518 u60 60) u124 124),(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨Z2381,Z6278,Z2381,Z2381⟩,⟨(R u64 Z3171 64),Z7313,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3505,Z7825,(R u65 Z125 65)⟩,⟨Z1025,Z5068,Z1025,Z1025⟩,⟨(R u45 Z1880 45),(R (R Z5702 u60 60) u124 124),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2612 113),Z6648,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z314,Z3767,Z314,Z314⟩,⟨(R u24 Z1205 24),(R (R Z5232 u60 60) u124 124),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2136,Z5964,Z2136,Z2136⟩,⟨Z2784,(R Z6860 u104 104),Z2784,Z2784⟩⟩,⟨⟨(R u12 Z513 12),Z4238,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1401,(R Z5408 u20 20),Z1401,Z1401⟩,⟨(R (R Z2292 u76 76) u124 124),(R Z6140 u104 104),(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨Z2952,(R Z7129 u104 104),Z2952,Z2952⟩⟩,⟨⟨(R u80 Z757 80),Z4775,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u96 (R u93 Z1582 93) 96),Z5555,(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨(R u109 Z2424 109),Z6390,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R Z3261 u128 128),Z7377,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3357,Z7559,(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4808,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1750,Z5597,Z1750,Z1750⟩,⟨(R u113 Z2507 113),Z6496,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z192 u76 76),Z3595,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1091,Z5114,Z1091,Z1091⟩,⟨Z1949,(R (R Z5799 u60 60) u124 124),Z1949,Z1949⟩,⟨(R Z2675 u124 124),Z6714,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u24 Z356 24),Z3830,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1321,Z5306,Z1321,Z1321⟩,⟨Z2176,Z6018,Z2176,Z2176⟩,⟨(R u103 Z2829 103),Z6907,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z564,Z4374,Z564,Z564⟩,⟨(R u29 Z1483 29),Z5442,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2321 109),Z6192,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2999,(R Z7219 u104 104),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3425,Z7725,(R u1 Z39 1)⟩,⟨Z931,(R (R Z4846 u60 60) u124 124),Z931,Z931⟩,⟨(R u99 (R Z1815 u97 97) 99),Z5643,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R u49 Z2528 49),Z6544,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z262,Z3675,Z262,Z262⟩,⟨(R Z1142 u88 88),(R (R Z5162 u60 60) u124 124),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u103 Z2019 103),(R (R Z5847 u60 60) u124 124),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2743,(R Z6756 u104 104),Z2743,Z2743⟩⟩,⟨⟨(R u1 Z408 1),Z3876,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1348,(R Z5336 u20 20),Z1348,Z1348⟩,⟨(R Z2211 u35 35),Z6062,(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨(R u24 Z2850 24),Z6964,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z618,(R (R Z4578 u60 60) u124 124),Z618,Z618⟩,⟨(R u93 Z1499 93),Z5498,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2338 45),Z6252,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3050 u124 124),(R Z7266 u104 104),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨Z87,Z3465,(R Z7799 u104 104),Z87⟩,⟨Z980,Z4890,Z980,Z980⟩,⟨(R u99 Z1847 99),(R (R Z5677 u60 60) u124 124),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2575,(R Z6612 u104 104),Z2575,Z2575⟩⟩,⟨⟨Z290,Z3733,Z290,Z290⟩,⟨Z1186,(R (R Z5190 u60 60) u124 124),Z1186,Z1186⟩,⟨(R Z2053 u39 39),(R (R Z5869 u60 60) u124 124),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2772,Z6832,Z2772,Z2772⟩⟩,⟨⟨Z492,Z4045,Z492,Z492⟩,⟨Z1381,(R Z5383 u20 20),Z1381,Z1381⟩,⟨Z2243,Z6096,Z2243,Z2243⟩,⟨(R (R (R Z2891 u88 88) u104 104) u128 128),Z7020,(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z2891 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u80 Z710 80),Z4754,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1534 93),Z5526,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2386 45),Z6286,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3206 u128 128),(R Z7345 u104 104),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3545,Z7844,(R u99 (R u65 Z129 65) 99)⟩,⟨Z1035,(R Z5075 u20 20),Z1035,Z1035⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5754,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2616 113),Z6660,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z324 u39 39),Z3793,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨(R u24 (R Z1224 u20 20) 24),Z5253,(R u24 (R Z1224 u20 20) 24),(R u24 (R Z1224 u20 20) 24)⟩,⟨Z2152,Z5978,Z2152,Z2152⟩,⟨Z2805,Z6866,Z2805,Z2805⟩⟩,⟨⟨(R u12 Z520 12),(R Z4262 u20 20),(R u12 Z520 12),(R u12 Z520 12)⟩,⟨Z1407,(R Z5413 u20 20),Z1407,Z1407⟩,⟨(R u45 Z2298 45),Z6148,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2965,(R Z7148 u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u96 (R u80 Z806 80) 96),(R Z4784 u20 20),(R u96 (R u80 Z806 80) 96),(R u96 (R u80 Z806 80) 96)⟩,⟨(R u93 Z1592 93),(R (R Z5569 u60 60) u124 124),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2457 u16 16),Z6412,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u64 Z3272 64),Z7386,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3373,(R Z7607 u104 104),(R u65 Z22 65)⟩,⟨(R Z907 u20 20),Z4812,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1756,Z5620,Z1756,Z1756⟩,⟨(R u113 Z2512 113),Z6508,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z218,Z3620,Z218,Z218⟩,⟨(R u24 Z1106 24),Z5125,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1967,(R (R Z5808 u60 60) u124 124),Z1967,Z1967⟩,⟨(R Z2679 u124 124),Z6724,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u24 Z363 24),Z3850,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1328,(R Z5313 u20 20),Z1328,Z1328⟩,⟨Z2180,Z6030,Z2180,Z2180⟩,⟨(R u103 Z2833 103),Z6912,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u12 Z573 12),Z4406,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1487 93),(R (R Z5470 u60 60) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2325 109),(R Z6204 u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3023 u60 60),(R Z7240 u104 104),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3437,(R Z7744 u104 104),(R u1 Z44 1)⟩,⟨Z936,(R (R Z4865 u60 60) u124 124),Z936,Z936⟩,⟨Z1831,(R (R Z5647 u60 60) u124 124),Z1831,Z1831⟩,⟨(R u49 Z2532 49),Z6552,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z269,Z3691,Z269,Z269⟩,⟨Z1146,(R (R Z5175 u60 60) u124 124),Z1146,Z1146⟩,⟨(R (R u103 Z2027 103) u104 104),Z5855,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2754,Z6769,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z441 65),Z3881,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1354,(R Z5345 u20 20),Z1354,Z1354⟩,⟨Z2218,Z6074,Z2218,Z2218⟩,⟨(R u64 Z2854 64),(R Z6993 u104 104),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4682 u60 60) u124 124),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1507 29),Z5502,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2358 109),(R Z6264 u104 104),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7272,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3491,(R Z7804 u104 104),(R u1 Z91 1)⟩,⟨Z985,(R (R Z4895 u60 60) u124 124),Z985,Z985⟩,⟨(R u99 Z1854 99),Z5693,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u49 Z2586 49),(R Z6622 u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z294,Z3741,Z294,Z294⟩,⟨Z1192,(R (R (R Z5205 u20 20) u60 60) u124 124),Z1192,Z1192⟩,⟨(R u45 Z2084 45),Z5879,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2776,Z6842,Z2776,Z2776⟩⟩,⟨⟨Z504,Z4130,Z504,Z504⟩,⟨Z1389,(R Z5389 u20 20),Z1389,Z1389⟩,⟨(R u12 Z2255 12),Z6114,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u113 Z2921 113),Z7046,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z722,Z4761,Z722,Z722⟩,⟨(R u29 Z1564 29),Z5531,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2409 109),Z6362,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3211,Z7356,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3564,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R Z1040 u88 88),(R Z5083 u20 20),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1928,(R (R Z5771 u60 60) u124 124),Z1928,Z1928⟩,⟨(R Z2649 u60 60),Z6676,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u103 Z330 103),Z3799,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u29 Z1255 29),Z5279,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2158,Z5990,Z2158,Z2158⟩,⟨(R Z2812 u39 39),Z6872,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z538,(R Z4310 u20 20),Z538,Z538⟩,⟨Z1411,(R Z5417 u20 20),Z1411,Z1411⟩,⟨(R u45 Z2303 45),Z6156,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2979,Z7177,Z2979,Z2979⟩⟩,⟨⟨(R u96 (R u80 Z813 80) 96),(R Z4789 u20 20),(R u96 (R u80 Z813 80) 96),(R u96 (R u80 Z813 80) 96)⟩,⟨(R u96 (R u80 Z1638 80) 96),Z5576,(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨(R u49 Z2490 49),Z6424,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3318,(R Z7493 u104 104),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3385,(R Z7689 u104 104),(R u65 Z28 65)⟩,⟨Z922,Z4819,Z922,Z922⟩,⟨(R Z1762 u97 97),Z5633,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2519 113),Z6516,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3639,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1114,Z5137,Z1114,Z1114⟩,⟨(R Z1971 u104 104),Z5813,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u113 Z2708 113),Z6732,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u24 Z372 24),Z3855,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1336,(R Z5322 u20 20),Z1336,Z1336⟩,⟨Z2184,Z6036,Z2184,Z2184⟩,⟨(R u64 Z2842 64),(R Z6924 u104 104),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u12 Z580 12),Z4442,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1491 93),Z5477,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2330 45),Z6214,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3042,(R Z7249 u104 104),Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3454,Z7749,(R u65 Z64 65)⟩,⟨(R Z959 u20 20),Z4872,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1835,(R (R Z5651 u60 60) u124 124),Z1835,Z1835⟩,⟨(R u113 Z2552 113),Z6560,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z277,Z3708,Z277,Z277⟩,⟨(R u24 Z1152 24),(R (R Z5180 u60 60) u124 124),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2044,(R (R Z5861 u60 60) u124 124),Z2044,Z2044⟩,⟨Z2760,Z6774,Z2760,Z2760⟩⟩,⟨⟨Z455,(R Z3986 u20 20),Z455,Z455⟩,⟨Z1358,(R Z5353 u20 20),Z1358,Z1358⟩,⟨(R u99 Z2223 99),Z6080,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R u64 (R u24 Z2858 24) 64),(R Z7009 u104 104),(R u64 (R u24 Z2858 24) 64),(R u64 (R u24 Z2858 24) 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4710 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1526 u32 32),(R (R Z5506 u60 60) u124 124),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u109 Z2362 109),Z6270,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7278,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3498,(R Z7809 u104 104),(R u65 Z115 65)⟩,⟨Z1018,Z4900,Z1018,Z1018⟩,⟨Z1864,Z5698,Z1864,Z1864⟩,⟨(R u113 Z2602 113),Z6634,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z298,Z3760,Z298,Z298⟩,⟨(R Z1197 u88 88),Z5216,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2121 109),Z5956,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2780,(R Z6856 u104 104),Z2780,Z2780⟩⟩,⟨⟨(R Z509 u76 76),Z4174,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1394,(R Z5401 u20 20),Z1394,Z1394⟩,⟨Z2270,Z6128,Z2270,Z2270⟩,⟨(R u113 Z2934 113),Z7066,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z747 u16 16),Z4767,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1568 29),(R (R Z5548 u60 60) u124 124),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2420 109),Z6378,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3237,(R Z7371 u104 104),Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z179,Z3574,Z179,Z179⟩,⟨(R u29 Z1056 29),Z5092,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1937,(R (R Z5783 u60 60) u124 124),Z1937,Z1937⟩,⟨(R (R Z2653 u20 20) u60 60),Z6682,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨(R u103 Z341 103),Z3811,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u93 Z1287 93),Z5294,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2164,Z6002,Z2164,Z2164⟩,⟨Z2818,Z6884,Z2818,Z2818⟩⟩,⟨⟨Z555,Z4330,Z555,Z555⟩,⟨(R (R (R Z1435 u20 20) u32 32) u60 60),Z5422,(R (R (R Z1435 u20 20) u32 32) u60 60),(R (R (R Z1435 u20 20) u32 32) u60 60)⟩,⟨(R u109 Z2313 109),Z6164,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2991,Z7185,Z2991,Z2991⟩⟩,⟨⟨(R u80 (R Z825 u76 76) 80),(R Z4795 u20 20),(R u80 (R Z825 u76 76) 80),(R u80 (R Z825 u76 76) 80)⟩,⟨Z1712,(R (R Z5581 u60 60) u124 124),Z1712,Z1712⟩,⟨(R u49 Z2495 49),Z6432,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3326,(R Z7540 u104 104),Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3351,Z7547,(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4801,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1736,Z5588,Z1736,Z1736⟩,⟨(R u49 Z2503 49),Z6442,(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨(R Z189 u76 76),Z3589,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u93 Z1082 93),Z5103,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1946,Z5788,Z1946,Z1946⟩,⟨Z2667,Z6694,Z2667,Z2667⟩⟩,⟨⟨Z347,Z3823,Z347,Z347⟩,⟨Z1307,Z5302,Z1307,Z1307⟩,⟨Z2172,Z6012,Z2172,Z2172⟩,⟨(R u103 Z2823 103),Z6903,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4358 u60 60) u124 124),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1468 29),Z5438,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2318 109),Z6182,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z2996 u124 124),Z7212,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3395,(R Z7706 u104 104),(R u1 Z36 1)⟩,⟨Z927,(R (R Z4835 u60 60) u124 124),Z927,Z927⟩,⟨(R u99 Z1799 99),Z5638,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u49 Z2525 49),(R Z6538 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z255,Z3660,Z255,Z255⟩,⟨Z1138,Z5158,Z1138,Z1138⟩,⟨(R Z1976 u104 104),Z5839,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2731,Z6746,Z2731,Z2731⟩⟩,⟨⟨(R u80 Z390 80),Z3873,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1344,(R Z5331 u20 20),Z1344,Z1344⟩,⟨Z2189,Z6052,Z2189,Z2189⟩,⟨(R u24 Z2847 24),Z6954,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R (R Z4502 u60 60) u124 124),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1496 93),(R (R Z5491 u60 60) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2335 45),Z6238,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3047 u124 124),Z7254,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3462,Z7761,(R u65 Z69 65)⟩,⟨Z969,(R (R Z4886 u60 60) u124 124),Z969,Z969⟩,⟨(R Z1843 u35 35),Z5673,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨(R u113 Z2557 113),(R Z6606 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z286,Z3716,Z286,Z286⟩,⟨Z1160,(R (R Z5187 u60 60) u124 124),Z1160,Z1160⟩,⟨Z2049,(R (R Z5866 u60 60) u124 124),Z2049,Z2049⟩,⟨Z2769,Z6813,Z2769,Z2769⟩⟩,⟨⟨(R u12 Z472 12),Z4034,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1369,(R Z5373 u20 20),Z1369,Z1369⟩,⟨(R u99 Z2235 99),Z6090,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R (R Z2888 u88 88) u128 128),Z7016,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R Z695 u16 16),Z4751,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1531 93),Z5520,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2382,Z6280,Z2382,Z2382⟩,⟨Z3176,Z7318,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3506,Z7833,(R u65 Z126 65)⟩,⟨Z1029,Z5069,Z1029,Z1029⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5705 u60 60) u124 124),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 (R u99 Z2613 99) 113),Z6654,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩⟩,⟨⟨Z321,Z3773,Z321,Z321⟩,⟨(R u24 Z1211 24),Z5242,(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z2144,Z5966,Z2144,Z2144⟩,⟨Z2785,(R Z6861 u104 104),Z2785,Z2785⟩⟩,⟨⟨(R u12 Z515 12),(R (R Z4242 u60 60) u124 124),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨Z1403,(R (R (R Z5409 u20 20) u60 60) u124 124),Z1403,Z1403⟩,⟨(R (R Z2293 u76 76) u124 124),Z6142,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z2953,(R Z7145 u104 104),Z2953,Z2953⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4781 u60 60) u124 124),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u96 (R u93 Z1583 93) 96),(R (R Z5556 u60 60) u124 124),(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨Z2435,Z6394,Z2435,Z2435⟩,⟨Z3263,Z7378,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3359,Z7585,(R u65 Z19 65)⟩,⟨Z883,Z4809,Z883,Z883⟩,⟨Z1752,Z5612,Z1752,Z1752⟩,⟨(R u113 Z2508 113),(R Z6502 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z193 u76 76),Z3596,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1095,Z5118,Z1095,Z1095⟩,⟨Z1950,Z5800,Z1950,Z1950⟩,⟨(R Z2676 u124 124),Z6715,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z357,Z3843,Z357,Z357⟩,⟨Z1322,(R (R Z5307 u60 60) u124 124),Z1322,Z1322⟩,⟨Z2177,Z6020,Z2177,Z2177⟩,⟨(R u103 Z2830 103),(R Z6909 u104 104),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u12 Z567 12),Z4382,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1484 93),(R (R Z5451 u60 60) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2322 109),Z6194,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3017,Z7220,Z3017,Z3017⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3432,(R Z7741 u104 104),(R u1 Z41 1)⟩,⟨Z932,Z4859,Z932,Z932⟩,⟨Z1818,(R (R Z5644 u60 60) u124 124),Z1818,Z1818⟩,⟨(R u49 Z2529 49),Z6546,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z263,Z3677,Z263,Z263⟩,⟨(R Z1143 u88 88),Z5163,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u103 (R u99 Z2020 99) 103),(R (R Z5850 u60 60) u124 124),(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,⟨Z2748,Z6757,Z2748,Z2748⟩⟩,⟨⟨Z429,Z3878,Z429,Z429⟩,⟨Z1349,(R (R (R Z5337 u20 20) u60 60) u124 124),Z1349,Z1349⟩,⟨Z2212,Z6064,Z2212,Z2212⟩,⟨(R u64 Z2851 64),(R Z6984 u104 104),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4579 u60 60) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1500,Z5499,Z1500,Z1500⟩,⟨(R u45 Z2339 45),Z6254,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3051,(R Z7267 u104 104),Z3051,Z3051⟩⟩⟩,⟨⟨⟨Z88,Z3467,(R Z7800 u104 104),Z88⟩,⟨Z981,(R (R Z4891 u60 60) u124 124),Z981,Z981⟩,⟨(R u99 Z1848 99),Z5688,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u49 Z2576 49),(R Z6614 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z291,Z3735,Z291,Z291⟩,⟨Z1187,(R (R Z5191 u60 60) u124 124),Z1187,Z1187⟩,⟨(R Z2055 u39 39),(R (R Z5870 u60 60) u124 124),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2773,Z6833,Z2773,Z2773⟩⟩,⟨⟨Z495,Z4046,Z495,Z495⟩,⟨Z1382,(R Z5386 u20 20),Z1382,Z1382⟩,⟨(R u12 Z2246 12),Z6102,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R (R (R Z2892 u88 88) u104 104) u128 128),Z7029,(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R (R Z2892 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u80 Z711 80),Z4755,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1535 93),Z5527,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2394 45),Z6288,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3207 u128 128),Z7346,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3546,Z7846,(R u99 (R u65 Z130 65) 99)⟩,⟨(R Z1036 u88 88),(R Z5078 u20 20),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5757,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 (R u99 Z2617 99) 113),Z6664,(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩⟩,⟨⟨(R Z325 u39 39),Z3794,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R (R u24 (R Z1226 u20 20) 24) u32 32),Z5254,(R (R u24 (R Z1226 u20 20) 24) u32 32),(R (R u24 (R Z1226 u20 20) 24) u32 32)⟩,⟨Z2153,Z5980,Z2153,Z2153⟩,⟨(R Z2808 u39 39),Z6867,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R u12 Z522 12),(R Z4297 u20 20),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1408,(R Z5414 u20 20),Z1408,Z1408⟩,⟨(R u45 Z2299 45),Z6150,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z2968 u60 60),(R Z7149 u104 104),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u80 Z807 80),(R Z4785 u20 20),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1593 93),Z5571,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u80 Z2468 80),(R Z6418 u104 104),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R u64 Z3278 64),Z7390,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3375,(R Z7608 u104 104),(R u65 Z24 65)⟩,⟨Z908,Z4814,Z908,Z908⟩,⟨(R Z1759 u97 97),Z5621,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2514 113),Z6510,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3632,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1107 24),Z5126,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1968,Z5809,Z1968,Z1968⟩,⟨(R Z2680 u124 124),Z6725,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u24 Z365 24),Z3852,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1329,(R Z5317 u20 20),Z1329,Z1329⟩,⟨Z2181,Z6031,Z2181,Z2181⟩,⟨Z2835,Z6913,Z2835,Z2835⟩⟩,⟨⟨(R u12 Z574 12),(R (R Z4410 u60 60) u124 124),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1488 93),Z5472,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2326 109),Z6206,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3037,Z7241,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3439,(R Z7745 u104 104),(R u1 Z45 1)⟩,⟨Z953,Z4867,Z953,Z953⟩,⟨Z1832,Z5648,Z1832,Z1832⟩,⟨(R u113 Z2549 113),Z6554,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z270,Z3694,Z270,Z270⟩,⟨(R Z1147 u88 88),Z5176,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2041,Z5856,Z2041,Z2041⟩,⟨Z2755,(R Z6771 u104 104),Z2755,Z2755⟩⟩,⟨⟨(R u65 Z446 65),Z3885,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1355,(R Z5347 u20 20),Z1355,Z1355⟩,⟨Z2219,Z6075,Z2219,Z2219⟩,⟨(R u64 (R u24 Z2855 24) 64),Z6994,(R u64 (R u24 Z2855 24) 64),(R u64 (R u24 Z2855 24) 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4697 u60 60) u124 124),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1508 29),(R (R Z5503 u60 60) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2359 109),Z6266,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7273,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3493,(R Z7805 u104 104),(R u1 Z99 1)⟩,⟨Z986,Z4896,Z986,Z986⟩,⟨Z1858,Z5694,Z1858,Z1858⟩,⟨(R u49 Z2588 49),(R Z6624 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z295,Z3756,Z295,Z295⟩,⟨Z1193,Z5209,Z1193,Z1193⟩,⟨(R u109 Z2110 109),Z5902,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2777,Z6843,Z2777,Z2777⟩⟩,⟨⟨(R Z506 u76 76),Z4134,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1390,(R Z5398 u20 20),Z1390,Z1390⟩,⟨(R u12 Z2257 12),Z6118,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u113 Z2927 113),Z7047,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z724,Z4763,Z724,Z724⟩,⟨(R u29 Z1565 29),Z5542,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6370 u104 104),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R u64 Z3216 64),Z7357,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3566,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R Z1041 u88 88),(R Z5084 u20 20),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1930,(R (R Z5780 u60 60) u124 124),Z1930,Z1930⟩,⟨(R (R Z2650 u20 20) u60 60),Z6678,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z332,Z3800,Z332,Z332⟩,⟨(R u29 Z1267 29),Z5280,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2159,Z5992,Z2159,Z2159⟩,⟨Z2815,Z6874,Z2815,Z2815⟩⟩,⟨⟨Z550,Z4314,Z550,Z550⟩,⟨Z1412,Z5418,Z1412,Z1412⟩,⟨(R u45 Z2306 45),Z6158,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2982,Z7178,Z2982,Z2982⟩⟩,⟨⟨(R u96 (R u80 Z817 80) 96),(R Z4790 u20 20),(R u96 (R u80 Z817 80) 96),(R u96 (R u80 Z817 80) 96)⟩,⟨(R u96 (R u80 Z1644 80) 96),(R (R Z5578 u60 60) u124 124),(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,⟨(R u49 Z2491 49),Z6426,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3319,(R Z7514 u104 104),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3386,Z7690,(R u65 Z29 65)⟩,⟨Z923,Z4822,Z923,Z923⟩,⟨(R Z1763 u97 97),Z5634,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6518,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3641,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1120,Z5148,Z1120,Z1120⟩,⟨(R Z1972 u104 104),(R (R Z5814 u60 60) u124 124),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2713 113),Z6737,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3857,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1337,(R Z5323 u20 20),Z1337,Z1337⟩,⟨Z2185,Z6038,Z2185,Z2185⟩,⟨Z2843,Z6925,Z2843,Z2843⟩⟩,⟨⟨(R u12 Z581 12),Z4454,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u93 Z1492 93),(R (R Z5478 u60 60) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2331 45),Z6216,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3043,Z7250,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3455,Z7751,(R u65 Z65 65)⟩,⟨(R Z960 u20 20),(R (R Z4873 u60 60) u124 124),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1836,Z5652,Z1836,Z1836⟩,⟨(R u113 Z2553 113),Z6562,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z281,Z3710,Z281,Z281⟩,⟨(R u24 Z1154 24),Z5183,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2045,Z5862,Z2045,Z2045⟩,⟨Z2762,Z6777,Z2762,Z2762⟩⟩,⟨⟨Z459,Z3990,Z459,Z459⟩,⟨Z1359,(R Z5358 u20 20),Z1359,Z1359⟩,⟨(R u99 Z2224 99),Z6082,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R u24 Z2859 24),(R Z7010 u104 104),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z671,Z4714,Z671,Z671⟩,⟨(R u96 (R u93 Z1527 93) 96),(R (R Z5507 u60 60) u124 124),(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u109 Z2363 109),Z6272,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7284,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3500,(R Z7810 u104 104),(R u65 Z116 65)⟩,⟨Z1019,(R (R Z4901 u60 60) u124 124),Z1019,Z1019⟩,⟨(R Z1870 u104 104),(R (R Z5699 u60 60) u124 124),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u113 Z2603 113),Z6636,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z299,Z3761,Z299,Z299⟩,⟨(R Z1198 u88 88),Z5218,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2122 109),Z5958,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2781,(R Z6857 u104 104),Z2781,Z2781⟩⟩,⟨⟨Z510,(R (R Z4178 u60 60) u124 124),Z510,Z510⟩,⟨Z1395,(R Z5402 u20 20),Z1395,Z1395⟩,⟨Z2273,Z6130,Z2273,Z2273⟩,⟨(R u113 Z2939 113),(R Z7087 u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z748 u16 16),Z4769,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1569 29),Z5549,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2421 109),Z6382,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R Z3258 u128 128),(R Z7372 u104 104),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨Z180,Z3575,Z180,Z180⟩,⟨(R u29 Z1057 29),Z5093,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1940,Z5784,Z1940,Z1940⟩,⟨(R (R Z2654 u20 20) u60 60),Z6683,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨(R u103 Z342 103),Z3813,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1292 93),(R (R Z5295 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2165,Z6004,Z2165,Z2165⟩,⟨(R u103 Z2819 103),Z6890,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z556,Z4331,Z556,Z556⟩,⟨(R u96 Z1440 96),Z5425,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u109 Z2314 109),Z6170,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2992,Z7205,Z2992,Z2992⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4796 u20 20) u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1723,Z5583,Z1723,Z1723⟩,⟨(R u49 Z2496 49),Z6434,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3327,(R Z7541 u104 104),Z3327,Z3327⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39353 ok39353)
