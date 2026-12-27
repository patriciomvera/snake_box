import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s18577 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 1080949680932519964) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 614467) (lf 140754334449752) (lf 614467) (lf 614467)) (node (lf 68727060930605) (lf 9076689904751377694788) (lf 68727060930605) (lf 68727060930605)) (lf 138546787147792)) (node (node (lf 1777801) (lf 900818887158333492) (lf 1777801) (lf 1777801)) (node (lf 8560262142083443769480) (lf 8560181037701221892104) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 7852679221) (lf 1008913530995081268)) (node (node (lf 128654404575394) (lf 8855446073854818779212) (lf 128654404575394) (lf 128654404575394)) (node (lf 12617996333166656897094) (lf 9003074034455920082956) (lf 12617996333166656897094) (lf 12617996333166656897094)) (lf 3187075) (lf 1135039058432458864)) (node (node (lf 6936804533563976614036) (lf 1130537657895387172) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1876163) (lf 1153018272770555942) (lf 1876163) (lf 1876163)) (lf 3391835) (lf 131948912230416))) (node (node (node (lf 11074183301) (lf 918828887755554860) (lf 11074183301) (lf 11074183301)) (node (lf 1026932878448541828) (lf 6789032397843495747592) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9298226494919463764140) (lf 7969930297422576746566) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 918820090991370268)) (node (node (lf 120958896808076) (lf 9298167918430513791028) (lf 120958896808076) (lf 120958896808076)) (node (lf 130306155323589) (lf 9076464693983683182604) (lf 130306155323589) (lf 130306155323589)) (lf 7986667575) (lf 109962102227016)) (node (node (lf 130304007577741) (lf 138546921832534) (lf 130304007577741) (lf 130304007577741)) (node (lf 761931) (lf 1153055654958497812) (lf 761931) (lf 761931)) (lf 3457321) (lf 1080949679992307728)) (node (node (lf 466999) (lf 1130512369932877872) (lf 466999) (lf 466999)) (node (lf 7315693637) (lf 9076897053841562697766) (lf 7315693637) (lf 7315693637)) (lf 3375473) (lf 810733698323693596))) (node (node (node (lf 42334217805837) (lf 1135006070465789998) (lf 42334217805837) (lf 42334217805837)) (node (lf 48933703852101) (lf 6789149491433807593480) (lf 48933703852101) (lf 48933703852101)) (node (lf 13577312604388730732592) (lf 9076870055333542608976) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 107212853723164)) (node (node (lf 3691372583) (lf 131948912214070) (lf 3691372583) (lf 3691372583)) (node (lf 1712209) (lf 9076545758776975998988) (lf 1712209) (lf 1712209)) (lf 7852466233) (lf 1135019264605519939)) (node (node (lf 1450033) (lf 1130534357481406472) (lf 1450033) (lf 1450033)) (node (lf 8389369941) (lf 9002803831672416895012) (lf 8389369941) (lf 8389369941)) (lf 3522871) (lf 5637521424)) (node (node (lf 2056363) (lf 1130537659237564472) (lf 2056363) (lf 2056363)) (node (lf 7449927719) (lf 8707836077074692112432) (lf 7449927719) (lf 7449927719)) (lf 3506557) (lf 810733703289798684))) (node (node (node (lf 5435957257) (lf 123151745450030) (lf 5435957257) (lf 5435957257)) (node (lf 128107668906183) (lf 9076590792574226530312) (lf 128107668906183) (lf 128107668906183)) (node (lf 132507057660081) (lf 1153055660595642472) (lf 132507057660081) (lf 132507057660081)) (lf 13086670894)) (node (node (lf 3288637449) (lf 1080973869248577608) (lf 3288637449) (lf 3288637449)) (node (lf 16175079633) (lf 7969876222341210996748) (lf 16175079633) (lf 16175079633)) (lf 114852565098911132447113276) (lf 123158389325910)) (node (node (lf 16308936883) (lf 1130512368053829652) (lf 16308936883) (lf 16308936883)) (node (lf 6510338129) (lf 1153035864822644772) (lf 6510338129) (lf 6510338129)) (lf 3375437) (lf 131948911968272)) (node (node (lf 12684992669) (lf 1130534361642156102) (lf 12684992669) (lf 12684992669)) (node (lf 925801) (lf 9076734934150581715000) (lf 925801) (lf 925801)) (lf 10939187216) (lf 8855355975473992138780)))) (node (node (node (node (lf 1089541) (lf 94563771727916) (lf 1089541) (lf 1089541)) (node (lf 1663171) (lf 1130538761970434152) (lf 1663171) (lf 1663171)) (node (lf 110016382146554406048989228) (lf 9076734940747651481668) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 13087260688)) (node (node (lf 14564139157) (lf 918833285667848244) (lf 14564139157) (lf 14564139157)) (node (lf 1679437) (lf 8560226073697495678984) (lf 1679437) (lf 1679437)) (lf 7852433461) (lf 98964502765620)) (node (node (lf 59926672416781) (lf 1135019264740130892) (lf 59926672416781) (lf 59926672416781)) (node (lf 1777753) (lf 1153055654421626892) (lf 1777753) (lf 1777753)) (lf 3514795) (lf 131949851967555)) (node (node (lf 9002857884217955877012) (lf 1130511269750145062) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1892547) (lf 8560118003799113007142) (lf 1892547) (lf 1892547)) (lf 3408225) (lf 1135030259721961488))) (node (node (node (lf 4764803079) (lf 94563772039212) (lf 4764803079) (lf 4764803079)) (node (lf 126457260597442) (lf 9076428662987640897544) (lf 126457260597442) (lf 126457260597442)) (node (lf 131957436268774) (lf 9076770970644182138950) (lf 131957436268774) (lf 131957436268774)) (lf 89620667351068)) (node (node (lf 1351843) (lf 109956800512054) (lf 1351843) (lf 1351843)) (node (lf 8707854109071898132676) (lf 7305649320498383061004) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2023666) (lf 1135017065582231619)) (node (node (lf 8707709976289488486564) (lf 1130480481410842632) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 679963) (lf 7674593222366639472676) (lf 679963) (lf 679963)) (lf 3457325) (lf 810742494416699408)) (node (node (lf 499755) (lf 1130533260654116912) (lf 499755) (lf 499755)) (node (lf 16443580645) (lf 8707691961886615994416) (lf 16443580645) (lf 16443580645)) (lf 3252619) (lf 85767678705692))) (node (node (node (lf 112711552966797) (lf 123151745204270) (lf 112711552966797) (lf 112711552966797)) (node (lf 48933166948361) (lf 8560036922513145774088) (lf 48933166948361) (lf 48933166948361)) (node (lf 132507192107185) (lf 1153049062452035672) (lf 132507192107185) (lf 132507192107185)) (lf 918828892922937388)) (node (node (lf 15436406946) (lf 138546787303478) (lf 15436406946) (lf 15436406946)) (node (lf 62128917192781) (lf 7674638245168773726220) (lf 62128917192781) (lf 62128917192781)) (lf 1693418338862694456) (lf 112163273293900)) (node (node (lf 3288719377) (lf 747674506507804684) (lf 3288719377) (lf 3288719377)) (node (lf 8389369885) (lf 7969822192339821985828) (lf 8389369885) (lf 8389369885)) (lf 3522875) (lf 138546786975760)) (node (node (lf 4094074909) (lf 1130517868833275972) (lf 4094074909) (lf 4094074909)) (node (lf 16577798375) (lf 1153049059767681072) (lf 16577798375) (lf 16577798375)) (lf 3408255) (lf 85767678771228))) (node (node (node (lf 29139004465157) (lf 138546787303470) (lf 29139004465157) (lf 29139004465157)) (node (lf 114912455598217) (lf 7969822176946659196936) (lf 114912455598217) (lf 114912455598217)) (node (lf 141303419117745) (lf 1153055660864077932) (lf 141303419117745) (lf 141303419117745)) (lf 123156241842222)) (node (node (lf 7046733833) (lf 109959619199048) (lf 7046733833) (lf 7046733833)) (node (lf 132506252353737) (lf 7969930265536739541004) (lf 132506252353737) (lf 132506252353737)) (lf 9445872513899808129212) (lf 138546787303491)) (node (node (lf 31339638579221) (lf 1130534358286712852) (lf 31339638579221) (lf 31339638579221)) (node (lf 141302345474265) (lf 9076861023945032040484) (lf 141302345474265) (lf 141302345474265)) (lf 3490125) (lf 112155823800336)) (node (node (lf 8523341879) (lf 1130522267685158992) (lf 8523341879) (lf 8523341879)) (node (lf 132506789388489) (lf 8781695115361749106744) (lf 132506789388489) (lf 132506789388489)) (lf 112163272884240) (lf 1008892084881096732)))) (node (node (node (node (lf 4630814725) (lf 94563771793452) (lf 4630814725) (lf 4630814725)) (node (lf 97926681079912863791333380) (lf 1130538762238869612) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 139104396091597) (lf 9076770969544670511172) (lf 139104396091597) (lf 139104396091597)) (lf 85766403637276)) (node (node (lf 1286173) (lf 98961818550324) (lf 1286173) (lf 1286173)) (node (lf 59928820162573) (lf 9076770936559321677832) (lf 59928820162573) (lf 59928820162573)) (lf 1135041812513980596) (lf 123158389325878)) (node (node (lf 90673421238059478307651596) (lf 1135030259721961556) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 53332287348809) (lf 9002758786880050085908) (lf 53332287348809) (lf 53332287348809)) (lf 3227913) (lf 138551552360572)) (node (node (lf 93696104730989123407855654) (lf 1130531060959739942) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1925283) (lf 7674728331454972461094) (lf 1925283) (lf 1925283)) (lf 3514795) (lf 138546921832464))) (node (node (node (lf 4899086345) (lf 94566456410156) (lf 4899086345) (lf 4899086345)) (node (lf 57729259987013) (lf 7231862342004387381256) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129856946225) (lf 8560262142076933308496) (lf 62129856946225) (lf 62129856946225)) (lf 1008913529384468508)) (node (node (lf 1351717) (lf 109959619084342) (lf 1351717) (lf 1351717)) (node (lf 8707854107422429315212) (lf 9076536751577721241612) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7986913385) (lf 112155823800355)) (node (node (lf 8707709976289488437388) (lf 1130500272620437512) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 2056395) (lf 9002758795676143108132) (lf 2056395) (lf 2056395)) (lf 3457327) (lf 94563771711504)) (node (node (lf 516123) (lf 140754334122032) (lf 516123) (lf 516123)) (node (lf 15906676933) (lf 8560181059691454447664) (lf 15906676933) (lf 15906676933)) (lf 3506553) (lf 85770363060252))) (node (node (node (lf 112161730035853) (lf 109956800512046) (lf 112161730035853) (lf 112161730035853)) (node (lf 57729796874249) (lf 1153012773199069192) (lf 57729796874249) (lf 57729796874249)) (node (lf 141303419363537) (lf 9076897081329353392216) (lf 141303419363537) (lf 141303419363537)) (lf 1008913530458210348)) (node (node (lf 7046750245) (lf 1135039055815114806) (lf 7046750245) (lf 7046750245)) (node (lf 62127843385361) (lf 9076590794773249785868) (lf 62127843385361) (lf 62127843385361)) (lf 1040507) (lf 123158389325908)) (node (node (lf 7583703085) (lf 1130511268005314572) (lf 7583703085) (lf 7583703085)) (node (lf 16980353229) (lf 8560172045895129923620) (lf 16980353229) (lf 16980353229)) (lf 3195205) (lf 98961818288144)) (node (node (lf 8389107741) (lf 1130534361507938372) (lf 8389107741) (lf 8389107741)) (node (lf 16040911047) (lf 9076870037741356564528) (lf 16040911047) (lf 16040911047)) (lf 3539327) (lf 85770363125788))) (node (node (node (lf 12147990677) (lf 123153758814254) (lf 12147990677) (lf 12147990677)) (node (lf 128107668971721) (lf 7305793433487435923464) (lf 128107668971721) (lf 128107668971721)) (lf 7986913395) (lf 138546787147822)) (node (node (lf 7046897673) (lf 112155958083660) (lf 7046897673) (lf 7046897673)) (node (lf 48933972254741) (lf 9076734909961325903884) (lf 48933972254741) (lf 48933972254741)) (lf 14093884496544902398014) (lf 1080987063388209219)) (node (node (lf 93089501971846011145191444) (lf 1130494776941264932) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 123709823844560) (lf 1153056755543883812) (lf 123709823844560) (lf 123709823844560)) (lf 3424597) (lf 1135019264605519888)) (node (node (lf 17248526513) (lf 1130537660848177232) (lf 17248526513) (lf 17248526513)) (node (lf 128108541542600) (lf 9003074058645175894072) (lf 128108541542600) (lf 128108541542600)) (lf 5771911184) (lf 1008892084881113116)))) (node (node (node (node (lf 13221568645) (lf 900814489111822380) (lf 13221568645) (lf 13221568645)) (node (lf 1026932878649893058) (lf 1130538762775740532) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 9298240007368016167116) (lf 1153049061109858372) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 85766403702812)) (node (node (lf 85837127663780156267462668) (lf 1008905279020646452) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 100344827885064449117683724) (lf 9076861008551869251592) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 138554908639412) (lf 13087260726)) (node (node (lf 130303739125901) (lf 1135030259721961558) (lf 130303739125901) (lf 130303739125901)) (node (lf 6510288981) (lf 9076770943156391444500) (lf 6510288981) (lf 6510288981)) (lf 3440925) (lf 918820090991050768)) (node (node (lf 11437512784544503578662) (lf 1130538757541249062) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1876069) (lf 8560262118987189125158) (lf 1876069) (lf 1876069)) (lf 3342691) (lf 774704903452196892))) (node (node (node (lf 1155085) (lf 918833285130780718) (lf 1155085) (lf 1155085)) (node (lf 44535120453641) (lf 8707601867903835865096) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129454063665) (lf 9076843033735778336848) (lf 62129454063665) (lf 62129454063665)) (lf 1134992876326379548)) (node (node (lf 1026919682631049378) (lf 1080976068271767606) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1958097) (lf 7674593209172499939340) (lf 1958097) (lf 1958097)) (lf 7986815033) (lf 1008918477656555596)) (node (node (lf 91277957943850287122169894) (lf 1130517864806744072) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 6510321741) (lf 7674638258362913259556) (lf 6510321741) (lf 6510321741)) (lf 3359031) (lf 94566456066064)) (node (node (lf 1548459) (lf 1130522266074546232) (lf 1548459) (lf 1548459)) (node (lf 15369543845) (lf 9002947953457562779696) (lf 15369543845) (lf 15369543845)) (lf 3391869) (lf 810733700605444124))) (node (node (node (lf 3288473613) (lf 1008918473160097838) (lf 3288473613) (lf 3288473613)) (node (lf 128106595147973) (lf 7969786148149640167432) (lf 128106595147973) (lf 128106595147973)) (node (lf 132507057856721) (lf 9076861061328427384936) (lf 132507057856721) (lf 132507057856721)) (lf 94568939765804)) (node (node (lf 3825524745) (lf 8855355999663247949896) (lf 3825524745) (lf 3825524745)) (node (lf 15101206733) (lf 8707691942095406694412) (lf 15101206733) (lf 15101206733)) (lf 2072701) (lf 138546787287107)) (node (node (lf 16107577516) (lf 1130533258238197772) (lf 16107577516) (lf 16107577516)) (node (lf 6510338135) (lf 7969930278730879074340) (lf 6510338135) (lf 6510338135)) (lf 3162439) (lf 112155286749200)) (node (node (lf 2072765) (lf 1130517868967493702) (lf 2072765) (lf 2072765)) (node (lf 15503777959) (lf 7674728341350577111096) (lf 15503777959) (lf 15503777959)) (lf 107213926793232) (lf 900805695837372444))) (node (node (node (lf 1220745) (lf 98961684086836) (lf 1220745) (lf 1220745)) (node (lf 8560262142083443769540) (lf 9076680864566774104072) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16577880275) (lf 98966985932852)) (node (node (lf 3154485291) (lf 1008918473160179788) (lf 3154485291) (lf 3154485291)) (node (lf 102762089264516544363790356) (lf 8707908114877520871436) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 17249050865) (lf 1135030264486920288)) (node (node (lf 101716973740197) (lf 1130522264732368932) (lf 101716973740197) (lf 101716973740197)) (node (lf 106994141370981130044981282) (lf 8560081975002093977638) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408215) (lf 131948912214032)) (node (node (lf 17181409456) (lf 1130533263338471512) (lf 17181409456) (lf 17181409456)) (node (lf 16040960235) (lf 9076897063737167347768) (lf 16040960235) (lf 16040960235)) (lf 123158389325840) (lf 8855446047466539712540))))) (node (node (node (node (node (lf 1335429) (lf 1134992876461064220) (lf 1335429) (lf 1335429)) (node (lf 680003) (lf 1130533264412213352) (lf 680003) (lf 680003)) (node (lf 62129722466349) (lf 1153030369411907652) (lf 62129722466349) (lf 62129722466349)) (lf 138551552344080)) (node (node (lf 1777849) (lf 8265042163909842763828) (lf 1777849) (lf 1777849)) (node (lf 8560262142083443753096) (lf 9076689871766028861448) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 8389566549) (lf 1080962877555081268)) (node (node (lf 1417261) (lf 1008918475173527628) (lf 1417261) (lf 1417261)) (node (lf 12618104422856315822162) (lf 9076861010750892507148) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 3326211) (lf 1135039055815114819)) (node (node (lf 9002857885867424759972) (lf 140754334023716) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1876131) (lf 7231952430489609371686) (lf 1876131) (lf 1876131)) (lf 3440987) (lf 138546787303440))) (node (node (node (lf 13221666949) (lf 8265060173910305767468) (lf 13221666949) (lf 13221666949)) (node (lf 1630279) (lf 7674476113383164837896) (lf 1630279) (lf 1630279)) (node (lf 9298240007367613317292) (lf 8560226107782356140102) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 918841536836894748)) (node (node (lf 6509797393) (lf 1008905281033994292) (lf 6509797393) (lf 6509797393)) (node (lf 114912724033677) (lf 6125057699778824273932) (lf 114912724033677) (lf 114912724033677)) (lf 69826975031351) (lf 109956934729795)) (node (node (lf 103915460010125) (lf 9298240000213807661152) (lf 103915460010125) (lf 103915460010125)) (node (lf 761883) (lf 6494001601647080685604) (lf 761883) (lf 761883)) (lf 3375405) (lf 1134992876326060048)) (node (node (lf 466997) (lf 1130517867491098672) (lf 466997) (lf 466997)) (node (lf 7852564549) (lf 1153055656166457382) (lf 7852564549) (lf 7852564549)) (lf 3408241) (lf 85765531222044))) (node (node (node (lf 95118293049477) (lf 98964502642734) (lf 95118293049477) (lf 95118293049477)) (node (lf 57729796874309) (lf 7231871349203642138632) (lf 57729796874309) (lf 57729796874309)) (node (lf 132507192107241) (lf 1153055658985029712) (lf 132507192107241) (lf 132507192107241)) (lf 810742501865848876)) (node (node (lf 1368226) (lf 138546787287094) (lf 1368226) (lf 1368226)) (node (lf 53331750395977) (lf 6789194529629104635916) (lf 53331750395977) (lf 53331750395977)) (lf 7047159865) (lf 1135019269370642508)) (node (node (lf 3288719405) (lf 1130537656016338952) (lf 3288719405) (lf 3288719405)) (node (lf 6241820701) (lf 1153018272636338212) (lf 6241820701) (lf 6241820701)) (lf 3359035) (lf 5771739152)) (node (node (lf 137451571396778) (lf 1130538758749208632) (lf 137451571396778) (lf 137451571396778)) (node (lf 7986798663) (lf 9076770958549554233392) (lf 7986798663) (lf 7986798663)) (lf 3539325) (lf 900805692213346332))) (node (node (node (lf 5436219409) (lf 8456405038) (lf 5436219409) (lf 5436219409)) (node (lf 119310502125705) (lf 1153018270757289992) (lf 119310502125705) (lf 119310502125705)) (node (lf 141303419314385) (lf 1153056760107286632) (lf 141303419314385) (lf 141303419314385)) (lf 109964249595950)) (node (node (lf 7046832165) (lf 1135017065582329928) (lf 7046832165) (lf 7046832165)) (node (lf 123709085556937) (lf 8560172032700990390284) (lf 123709085556937) (lf 123709085556937)) (lf 141304224719085) (lf 131952334995542)) (node (node (lf 133052988022946) (lf 1130517865612050452) (lf 133052988022946) (lf 133052988022946)) (node (lf 6510288977) (lf 8560262117887677497380) (lf 6510288977) (lf 6510288977)) (lf 3391821) (lf 138546787041296)) (node (node (lf 16980091053) (lf 1130537660177088582) (lf 16980091053) (lf 16980091053)) (node (lf 7584161865) (lf 8560262128882793775160) (lf 7584161865) (lf 7584161865)) (lf 13086670864) (lf 9298077833243826683932)))) (node (node (node (node (lf 4630585349) (lf 1008900880973807660) (lf 4630585349) (lf 4630585349)) (node (lf 1728707) (lf 140754334580840) (lf 1728707) (lf 1728707)) (node (lf 132507057873069) (lf 1153035866970128452) (lf 132507057873069) (lf 132507057873069)) (lf 774708756574732316)) (node (node (lf 14564139145) (lf 8265060178308352278580) (lf 14564139145) (lf 14564139145)) (node (lf 59928820162635) (lf 9076734907762302648328) (lf 59928820162635) (lf 59928820162635)) (lf 68727329169461) (lf 107214464335924)) (node (node (lf 59926403915789) (lf 123151745466452) (lf 59926403915789) (lf 59926403915789)) (node (lf 53332287348821) (lf 1153056753933271052) (lf 53332287348821) (lf 53332287348821)) (lf 3547567) (lf 131954482593904)) (node (node (lf 9002857885867424645268) (lf 1130512369261789222) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1892515) (lf 8707691956389057855526) (lf 1892515) (lf 1892515)) (lf 3440993) (lf 123153758814224))) (node (node (node (lf 4765048839) (lf 94566456393772) (lf 4765048839) (lf 4765048839)) (node (lf 1646665) (lf 6125057697579801018376) (lf 1646665) (lf 1646665)) (node (lf 1974385) (lf 1153040265150922822) (lf 1974385) (lf 1974385)) (lf 85767678877724)) (node (node (lf 1368227) (lf 109956934729782) (lf 1368227) (lf 1368227)) (node (lf 8117504253868195217548) (lf 7969732107153134878732) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16577872102) (lf 1135017070347386952)) (node (node (lf 8707655931444491223180) (lf 1130493675550572552) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 104576584825608356753915930) (lf 7969741127546529169444) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3506477) (lf 94561624227856)) (node (node (lf 499739) (lf 1130534360165761072) (lf 499739) (lf 499739)) (node (lf 15638241477) (lf 8781478938181588418608) (lf 15638241477) (lf 15638241477)) (lf 3375481) (lf 1008892084880785436))) (node (node (node (lf 94568470126724) (lf 131948911968302) (lf 94568470126724) (lf 94568470126724)) (node (lf 57729259970569) (lf 8707610875103090622472) (lf 57729259970569) (lf 57729259970569)) (node (lf 141303419363561) (lf 9003074076237361938520) (lf 141303419363561) (lf 141303419363561)) (lf 918841537910636588)) (node (node (lf 3288653861) (lf 1080987063388209206) (lf 3288653861) (lf 3288653861)) (node (lf 53331750395921) (lf 7969786150348663422988) (lf 53331750395921) (lf 53331750395921)) (lf 1693418338057388088) (lf 5772050499)) (node (node (lf 7583703087) (lf 1130494775330652172) (lf 7583703087) (lf 7583703087)) (node (lf 15101305037) (lf 8560118002699601379364) (lf 15101305037) (lf 15101305037)) (lf 3350935) (lf 8456093712)) (node (node (lf 8389107765) (lf 1130522266879852612) (lf 8389107765) (lf 8389107765)) (node (lf 15638257863) (lf 9003074054247129382960) (lf 15638257863) (lf 15638257863)) (lf 3441023) (lf 1008892084880850972))) (node (node (node (lf 46732801187861) (lf 8456421422) (lf 46732801187861) (lf 46732801187861)) (node (lf 128107668906181) (lf 8560117987306438590472) (lf 128107668906181) (lf 128107668906181)) (node (lf 9445818464107210014928) (lf 1153056760509939822) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 123158389325870)) (node (node (lf 3825606665) (lf 1008916276150272072) (lf 3825606665) (lf 3825606665)) (node (lf 5839167571) (lf 8560226075896518934540) (lf 5839167571) (lf 5839167571)) (lf 9335178535360133824700) (lf 8456421443)) (node (node (lf 31339638464533) (lf 1130537656821645332) (lf 31339638464533) (lf 31339638464533)) (node (lf 141302345474257) (lf 1153051257985663012) (lf 141302345474257) (lf 141302345474257)) (lf 3244369) (lf 112155958018064)) (node (node (lf 8523341871) (lf 1130531063778312272) (lf 8523341871) (lf 8523341871)) (node (lf 1080992019110461640) (lf 9003056044246666379320) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 10939432976) (lf 1080949679992766492)))) (node (node (node (node (lf 9463472261) (lf 1008900880973873196) (lf 9463472261) (lf 9463472261)) (node (lf 97926681115941660810297348) (lf 140754334613612) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 139104396091565) (lf 1153040265016705092) (lf 139104396091565) (lf 139104396091565)) (lf 107212853067804)) (node (node (lf 1946329101) (lf 1008905279020630068) (lf 1946329101) (lf 1946329101)) (node (lf 59928551661581) (lf 1153040260990173192) (lf 59928551661581) (lf 59928551661581)) (lf 138554908754100) (lf 131952334995510)) (node (node (lf 90673421238059478307602444) (lf 123153758814292) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 6510288983) (lf 9002803822876323872788) (lf 6510288983) (lf 6510288983)) (lf 3277077) (lf 85764994203664)) (node (node (lf 11437512784544570728498) (lf 1130533259983028262) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 1990851) (lf 8707745999584586399782) (lf 1990851) (lf 1990851)) (lf 3162467) (lf 774704900902060060))) (node (node (node (lf 9740205138888510980100) (lf 8855446056262632734764) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 40136939708425) (lf 7674584199774221926408) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856913457) (lf 8707836094666878156880) (lf 62129856913457) (lf 62129856913457)) (lf 1080953531236483100)) (node (node (lf 3557138469) (lf 112155823800374) (lf 3557138469) (lf 3557138469)) (node (lf 8707854109071898083468) (lf 1153011673955860492) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7986913369) (lf 112155823800387)) (node (node (lf 61026184060967) (lf 1130504670667014152) (lf 61026184060967) (lf 61026184060967)) (node (lf 137453719142602) (lf 1153012775078117412) (lf 137453719142602) (lf 137453719142602)) (lf 3391797) (lf 1008900880973791248)) (node (node (lf 417835) (lf 1130511270958104632) (lf 417835) (lf 417835)) (node (lf 15906676901) (lf 8707755012281399296048) (lf 15906676901) (lf 15906676901)) (lf 3187075) (lf 810733698457960476))) (node (node (node (lf 918828892453707908) (lf 1008916274136809518) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 57730333745161) (lf 6789194527430081380360) (lf 57730333745161) (lf 57730333745161)) (node (lf 141303419363505) (lf 1153055659521900632) (lf 141303419363505) (lf 141303419363505)) (lf 1080971124496269356)) (node (node (lf 3825606695) (lf 131949851967542) (lf 3825606695) (lf 3825606695)) (node (lf 62128917192721) (lf 1153018271025725452) (lf 62128917192721) (lf 62128917192721)) (lf 2072827) (lf 131952334995540)) (node (node (lf 62125695672337) (lf 1130512367516958732) (lf 62125695672337) (lf 62125695672337)) (node (lf 14832738461) (lf 8707745998485074772004) (lf 14832738461) (lf 14832738461)) (lf 3227973) (lf 1008905279020367888)) (node (node (lf 1548469) (lf 1130537660042870852) (lf 1548469) (lf 1548469)) (node (lf 16040911015) (lf 1153052358302613552) (lf 16040911015) (lf 16040911015)) (lf 85766403489808) (lf 7527172387765978988572))) (node (node (node (lf 12147925125) (lf 1135039055815114798) (lf 12147925125) (lf 12147925125)) (node (lf 119311039013001) (lf 7674728314962298044424) (lf 119311039013001) (lf 119311039013001)) (lf 16577896691) (lf 10939777070)) (node (node (lf 10920724719606016802824) (lf 1080976068271833164) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 64327403610133) (lf 1153035863212032012) (lf 64327403610133) (lf 64327403610133)) (lf 14093884496544365527102) (lf 1080987068958376032)) (node (node (lf 93091568025198314593337380) (lf 1130500274499485732) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 140752589652184) (lf 6789194543922755797030) (lf 140752589652184) (lf 140752589652184)) (lf 3473749) (lf 112158642372624)) (node (node (lf 17248493745) (lf 1130538760359821392) (lf 17248493745) (lf 17248493745)) (node (lf 131957033582792) (lf 9076861034940148318264) (lf 131957033582792) (lf 131957033582792)) (lf 13086933008) (lf 1080949679992782876)))) (node (node (node (node (lf 10000375941) (lf 8265042159511796252716) (lf 10000375941) (lf 10000375941)) (node (lf 918844288368394372) (lf 140754334679156) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9298240007368016167084) (lf 9076861041537218084932) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 900805692213452828)) (node (node (lf 103364630315148) (lf 1080962874132316212) (lf 103364630315148) (lf 103364630315148)) (node (lf 100344827939109294114947084) (lf 9076870015751124008968) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 2023543) (lf 918844280247222307)) (node (node (lf 103915728511141) (lf 123153758814294) (lf 103915728511141) (lf 103915728511141)) (node (lf 5973385289) (lf 9076861015148939018260) (lf 5973385289) (lf 5973385289)) (lf 3473693) (lf 85767544340496)) (node (node (lf 1515577) (lf 140754334040102) (lf 1515577) (lf 1515577)) (node (lf 7315726437) (lf 1153049059096592422) (lf 7315726437) (lf 7315726437)) (lf 3244397) (lf 774704903586414620))) (node (node (node (lf 24740957921293) (lf 98961684070446) (lf 24740957921293) (lf 24740957921293)) (node (lf 57730333745223) (lf 9002749773083725561864) (lf 57730333745223) (lf 57730333745223)) (node (lf 13577312605488510992432) (lf 1153049061915164752) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 1135014318951071772)) (node (node (lf 1026915284114751620) (lf 1135019264605519926) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663175) (lf 8560036924712169029644) (lf 1663175) (lf 1663175)) (lf 7986683961) (lf 1008918473160097859)) (node (node (lf 11142328842871013457958) (lf 1130522262853320712) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 8389402717) (lf 7969786163542802956324) (lf 8389402717) (lf 8389402717)) (lf 3408183) (lf 98959536537616)) (node (node (lf 2056381) (lf 1130531062167699512) (lf 2056381) (lf 2056381)) (node (lf 1892455) (lf 9076734929752535203888) (lf 1892455) (lf 1892455)) (lf 3416479) (lf 8264952078723155656732))) (node (node (node (lf 5435957261) (lf 1080976068271767598) (lf 5435957261) (lf 5435957261)) (node (lf 110514274869385) (lf 8560081958509419560968) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507057856689) (lf 1153051262549065832) (lf 132507057856689) (lf 132507057856689)) (lf 107213927465004)) (node (node (lf 7046897703) (lf 9298077857433082495048) (lf 7046897703) (lf 7046897703)) (node (lf 16174948557) (lf 9002839847275296391180) (lf 16174948557) (lf 16174948557)) (lf 14020088513050675347548) (lf 138551552344148)) (node (node (lf 1466419) (lf 1130534357749841932) (lf 1466419) (lf 1466419)) (node (lf 8523620447) (lf 8560226089090658467876) (lf 8523620447) (lf 8523620447)) (lf 3211591) (lf 5637586960)) (node (node (lf 12685058221) (lf 1130522267014070342) (lf 12685058221) (lf 12685058221)) (node (lf 1908841) (lf 8560172056890246201400) (lf 1908841) (lf 1908841)) (lf 10939121680) (lf 918820091528314908))) (node (node (node (lf 1515669) (lf 1008905279020384308) (lf 1515669) (lf 1515669)) (node (lf 7969930299079227113608) (lf 1153029265873731592) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16309182643) (lf 107214463991860)) (node (node (lf 3154468875) (lf 1080976068271849548) (lf 3154468875) (lf 3154468875)) (node (lf 102762974726248130400632852) (lf 9003056020057410568204) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 17249050849) (lf 123156242088032)) (node (node (lf 101716973625493) (lf 1130531060825522212) (lf 101716973625493) (lf 101716973625493)) (node (lf 1892581) (lf 8707655927592038826022) (lf 1892581) (lf 1892581)) (lf 3424599) (lf 138546787287056)) (node (node (lf 17181376688) (lf 1130534362850115672) (lf 17181376688) (lf 17181376688)) (node (lf 1941613) (lf 7674737355146901635140) (lf 1941613) (lf 1941613)) (lf 131952334995472) (lf 9298167905236374257692))))) (node (node (node (node (node (lf 1597573) (lf 810742494416715820) (lf 1597573) (lf 1597573)) (node (lf 1614019) (lf 1130534363923857512) (lf 1614019) (lf 1614019)) (node (lf 68726792233005) (lf 7969930296323065118788) (lf 68726792233005) (lf 68726792233005)) (lf 10939777040)) (node (node (lf 12416360585) (lf 9298059832039456702516) (lf 12416360585) (lf 12416360585)) (node (lf 1679563) (lf 1153030365385375752) (lf 1679563) (lf 1679563)) (lf 8389566517) (lf 1135006073083625524)) (node (node (lf 26941055082509) (lf 9298239989218691383372) (lf 26941055082509) (lf 26941055082509)) (node (lf 12618104422856315822150) (lf 1153051256375050252) (lf 12618104422856315822150) (lf 12618104422856315822150)) (lf 3449251) (lf 1135039060579942512)) (node (node (lf 9002857885867424759956) (lf 1130500274633703462) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1925351) (lf 7674674288259443916838) (lf 1925351) (lf 1925351)) (lf 3318163) (lf 8456421392))) (node (node (node (lf 13221798021) (lf 9298077842039919706156) (lf 13221798021) (lf 13221798021)) (node (lf 12027736542807803314182) (lf 8559919828922833928200) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1957999) (lf 1153035867104346182) (lf 1957999) (lf 1957999)) (lf 85767544659996)) (node (node (lf 319523) (lf 9298239976024551850036) (lf 319523) (lf 319523)) (node (lf 130306960662733) (lf 6493992581253686394892) (lf 130306960662733) (lf 130306960662733)) (lf 16577872102) (lf 109964249710664)) (node (node (lf 130303739076749) (lf 1080987064327864416) (lf 130303739076749) (lf 130303739076749)) (node (lf 778315) (lf 6789149506826970382372) (lf 778315) (lf 778315)) (lf 3391789) (lf 85770362912784)) (node (node (lf 1515701) (lf 1130522265537675312) (lf 1515701) (lf 1515701)) (node (lf 6778560549) (lf 1153056755678101542) (lf 6778560549) (lf 6778560549)) (lf 3457393) (lf 918820090991198236))) (node (node (node (lf 112710479093893) (lf 112155286749230) (lf 112710479093893) (lf 112710479093893)) (node (lf 44535120437257) (lf 7674593206973476683784) (lf 44535120437257) (lf 44535120437257)) (node (lf 141303419363565) (lf 9003056061838852423768) (lf 141303419363565) (lf 141303419363565)) (lf 94568939175980)) (node (node (lf 15436406946) (lf 123151745466422) (lf 15436406946) (lf 15436406946)) (node (lf 62127843418185) (lf 7231916387398939181068) (lf 62127843418185) (lf 62127843418185)) (lf 1693418338862825560) (lf 112161125810252)) (node (node (lf 26941189365777) (lf 1130538755527983112) (lf 26941189365777) (lf 26941189365777)) (node (lf 8389369933) (lf 7231952429390097743908) (lf 8389369933) (lf 8389369933)) (lf 3391803) (lf 123151745138704)) (node (node (lf 1548349) (lf 140754334187576) (lf 1548349) (lf 1548349)) (node (lf 6912794663) (lf 8707908134668730171440) (lf 6912794663) (lf 6912794663)) (lf 3359103) (lf 918820090991263772))) (node (node (node (lf 1220629) (lf 123151745466414) (lf 1220629) (lf 1220629)) (node (lf 128106595147913) (lf 7231952413996934955016) (lf 128106595147913) (lf 128106595147913)) (node (lf 141303419314353) (lf 9076870070726705397868) (lf 141303419314353) (lf 141303419314353)) (lf 112161125400622)) (node (node (lf 3825508361) (lf 109959619182664) (lf 3825508361) (lf 3825508361)) (node (lf 132505178579145) (lf 8560181039900245147660) (lf 132505178579145) (lf 132505178579145)) (lf 9445872513900345131196) (lf 131948912230467)) (node (node (lf 1482805) (lf 1130522263658627092) (lf 1482805) (lf 1482805)) (node (lf 12986944728738600517712) (lf 8707836070477622345764) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3440973) (lf 8456159248)) (node (node (lf 16980091037) (lf 1130538759688732742) (lf 16980091037) (lf 16980091037)) (node (lf 860233) (lf 9002983986652628320312) (lf 860233) (lf 860233)) (lf 109964249595920) (lf 918820094346887196)))) (node (node (node (node (lf 4630618117) (lf 7527082324569524437036) (lf 4630618117) (lf 4630618117)) (node (lf 46734412161093) (lf 1130534364192292972) (lf 46734412161093) (lf 46734412161093)) (node (lf 139104396091621) (lf 8560262135479863541828) (lf 139104396091621) (lf 139104396091621)) (lf 878296495806578716)) (node (node (lf 118759605043336) (lf 9298077846437966217268) (lf 118759605043336) (lf 118759605043336)) (node (lf 59928820162629) (lf 1153035862943596552) (lf 59928820162629) (lf 59928820162629)) (lf 139104664461493) (lf 109955995164726)) (node (node (lf 90671650296583557193433100) (lf 138546787303508) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 48934106603593) (lf 9002749779680795328532) (lf 48934106603593) (lf 48934106603593)) (lf 3383707) (lf 138549404876924)) (node (node (lf 65424633258023) (lf 1130517866820010022) (lf 65424633258023) (lf 65424633258023)) (node (lf 1990891) (lf 9002839861568947552294) (lf 1990891) (lf 1990891)) (lf 3473761) (lf 1135039055815114768))) (node (node (node (lf 1122313) (lf 1008900880974135340) (lf 1122313) (lf 1122313)) (node (lf 44535120453701) (lf 6493992579054663139336) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129856946281) (lf 9076843028238220197958) (lf 62129856946281) (lf 62129856946281)) (lf 107212853395484)) (node (node (lf 1400995) (lf 1008916274136809526) (lf 1400995) (lf 1400995)) (node (lf 8707800064226900869260) (lf 8707601870102859120652) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2023654) (lf 109959619084355)) (node (node (lf 8707709976289488486540) (lf 747672307484549128) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1810635) (lf 8560036937906308562980) (lf 1810635) (lf 1810635)) (lf 3359023) (lf 918828887084204048)) (node (node (lf 516147) (lf 1130537658700693552) (lf 516147) (lf 516147)) (node (lf 15638241445) (lf 1153022671488221232) (lf 15638241445) (lf 15638241445)) (lf 3424633) (lf 1080949679992455196))) (node (node (node (lf 112160656171140) (lf 138546787041326) (lf 112160656171140) (lf 112160656171140)) (node (lf 57730333810761) (lf 9002758780282980319240) (lf 57730333810761) (lf 57730333810761)) (node (lf 132507192074449) (lf 9076861052532334362712) (lf 132507192074449) (lf 132507192074449)) (lf 1008900885470511148)) (node (node (lf 3825524773) (lf 1135030259721961526) (lf 3825524773) (lf 3825524773)) (node (lf 62127843418129) (lf 8707655913298387664908) (lf 62127843418129) (lf 62127843418129)) (lf 1693417238545760312) (lf 13086933076)) (node (node (lf 62125695688721) (lf 1130500272888872972) (lf 62125695688721) (lf 62125695688721)) (node (lf 16980386013) (lf 8707691955289546227748) (lf 16980386013) (lf 16980386013)) (lf 3547567) (lf 918833285130780688)) (node (node (lf 4094009373) (lf 1130531062973005892) (lf 4094009373) (lf 4094009373)) (node (lf 15638257831) (lf 9076861030542101807152) (lf 15638257831) (lf 15638257831)) (lf 3473791) (lf 1080949679992520732))) (node (node (node (lf 10182981059645553156100) (lf 1080987063388209198) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 119310502109321) (lf 8707691939896383438856) (lf 119310502109321) (lf 119310502109321)) (node (lf 8892402629997261095088) (lf 1153056760912593012) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 131952334995502)) (node (node (lf 7046897713) (lf 1080973870188331080) (lf 7046897713) (lf 7046897713)) (node (lf 16242073794) (lf 8707800028486463782924) (lf 16242073794) (lf 16242073794)) (lf 14093884496544902529118) (lf 13087260758)) (node (node (lf 64325255864357) (lf 140754333892628) (lf 64325255864357) (lf 64325255864357)) (node (lf 141302345441489) (lf 9076897052742051069988) (lf 141302345441489) (lf 141302345441489)) (lf 3375445) (lf 1008918473160097808)) (node (node (lf 12685090993) (lf 1130533262801600592) (lf 12685090993) (lf 12685090993)) (node (lf 131957033582820) (lf 9076843020541638803512) (lf 131957033582820) (lf 131957033582820)) (lf 5637693456) (lf 1134992876326518812)))) (node (node (node (node (lf 10000343173) (lf 1080958476085542956) (lf 10000343173) (lf 10000343173)) (node (lf 112713432342661) (lf 1130537662861443182) (lf 112713432342661) (lf 112713432342661)) (node (lf 132507057627309) (lf 8707908145663846449220) (lf 132507057627309) (lf 132507057627309)) (lf 810737553593761820)) (node (node (lf 6241361941) (lf 1080962874132299828) (lf 6241361941) (lf 6241361941)) (node (lf 100344827939109294114947140) (lf 9076842994153359736840) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 134706416615604) (lf 138549404860470)) (node (node (lf 97318390292645) (lf 138546921832532) (lf 97318390292645) (lf 97318390292645)) (node (lf 5973401673) (lf 8560117993903508357140) (lf 5973401673) (lf 5973401673)) (lf 3375389) (lf 810733698323546128)) (node (node (lf 11437512781245968695334) (lf 1130534359494672422) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1990819) (lf 8560226090190170095654) (lf 1990819) (lf 1990819)) (lf 3195235) (lf 6641602571436743295004))) (node (node (node (lf 13490004101) (lf 9298167914032467279916) (lf 13490004101) (lf 13490004101)) (node (lf 48933703852103) (lf 7969732104954111623176) (lf 48933703852103) (lf 48933703852103)) (node (lf 62129722695761) (lf 9002983999846767853648) (lf 62129722695761) (lf 62129722695761)) (lf 1080971123422527516)) (node (node (lf 99517413499013) (lf 112155958018102) (lf 99517413499013) (lf 99517413499013)) (node (lf 16040730823) (lf 6789149493632830849036) (lf 16040730823) (lf 16040730823)) (lf 7986913337) (lf 112163272949836)) (node (node (lf 61026049810471) (lf 1130511267736879112) (lf 61026049810471) (lf 61026049810471)) (node (lf 1810525) (lf 6789194542823244169252) (lf 1810525) (lf 1810525)) (lf 3424565) (lf 1080958476085461008)) (node (node (lf 94905178124558540946620442) (lf 1130512370469748792) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 16443547845) (lf 8560226095687728234544) (lf 16443547845) (lf 16443547845)) (lf 3219847) (lf 7527082315773431414812))) (node (node (node (lf 1140957193) (lf 112155823800366) (lf 1140957193) (lf 1140957193)) (node (lf 99135754527527676485877828) (lf 7305703361494888349704) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132507191877809) (lf 1153056759033544792) (lf 132507191877809) (lf 132507191877809)) (lf 1135001675037114412)) (node (node (lf 3288653833) (lf 138546921832502) (lf 3288653833) (lf 3288653833)) (node (lf 12396716465226405969936) (lf 7674674273965792755724) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 2056435) (lf 131948912214083)) (node (node (lf 7583703057) (lf 1130517865075179532) (lf 7583703057) (lf 7583703057)) (node (lf 16980353181) (lf 8560181053094384680996) (lf 16980353181) (lf 16980353181)) (lf 3260741) (lf 1135006070465789968)) (node (node (lf 1548461) (lf 1130538759554515012) (lf 1548461) (lf 1548461)) (node (lf 16577781959) (lf 9076897059339120836656) (lf 16577781959) (lf 16577781959)) (lf 107212852920336) (lf 900805693018800156))) (node (node (node (lf 99516339626117) (lf 131949851967534) (lf 99516339626117) (lf 99516339626117)) (node (lf 128107132035209) (lf 7969876220142187741192) (lf 128107132035209) (lf 128107132035209)) (lf 16443662547) (lf 13087260718)) (node (node (lf 10920940896786848202788) (lf 1135019264605585484) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 64327135043605) (lf 8707836057283482812428) (lf 64327135043605) (lf 64327135043605)) (lf 115457101795695841518534718) (lf 1135030262339436640)) (node (node (lf 93091568025198314593337364) (lf 1130504672546062372) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 140752589652176) (lf 7674638259462424887334) (lf 140752589652176) (lf 140752589652176)) (lf 3539285) (lf 5772050448)) (node (node (lf 12617973936) (lf 140754334384208) (lf 12617973936) (lf 12617973936)) (node (lf 131957033566408) (lf 1153051259327840312) (lf 131957033566408) (lf 131957033566408)) (lf 123156241842192) (lf 1134992876326535196)))) (node (node (node (node (lf 11074117765) (lf 900814491930394668) (lf 11074117765) (lf 11074117765)) (node (lf 8412634141899923931268) (lf 140754334695542) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8855504637150434525356) (lf 1153051260133146692) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 900827138327379996)) (node (node (lf 120956816359564) (lf 1135006070466068532) (lf 120956816359564) (lf 120956816359564)) (node (lf 100344827939107644646129676) (lf 9076897037348888281096) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 8523800663) (lf 918844288233209928)) (node (node (lf 97318390243469) (lf 1135039055815114838) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101272265) (lf 1153052356423565332) (lf 15101272265) (lf 15101272265)) (lf 3490077) (lf 85767678558224)) (node (node (lf 3825655861) (lf 1130504673351368752) (lf 3825655861) (lf 3825655861)) (node (lf 7047258181) (lf 9076861025044543668262) (lf 7047258181) (lf 7047258181)) (lf 3309933) (lf 9297933718055750565916))) (node (node (node (lf 42333143965709) (lf 98961818288174) (lf 42333143965709) (lf 42333143965709)) (node (lf 48933166964745) (lf 1153011673687425032) (lf 48933166964745) (lf 48933166964745)) (node (lf 13577312605488510795824) (lf 9003074071839315427408) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 89620667678748)) (node (node (lf 1026919682161262724) (lf 112158642372662) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1958087) (lf 8707610877302113878028) (lf 1958087) (lf 1958087)) (lf 7852597337) (lf 1008918479804039244)) (node (node (lf 11142328850567662002218) (lf 1130531058946473992) (lf 11142328850567662002218) (lf 11142328850567662002218)) (node (lf 6510321693) (lf 8560081973902582349860) (lf 6510321693) (lf 6510321693)) (lf 3424567) (lf 3624255504)) (node (node (lf 1466539) (lf 1130533261190987832) (lf 1466539) (lf 1466539)) (node (lf 7449944167) (lf 1153035865627951152) (lf 7449944167) (lf 7449944167)) (lf 3441021) (lf 8855247889082935050268))) (node (node (node (lf 44533509398541) (lf 1135019264605519918) (lf 44533509398541) (lf 44533509398541)) (node (lf 128107132035271) (lf 8707655911099364409352) (lf 128107132035271) (lf 128107132035271)) (node (lf 141303419347153) (lf 9076870068527682142312) (lf 141303419347153) (lf 141303419347153)) (lf 98966985670702)) (node (node (lf 7046750217) (lf 918844283602698312) (lf 7046750217) (lf 7046750217)) (node (lf 15101206729) (lf 9076626823570268815372) (lf 15101206729) (lf 15101206729)) (lf 14020088513050675216444) (lf 8456405059)) (node (node (lf 3691421747) (lf 140754333827084) (lf 3691421747) (lf 3691421747)) (node (lf 8523604055) (lf 9002947946860493013028) (lf 8523604055) (lf 8523604055)) (lf 3408201) (lf 5771804688)) (node (node (lf 12685058205) (lf 1130531063107223622) (lf 12685058205) (lf 12685058205)) (node (lf 860263) (lf 7969930289725995352120) (lf 860263) (lf 860263)) (lf 13086605328) (lf 918820091662532636))) (node (node (node (lf 1777813) (lf 1080962874132054068) (lf 1777813) (lf 1777813)) (node (lf 8560226109437932765320) (lf 7674737322161552801800) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 2007157) (lf 98961818411060)) (node (node (lf 7181033515) (lf 1135019264605601868) (lf 7181033515) (lf 7181033515)) (node (lf 65426915254343) (lf 1153049057351761932) (lf 65426915254343) (lf 65426915254343)) (lf 17248952545) (lf 123153758814275)) (node (node (lf 134702591025317) (lf 1130533259848810532) (lf 134702591025317) (lf 134702591025317)) (node (lf 1925349) (lf 9002803832771928522790) (lf 1925349) (lf 1925349)) (lf 3490135) (lf 8456405008)) (node (node (lf 565315) (lf 1130537661385048152) (lf 565315) (lf 565315)) (node (lf 68726792478765) (lf 7969885260326791331908) (lf 68726792478765) (lf 68726792478765)) (lf 131954482479120) (lf 1008892086894460956))))) (node (node (node (node (node (lf 13020446852) (lf 918828887084220460) (lf 13020446852) (lf 13020446852)) (node (lf 1630403) (lf 1130537662458789992) (lf 1630403) (lf 1630403)) (node (lf 110016824881924623630630988) (lf 8560226106682844512324) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 8456265744)) (node (node (lf 14563844233) (lf 900818889976905780) (lf 14563844233) (lf 14563844233)) (node (lf 1925323) (lf 7969930263337716285448) (lf 1925323) (lf 1925323)) (lf 7852564533) (lf 1135014320561684532)) (node (node (lf 59926672416805) (lf 1080976069211586636) (lf 59926672416805) (lf 59926672416805)) (node (lf 12618104422856248672326) (lf 9076897039547911536652) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3482023) (lf 131952335110256)) (node (node (lf 9002839869819446395028) (lf 1130504672680280102) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1990887) (lf 7969822193439333613606) (lf 1990887) (lf 1990887)) (lf 3375457) (lf 1080987063388209168))) (node (node (node (lf 2617319431) (lf 918828890439909420) (lf 2617319431) (lf 2617319431)) (node (lf 98531217821732469624815622) (lf 8707493781512778776584) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 69826572574767) (lf 8560262136579375169606) (lf 69826572574767) (lf 69826572574767)) (lf 107212853379100)) (node (node (lf 352291) (lf 1080962875072053300) (lf 352291) (lf 352291)) (node (lf 130305886822541) (lf 7231862344203410636812) (lf 130305886822541) (lf 130305886822541)) (lf 16577872102) (lf 1080973874818842696)) (node (node (lf 6936768500368374268044) (lf 1135030259856408672) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 778267) (lf 7231871364596804927524) (lf 778267) (lf 778267)) (lf 3440941) (lf 94561087356944)) (node (node (lf 516157) (lf 1130531061630828592) (lf 516157) (lf 516157)) (node (lf 15906709733) (lf 8560118009296671146032) (lf 15906709733) (lf 15906709733)) (lf 3482023) (lf 85767544487964))) (node (node (node (lf 112711552835717) (lf 5771804718) (lf 112711552835717) (lf 112711552835717)) (node (lf 57730333745221) (lf 7969741112153366380552) (lf 57730333745221) (lf 57730333745221)) (node (lf 132507192107217) (lf 9076843038133824847960) (lf 132507192107217) (lf 132507192107217)) (lf 900827139401121836)) (node (node (lf 15436406946) (lf 131948912230454) (lf 15436406946) (lf 15436406946)) (node (lf 44535388905489) (lf 7305703363693911605260) (lf 44535388905489) (lf 44535388905489)) (lf 1693418338862825528) (lf 112158642372675)) (node (node (lf 62125695688749) (lf 140754333794312) (lf 62125695688749) (lf 62125695688749)) (node (lf 6241755165) (lf 7674674287159932289060) (lf 6241755165) (lf 6241755165)) (lf 3473723) (lf 131948911902736)) (node (node (lf 4094074925) (lf 1130512371275055172) (lf 4094074925) (lf 4094074925)) (node (lf 16040927463) (lf 9076843016143592292400) (lf 16040927463) (lf 16040927463)) (lf 3383707) (lf 85767544553500))) (node (node (node (lf 29139004465171) (lf 131948912230446) (lf 29139004465171) (lf 29139004465171)) (node (lf 128107132035269) (lf 7674674271766769500168) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789224625) (lf 1153052362329145452) (lf 132506789224625) (lf 132506789224625)) (lf 10939433006)) (node (node (lf 7046897701) (lf 1008916274136924232) (lf 7046897701) (lf 7046897701)) (node (lf 132506252353741) (lf 8707754992490189996044) (lf 132506252353741) (lf 132506252353741)) (lf 9445872513900345000124) (lf 131954482479190)) (node (node (lf 31339638579237) (lf 1130531059751780372) (lf 31339638579237) (lf 31339638579237)) (node (lf 123709890961617) (lf 1153049058962374692) (lf 123709890961617) (lf 123709890961617)) (lf 3457357) (lf 109959619084304)) (node (node (lf 4228309039) (lf 140754334302278) (lf 4228309039) (lf 4228309039)) (node (lf 132506789404873) (lf 9076770962947600744504) (lf 132506789404873) (lf 132506789404873)) (lf 112155286855696) (lf 85767679016988)))) (node (node (node (node (lf 4630683653) (lf 8264952087519248678956) (lf 4630683653) (lf 4630683653)) (node (lf 97926090784102505085681668) (lf 1130537662727225452) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 132507057823917) (lf 8707836088069808390212) (lf 132507057823917) (lf 132507057823917)) (lf 89620667023388)) (node (node (lf 237595) (lf 918833288486420532) (lf 237595) (lf 237595)) (node (lf 44535388872717) (lf 8560262102494514708488) (lf 44535388872717) (lf 44535388872717)) (lf 138554908754148) (lf 13086933046)) (node (node (lf 90673421184014633310388236) (lf 1080987063388209236) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 5973401685) (lf 8560036929110215540756) (lf 5973401685) (lf 5973401685)) (lf 3178761) (lf 138546921832515)) (node (node (lf 11437260579666835947558) (lf 1130522264866586662) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 1925315) (lf 9076626837863919976486) (lf 1925315) (lf 1925315)) (lf 3490145) (lf 131949851967504))) (node (node (node (lf 1140924423) (lf 1135001672419557420) (lf 1140924423) (lf 1140924423)) (node (lf 48933166964805) (lf 6789140484234552836104) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129856946257) (lf 9076861042636729712710) (lf 62129856946257) (lf 62129856946257)) (lf 1008895937198424092)) (node (node (lf 1466531) (lf 1135017065582231606) (lf 1466531) (lf 1466531)) (node (lf 8707854109071898132620) (lf 9002749775282748817420) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16577872102) (lf 109964250038344)) (node (node (lf 8707709974640019669132) (lf 1130494775062216712) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 2056413) (lf 8707610890496253411364) (lf 2056413) (lf 2056413)) (lf 3408175) (lf 94563637493776)) (node (node (lf 516139) (lf 1130538758212337712) (lf 516139) (lf 516139)) (node (lf 16443613413) (lf 7969885249331675054128) (lf 16443613413) (lf 16443613413)) (lf 3449251) (lf 1134992876326207516))) (node (node (node (lf 112161729912964) (lf 8456159278) (lf 112161729912964) (lf 112161729912964)) (node (lf 48933703852041) (lf 9076545756577952743432) (lf 48933703852041) (lf 48933703852041)) (node (lf 132507192074417) (lf 1153051261475323992) (lf 132507192074417) (lf 132507192074417)) (lf 1008900880973979692)) (node (node (lf 2617548809) (lf 123153758814262) (lf 2617548809) (lf 2617548809)) (node (lf 53331750363153) (lf 9002803818478277361676) (lf 53331750363153) (lf 53331750363153)) (lf 1024123) (lf 123151745450051)) (node (node (lf 3288702993) (lf 1130504670935449612) (lf 3288702993) (lf 3288702993)) (node (lf 15101304989) (lf 9002839860469435924516) (lf 15101304989) (lf 15101304989)) (lf 3178821) (lf 98961684070416)) (node (node (lf 8389107757) (lf 1130533261996294212) (lf 8389107757) (lf 8389107757)) (node (lf 16577847527) (lf 1153051258790969392) (lf 16577847527) (lf 16577847527)) (lf 3506559) (lf 1134992876326273052))) (node (node (node (lf 10537312389) (lf 1135030259721961518) (lf 10537312389) (lf 10537312389)) (node (lf 128106595131529) (lf 9002839845076273135624) (lf 128106595131529) (lf 128106595131529)) (lf 9445818463007429755056) (lf 138549404860462)) (node (node (lf 7046832137) (lf 1135017065716875336) (lf 7046832137) (lf 7046832137)) (node (lf 64327403610181) (lf 8781587004781436207116) (lf 64327403610181) (lf 64327403610181)) (lf 14093884496544902529086) (lf 1080987066810892384)) (node (node (lf 64324987297813) (lf 747687700647411739) (lf 64324987297813) (lf 64324987297813)) (node (lf 1153045214430691536) (lf 1153055656032239652) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3391829) (lf 1080976068271767568)) (node (node (lf 17248526521) (lf 1130534362313244752) (lf 17248526521) (lf 17248526521)) (node (lf 1080992019110461640) (lf 1153049060304551992) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 13086916624) (lf 85770363371548)))) (node (node (node (node (lf 11074084997) (lf 7527172396562072010796) (lf 11074084997) (lf 11074084997)) (node (lf 125907571875973) (lf 1130538762373087342) (lf 125907571875973) (lf 125907571875973)) (node (lf 139104127393965) (lf 9076843027138708570180) (lf 139104127393965) (lf 139104127393965)) (lf 89620667088924)) (node (node (lf 6241361933) (lf 98964502904884) (lf 6241361933) (lf 6241361933)) (node (lf 100344237589254090412032012) (lf 1153049057083326472) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1135041812513980596) (lf 138546787147830)) (node (node (lf 130304007577771) (lf 1080987063388209238) (lf 130304007577771) (lf 130304007577771)) (node (lf 53332287332425) (lf 9076680871163843870740) (lf 53332287332425) (lf 53332287332425)) (lf 3391773) (lf 85765531074576)) (node (node (lf 11437512784544570728486) (lf 1130537658029604902) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 8929278100447367282850) (lf 1153035864956862502) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3309923) (lf 774704901438930972))) (node (node (node (lf 13422895236) (lf 1008900882987483180) (lf 13422895236) (lf 13422895236)) (node (lf 57729796874311) (lf 8560027915313891016712) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129722499121) (lf 9076770976141740277840) (lf 62129722499121) (lf 62129722499121)) (lf 1134996726765027356)) (node (node (lf 810742502000967812) (lf 1008918473160097846) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1712327) (lf 7231871351402665394188) (lf 1712327) (lf 1712327)) (lf 7986815065) (lf 112155958018115)) (node (node (lf 11142112670088899674150) (lf 1130512367248523272) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 6510321749) (lf 7305703376888051138596) (lf 6510321749) (lf 6510321749)) (lf 3522869) (lf 1135001672419213328)) (node (node (lf 1548467) (lf 1130517868027969592) (lf 1548467) (lf 1548467)) (node (lf 16443547813) (lf 8707800048277673082928) (lf 16443547813) (lf 16443547813)) (lf 3375485) (lf 810733700471226396))) (node (node (node (lf 44531361882121) (lf 112155958018094) (lf 44531361882121) (lf 44531361882121)) (node (lf 119310502125765) (lf 7674638242969750470664) (lf 119310502125765) (lf 119310502125765)) (node (lf 141303419347177) (lf 9003074085033454960744) (lf 141303419347177) (lf 141303419347177)) (lf 1135014320024813612)) (node (node (lf 7046832167) (lf 918844280784126024) (lf 7046832167) (lf 7046832167)) (node (lf 14027432137) (lf 8560117989505461846028) (lf 14027432137) (lf 14027432137)) (lf 2056427) (lf 138549404860500)) (node (node (lf 16174686381) (lf 1130531059214909452) (lf 16174686381) (lf 16174686381)) (node (lf 1135030266232406172) (lf 8707755005684329529380) (lf 1135030266232406172) (lf 1135030266232406172)) (lf 3293509) (lf 98964502642704)) (node (node (lf 1548445) (lf 140754334285892) (lf 1548445) (lf 1548445)) (node (lf 16577781927) (lf 1153055656837546032) (lf 16577781927) (lf 16577781927)) (lf 94568939094032) (lf 900805693153017884))) (node (node (node (lf 98966516703364) (lf 918833285130797108) (lf 98966516703364) (lf 98966516703364)) (node (lf 128107668906121) (lf 8560172030501967134728) (lf 128107668906121) (lf 128107668906121)) (lf 16443662515) (lf 918833290969448500)) (node (node (lf 10920940896786848202760) (lf 112158642438220) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 102762974726248130400632900) (lf 9076770938758344933388) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 141304224686305) (lf 1135030259721961539)) (node (node (lf 93091568025198314593222676) (lf 1130511269615927332) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 140752589619408) (lf 7969786164642314584102) (lf 140752589619408) (lf 140752589619408)) (lf 3359063) (lf 123151745450000)) (node (node (lf 17181409464) (lf 1130531064315183192) (lf 17181409464) (lf 17181409464)) (node (lf 7449976939) (lf 9076870042139403075640) (lf 7449976939) (lf 7449976939)) (lf 123151745310736) (lf 85770363387932)))) (node (node (node (node (lf 13221601413) (lf 918828887621337132) (lf 13221601413) (lf 13221601413)) (node (lf 1026930679425286276) (lf 6493884492663606050824) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9298240007368015970476) (lf 1153055658179723332) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 918823944650850332)) (node (node (lf 120958896808084) (lf 8855446060660679245876) (lf 120958896808084) (lf 120958896808084)) (node (lf 100344827939109294114897932) (lf 6493920523659648335884) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 8523800631) (lf 109964249694280)) (node (node (lf 130304007577765) (lf 131949851967574) (lf 130304007577765) (lf 130304007577765)) (node (lf 15034163400) (lf 9076897043945958047764) (lf 15034163400) (lf 15034163400)) (lf 3522845) (lf 1008892084880637968)) (node (node (lf 3825655861) (lf 1130511270421233712) (lf 3825655861) (lf 3825655861)) (node (lf 7852630117) (lf 9076870032243798425638) (lf 7852630117) (lf 7852630117)) (lf 3285391) (lf 774704906270769180))) (node (node (node (lf 42334217707533) (lf 1008905279020367918) (lf 42334217707533) (lf 42334217707533)) (node (lf 57729259986953) (lf 6494001586253917896712) (lf 57729259986953) (lf 57729259986953)) (node (lf 13577312605488242360368) (lf 9076861048134287851600) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 85770363232284)) (node (node (lf 8412526040113556504708) (lf 123151745450038) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 130855844004038) (lf 9002758782482003574796) (lf 130855844004038) (lf 130855844004038)) (lf 7852597305) (lf 1080976073842098252)) (node (node (lf 11142328850567662002214) (lf 1130533257969762312) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 6241820749) (lf 8707655926492527198244) (lf 6241820749) (lf 6241820749)) (lf 3473719) (lf 112155286683664)) (node (node (lf 2056371) (lf 1130534360702631992) (lf 2056371) (lf 2056371)) (node (lf 7047274567) (lf 8560262124484747264048) (lf 7047274567) (lf 7047274567)) (lf 3473789) (lf 9297969746852769595420))) (node (node (node (lf 3288473609) (lf 5772050478) (lf 3288473609) (lf 3288473609)) (node (lf 114912455614601) (lf 9002803816279254106120) (lf 114912455614601) (lf 114912455614601)) (node (lf 141303419347121) (lf 9076897090125446414440) (lf 141303419347121) (lf 141303419347121)) (lf 10939187246)) (node (node (lf 3825606693) (lf 1008916274136907848) (lf 3825606693) (lf 3825606693)) (node (lf 16174948553) (lf 1153022669072302092) (lf 16174948553) (lf 16174948553)) (lf 14020088513050138345532) (lf 123151745466435)) (node (node (lf 7717953587) (lf 1130494775867523092) (lf 7717953587) (lf 7717953587)) (node (lf 1843297) (lf 9076734923155465437220) (lf 1843297) (lf 1843297)) (lf 3457353) (lf 123151745204240)) (node (node (lf 16980091061) (lf 1130533262130511942) (lf 16980091061) (lf 16980091061)) (node (lf 7584161865) (lf 8560226100085774745656) (lf 7584161865) (lf 7584161865)) (lf 98966985670672) (lf 8265060165114212745244))) (node (node (node (lf 1515657) (lf 98964502659124) (lf 1515657) (lf 1515657)) (node (lf 8560262138234951729288) (lf 7969885227341442498568) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 8389566579) (lf 1008905283517022260)) (node (node (lf 15772000427) (lf 112158642454604) (lf 15772000427) (lf 15772000427)) (node (lf 103367511432038939215151174) (lf 8781713105571002810380) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 141304157569248) (lf 123158389571680)) (node (node (lf 134702322458773) (lf 1130534359360454692) (lf 134702322458773) (lf 134702322458773)) (node (lf 1990885) (lf 9076590809066900946982) (lf 1990885) (lf 1990885)) (lf 3359067) (lf 123151745466384)) (node (node (lf 581699) (lf 1130538760896692312) (lf 581699) (lf 581699)) (node (lf 68727060930637) (lf 8560181070686570725444) (lf 68727060930637) (lf 68727060930637)) (lf 138549404860432) (lf 9298239962830412316700))))))
set_option maxRecDepth 524288 in
private def p18577 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x33fe0098cff16d20474211804f0096340e03881dd06a6027a67fc0d119f7030c5ce432d9636130c0428bf28567020413c42ad855a0cb41594cf1801e33c20dac52903691dd618983190ee932e61468cb8991f323c16a4cf7889e331a678c2f1041d31ce0068c7287470e8c1094ced87560872672c3c907e1338e0eb809e9967004c01b45bb8b762d2c59280d71669326e17a88d6991f15ac2a94c7d88ca0fca639c28f19712d7e27e81fa8b8f112c1f945bb8b76036c0768b228b772cf40698b2c8b670e9c1f545af87b208a22d4c3cb045111d664284748b4f0f5c2534599899e31ca2cbc1cf19c516462188b5e8b1f12c42d9429f899e0a7a190c35d0641160e1a98c8e89c3133c2704099811e0262107c1fd041d13be26884ee89eb134427a44f189a213c2276c4d109d916062678c7c8a9b133c64d44dd899e137226fc4cf09bd13ce26884f28a8315342a0451f8a9a147a2b4c5910b1d152e2c885688003152c00045678b4e159a2afc5a70abd14862d385208a6b16bc29a45458b761512281c5bb0a05158e2dd85628a8f171c2a345398b8e14e22b5c5a90ad50de62cc83788aff165c1bc432b8b060caa2a3c57f065515162c0832a836b151c0da45038a8a06d2000c5030001322e11e8cfe818b02ac0624be780562f9a274c4d309d131de1028cb287df0f341f74101815a040205fc0a9017d02f605480bc817302a405c40bb815202ea10dc20504350886102822089cf134c27344e589a613920b1c0af02c50bb610582ec816f02a405b44eb89a613aa5a3c1d118ed0876102821c8b0b08142c2413186a2322a095c12b037204c2594c20719c928ce519807f16512ce614282ae879f0f3c2524b29968e0204519cb391466037459480c38156030a5acc285057d031e05580c68adf16ec2b74b47968e2d6223ac47505da0cca109c1fd04252d1e59c84c3168d15ee195857b0b5e160a114c20704512d86142833296bf04241d082931a01150e2e3854303692d761e58cf696b70f2c103826504512ce65ad8ced146601fc59c421f840a087a59ccb4719e209dc5ac8be11652034c59c84c109762d845ae8b5f08ca0ea41e483ec8b6b075c04d45518aa216d40158cfa99e302046818b5916be13041e48cf09a07020425d8b5899df09bc6774d0187ee102267bc3ab19ed33b65ad8be11652035459c80d919da2d1a67fc029044d16562da859506f133f61e5825919dd09861e5820704c208a267dc55b17cd33e61d383ec99ef09641f54cf588ae0fb2679cce9083133c60db8b5c99df0eac1f843c38016339a113c1ff07860bf41134ced83e62d82675c38d085133a61c6848e99cf07f41d182ef04253326103825b1991164e102859299cb0f5411444998026013a0dbc3a907e1062e1c983870451061e0c581b7030d124e170837484cf099c1d583ea884702a400e80b6883f12641bf849286fb108c1be841e99c7133c1a2803f053e10140888ce18b7e14a62d3852899b333641b844ad86fa10a2254c4a9070e12b266fc34b06e133761b88cdb865a0afa66cc205069608822e8c34f06e115262e881b50a9a152266bc19319ab172c29ec5af0a79334e02681309997332c5da4be7878a08960ff82248433081410c4be397c612fc25e8be697c72fe42618c5095e30184578475583fe00ac11345b3896a12cc5f140c587a603122acc5590eaa120c3a74559890a12243bd450f8ab216cc28745c58b8a171c2b64cd1935a12c44d74ccf896227ca666c2f70b7a15c62d7857099972ee42588bba9993006410f4479872e135423c8332998f0f1c1f64cc588ee123a2d6c5bd0992141628285ac99870cec26d421183fa0842660c5b30ab132fe568805b177532f602a806100be2b2226dc4cf09b532ee247847589aa11d265cc1fd073a090c108447588ea0cca190c4d1093a13b214fc1cf080a137a14cc29906420a7a639c34507fe31ca274c35109d132de0548017076e05f405e4cb58a3a161a659c3ab04310fbe1d683ee986f119c12e83f297c302ac1e680c497bb30dc5ee8bdf096e2f8261bcc37186212ec61c4c37898612e461b4cb1840a02a401280068b0b0ee4012821c8aaf16142ab40c787ae031a064c0ab01910b8e1718370995f0e342484ca9815632a22cfc1d703f1166e0ec81f88a27167c28945378b52166a285c50b0a6d32b626984e8995716d42a84ca987b2031a653c59b0b52154a2bbc5c70aed14962dd8524994b15dc2e385b68afb16442be4ca38a0a15ea650c353193f075c050404986a6012264ec35503ca028264dc4850396137264cc3e101662cf264bc3f9083516962d2843c87eb0dec25343f387e60dec1fa450d8b8a0f8428685a1087d325621f85a58b8a171c2d045078a0e169263ec1cd18f931e60cf8c78992714742db4c918b9216e4643c1c9190d07860d281e0991f01140504c8d815a02bc0e14c8b89a6078c20b84ea99130f8421f4c77899e31da643c4cf0692121426e45178b76145a299c5bb0a653216104820b0665320e18782eb05f53206175830298ff31c42204c7d8692100426f4c7b83ba01c404f4c7982ba064a63bc34909b9164e1da821e8a0314042c983788a63169c2984c75827a1684296c5c70a5931ce21e84df18e3168c2dcc5bb0b7114762e385c483c3074c0fa40498092078405045098a121472637c287057d) (ReplayFast.packedGroup 6 0x1326c5c48f03053626097845f024d361e2478184994f329c2044d85876e123a6c1c64d0ca20e5a6c0c6ef0de60e5a6bfc01d19b135ee00e804a86ff0dfc1fa4d69841235ea69cc1b30271330e2028cc296730b5c59c426f803a09ba698c483122531fe1ff82cd18fe32661ff8c989a4706f40974cc3807e04420a3c1eb028d31360f48d308a970d6c661422583d6152a0d6c359035900a6014822482270d44089459b83c6348a007c00f189904560f4859a8023004408a40b9876e02e21e1c24907850e8e00783a297cb073c69c4be397c612c425c84b717c932b60ec8cac99030d546b44c3f814235cc027459b86ba30fa1b7c34b05b20dba0c6c51d09e613bc193818d0a85105e27c859a835b0c2c6404197882e13a20cac197035a0652679c3af19e533d61b684fe824b007409245b3874e33d222dc45b079a16ca092c3b3024a02ea3a6c72900821d32112c233044935f60688a3285430d240e884de84d30ec400c82690541323e6478c729af7081c15f4d79879a0fb26bbc205040e09fa150c2a104390e161c284209aeb323c108459d8b3a155c10840b982fa02e26b9cc9d0036356a6b8c2e5042a0a0a6b7c20504120aa26b6c38706f61252089c4110561043e08981a9021d35ae6038a890466308a6b4c1e509cd34a61aa8d289ab70d546ad4d67998a0602657c3af195e106a6aec3551ab935460ee8d509acb10441544d63893a16926b0c5790b7233ea6afc34f18f535760388d5b83ca027a6a4c0391a9113de1a684f69ab313f41924cad869a32b268dc4851a35165e07c81450b2d005600a80369aaf0b641b84d5583a6354e0d281f6881f103c2de4177838e02cc0d181769aa301c404d451f839a306c245851f0b8634e2656c4fb195933ae1c38cea99330d1426f415182a232620a3c1471a2d353e24e8d4d8b5a2d1a678c4c919e213c26a5c48518d935260e3815d033a02cc0b885270225351e1d980b89a8b030409b4d4383ae019404d4d41884e13ba69fc52b0a12026269ec33706320d9269dc0f9028e044269cc405068a1382694c1e519590a7e1a2829e8a4f14d429345a585d60c3c18144f789ee124a207c57105f5102e207840b072d168e1ae8d28864b0b841bb429b8b4a10f4192829b0b4516c62b485b09a6f109c2cc45c586b630da2bac2eb061e127417d85c509e1152e21384f28a17142c2ba42958a960a5269accd509e134ce1f084ca8b2b16542ad4d31893e13c467884c69a5f14742794d2d819e2de2695c51f0ae934a624e84f09a4f16dc2a64d258b7a1372220c3e102aa1102691cc9d06aa04846564d218182064268fc15d093e03040c8853d0b9630da68ec49f1155346e24488e29a330f842634d17884e169268ac3e117d5344e241848511013446298853e9a1f0d3c6834d0d8b82342e2b48364998730dc24185c90b72330a684c3410a9916962d284f28537158c14d4d0789fa124a2a4c4d1094605742a44d058b9216e42a64cff8682120c26e4cfb89062d1a67bc4c919e314142e54c658ae20bda2a4c54909e931661a78ce2987f128c2784c3783d2127c2784c2f82ba150a60dc1c7067e01045f9c06b01312f362b3851a8afb15f42e7454b8a9617025cec3b7017113362de850509992da609380ff08312c0e01080b695b32b6457a84c116012a660208405144e2ab40728ad894230eb405c4593869e327a288c34f01410ee61d6801701750e8e17a83a280db0ee401280ba801301b454c8511173a002406e8c58801314445ce806d153200240678b68801300241d6859319ee2f322c9c511173a01b406a8a9884cf0084133447788ee058a289c10103851446062800882ff00840bf8cf0843f0ee4012821e8a1f008c2c943c185760cca133c3ad02f305ec05e411b87520faa08ac3a50421015e23383f280670eac13583f0801331940368a99022a046c62c817900122c0c00e8b69019e144a013c3ad07e1002608d8c59001201b454c8be1173a033c5b480251836015c5f08b9d075a00cc61783c100da2a64013850e80af01b402a8a98806701b454c803300ae0adc61f403380da2a640138033079614442b582b7187e0a3c16a842b07d9046e036811b153105e60bc8b69075a08ac0368a9904ce2f3406a8b9d079a0fc2133c22b00da2a641f9826708ce30bc11c8c3e82f301b454c80e9019e038462c8b9d179a0f340bc8c2f04cf01b454c8cfd186e306c1228c3e82f301b454c8239046630fc60d846704cd04560368a99022a316408dc0dd19f504560368a99142233fc5e68be1173a033c06c8b6917e60eb405e80bb023604540bc81c299ff01b454c80d50a25143e112850f006533c61db80bc99b30eb405d4c4d85e2084a036c06d179a01fc5f980ed01a6341258dc3b9017915560ea81f4865b0064134803684ef006410d426f823a02ea136c017016d0996132803680db01b460d801904de00dc62c826d189a0cb4032806d183609bc62c8cff1606006401b8269187e09b4626807f17e6341c02d836301262da41dc80bb0236026c66c871e80db01b403f8bf280db341c5b4806d18b2036c67d406d802e3424115827704ea0eb46268c3f017602f408e816516060a3c0368079163501b600682f119e201b42aa4d09806e005c5b4807f17e6341e07380cd1a0b3164289cbe1173901b6289809300d909be00c826f006d)) (q (ReplayFast.packedGroup 6 0x29640678b3a8b3708a41c382ec8a830eb4672452d870e0dec2474527815202bc1ca83831b1513d6565810b167513be0f38d2089d30cec19c833711e913862708d86892b0e4c1c0849489b703045d144ad95ae024c58a413b813a1d4c09d819d0ebd04ee09d809d0f0e1e2c3a2842702960f845e98bc908ef331c1e384ac827702743c5809d0ea61d7c0ae81e902821e1c3a28427018204ea220c15d192d026e2118b03013506be1db84908327064c6ee88a0832712146ed4169997a288c02c8a56827f04fc02d8061144104fe56a805514cd04461f081a31695027604e86ff0df6044409f8d73000d04fe088809d124a1ff40ec8d5503f207dc4518141119e066c0e4815d1b920f8409f8197120621c40d7803d068e0304690853b0a7e14e428b85210b56026407a816f098d04fe0b48111813a249c4928111027e012448182cd068a0ffc698818d89b631c4220413f88e6044604e89270ffa3554451811103aa07dc43888cf035e066c0ae813f1b921502088c09d0ffa35544518927124a20dc5918153124a20dc200834910e203e42428110822f07a425184f519aa3482087c1c906862fca07fc0c1034234e4690409d813a07640c681af032e043c2698b9d03ee35540fc819b01fe0fec08b81c302b611dc6e481930a7a14e42e585ab09de218468c8489107d11de42487cb0a5a22da07fc1d903ee066c2548d55173a139423e8d6d00f611dc07f842909d220fc43d84271b9231aa274c1af09d205746e481930a7216ac68c44e990921f2c45f842700d62c72239c1590b3d063604e816983b205640fc410f813a232c0f481690336069424f810f032e24044368db1018206346408d290b360ebc24a8d6d08e603245bf418d8336232c0d2889f02ba21b4690853b0a2e1fe40e48347007a0264035890e821f227c0ec88cb106636ec1fc8527021e34a46ad8c9d07f601946a4410f9066071c0ec88cb02ba1fe401d84a9156201441a8810f09d105a60ec81f68273374c693404586a601bc022409d82d2324404e886f029a21bc0f58427033623340c885a110de06cc0c681388b4307ac09d409d82d2324404e81d503f205040d785a10092069420f8bcf107e36644454bcf8952072c5e78dc91a9516860cd81a50952168443d883f1b9203042138ba5018a31aa2d0c5a1109221941ae83e1090a31322d0c1af0b4237240ae8cd709dd16863e585a1118904ee0c78d110275324604e81d503ed2f3e4248d37116d063629885cd1ba102760b48d55192212a404e8835114223346e480b307c22dc45088c62813b066c04e880f105a0d742428dc4813b36ec0e7809d10f6063441f409d880236ec0ac809d179d059e07c8166992305640fd45a19922365a0c6c42709a2100407c818d0a46168469d805b0879248e0ce81eb1a3d05a6465890f1246355444f849f0952107c2458c6c80d3023c0348169013132be1f08c7e973b166c2cf4527816620ca1fccb9d1a8e1392087c4e707f611f4087852702e5027665783f917ae2f4c242842710dd0116022809c826b14742688d930269374e0e5851d1ba60c9c61b447987aa11e264bc0f9038e140a1fccc9707f237526dbcc8d06a6160c6db419783c6065a6efc3b308311326250830f099130be0f38c2e9bbb12244884ddb8906224a6ecc15d02e513d61ae84f49ba705746e94dd7802601326eac37b085113be0f584f109de0d7421389169ba7134424f81349ba3249c43788cd1a82248a089c2050412371c08945498b92168a240c481090e0de20bac06b091205d20dac3cb072d05a60b58169036a0432034c1c700d106be59e884903d221c20b3c1e7084e0d742a440698a2a146c2a185290366059c086406783d2128c66b81148003019c0348000827f321c451413b827e06bc09d4dcf990e324c2d14d2d816634b258dc0251635373628c853502e10ea61d484909a6f0b3469b4dcb803a006c0c04dad9b9236b44674dc9893e128448d4dc7800a012a6e2c83310260f846264dc387c206846264dc18752123c1c383ec9b7f0ecc20d44f5894613d26dec01b003a061a6ddc14f02aa20ca6dcc47f0a010bfe2be82fe9b6f32140034cbb830a138465d46b98d721af40034ce18b6e33fa270c181076e0612088c1cf022233842704db581f22f92296c347007a0a6a0c6c1eb0a5a063209ac1e70a3a14e409a85429a5b00ec661c0f902192f960e78be519c2330a59ec1e703d6233a289c0e716f10a1e19882870a252c8e3fe803b106d28ae5208a2b01ce292214dc2cd029a07ac213829a945b28b459e8d2d14b528b651680dd01d22c8a6a0c1e71a81298e5318b81019e2d0a516ca2d01a228fa1e9c3d3085136ce27c81fa9b6305240aa886c9b5f03ac07780d5171136b624e88c49b5708c453e407583b601d4021809a9b5316dc28e81149b4f365449980ed12793656498899d01e2269a528cd9514a136964e28a0b01ce260a6d1c5c90229368613a83f29b3f0b441ef843e9b3b0bb41994d9b83d6168a6ccc42707fe0b342cc843d035231d264ac2d11929065629e81949b2f0d741124d95947a034454b4191832223326c9c32709e1350624f8d40826b04d42774d2383b6348c0c04d9188fa170a6c7c41109d10646060886e81ff135c07f81c2831b063409c4135836604d40c845c3816a01cc0c345419a4215042e14d8d816a) (ReplayFast.packedGroup 6 0x313c014817f941e27e425980088053009c13883ad189e167460e8467198e0fb41e4817f077635e40ff83f70052274c4e5898913aa0e7c0528c8b08e21652014c3ad08ce35e40148a01131e07cc06c89b880530eb423383ed077635e4014899712d2099c06c89c080530f0c2a78cc1005125a60168a1b03e602320bfc4b913a227ec5068a1700160e84645855b1956339c0078a1502fe25a2013c59d00ae0fcc2318027079a266c06a89b08b3b167434cc275145d16761d68c6f0b3a250c1f983ed04e20f2449d84b3128916761d68c4e897308ac25c8d1117e616742c28b991a6e34e469886989a77135c2698459083134e669c82390466272269cc939045a24d269bcd11045616742c284b917e62e6449b89c7048a276469889e68b3b08ac10f8bf31a2212e40dd8b991a6a16740fc8d3186da34c22cecd3506620cbc60e859d056134c62698d309a6b0cc419782ab024a0aa2698c46309fd2fce6988d1109722fca698cd11097208ac10f8c03980624dc11889349a4f134c27f4d2188ba07e2688c22b145d32464c88c1381aa269a25cc4b9036a344460989cc89733444115821f09aa12e464889d4897312e425889b3035e274a204c3f7085a1022688cd110486092c1158a2f056e24e268fc92f01ae24c268cc4bf136d34460da822b1a2228bc49e41b581520eb40da4d11848a0adc4f544b5937613542698cbd096932e60058cb887b3135c26a820707b133a626a84d31b0933560d78997197a12c44cc4cbd89aa324265dc1af128532461ea84ae9903278c25889e4835f135426981ae98e3135426989e50962278c0d7c17d035d2fce1158bf298df118c4a341b589ae135410381b498d7007408e804e983b118460e4c4f89aa134c2474c4d89a633d45e44c2b8526084260ec4d709a6047c6df4c138456087a601c23f0496271a5f9c21f16f1213e423849d109d1a664eb8233128d1a3e34c849d0d1d2e665cc893b13b608cc4e54b99973224d411e89c6973308bc124893693872e644e184bf14312e6625c8b9897a727cc25c89b6973b271425c8a1c97032e745c089b8896b282425a8bcf9b0a281a5e4c4b9096e26e25cec4c3096e270a5ccc4b113812e0625c89fe96f327744e682331279139e0ec84e69557041c5554b779aaa01da3b7cb770f1a10143b74b77880610043b84b218696124a549c1d502ae07e209ec1a90279084e00583a104252a161398cb294f729ec5498a8482db05ac0b68b209527300c1248c2a94f729ec5498233182529ee117823d14f51d560668b808b3b04746bf43c5878a1d522c8c293001a16742c84b45969e2d141778b4894df29941778a6e965f0a4c085880c94db07dc0fd81d502b1292e5bb8c6894732cbc51c8a6d019a292a597cb7901ca03645974b79969a033c5c54b77989e0bbc60e4b4b83b21392273c4fb09cd2cee16e83709673076427c8d8e881f3424245840e860b12741824b1d83ae07da2bac35d0ae9168658e85a0964b29d41218a8e862f073c26e431186221a94185869e86230c4418b86cc94af295c0678b74964703045bf4ad78c4e120c31d43d987b20e5a524c01f043929061ab83af94ea0ebc5474a1f86f608a23fcc40515d90fa606580e114890f9e05483e683b7076c0948d8d025900960d2802508a6112c06283e881d703ac6ca47d3840e132e19882be891b0b2c16787d2881b092c60242c38bd20b0c2f240eb9b4e03ac07789ba87d329043fc435786ae30341198c2687cf02b409443b186ae29d41d7c23114fd0d5e11f824b17f90aee1d98420850f36f40274025804a11a40f0402589f200941af81a503a6149c18f808d1ad2288212bc107020a2bb2110c3af19d210820ccc1e91a6a066210ac33d06720cdc3ed4025804a055c0f041df893e1f220b0c5050995009601282df04ae085413e816107622d64110416185be095c66d802502c2012c10a827d03be074c102846d03e6149c00341df83be10342758b39091a088210ac46503c105860ee802505be095c66d80a116b2013a012c25705be00940ed80b5042a09f4140801f004636240de8160842b009405a81db04ae0b7c2328457025604a400d801f037a09ec0b0c0830301009612b82df02c209f410a8217004600940e984f9050e108423681f315ad0a1e1c6848f034a061a0b0c25705be0f9c1f48003000a0afc637839702c2074c143425794920784232845f040e07cc0e984f90a4e001c27c8ca903a60aec16f835f164a095c03e8b2306ae287c1564b23964632ea592cb25050529260f0846503e6055c6548d031aa2013c50fc01d145505a60b48cbd00b6018c50f4a419b5e292406b80ed148129266d78a4901a629aa208c33d066e1c6a206c40d08220882596c28d074235d2592cd71004600941ab8181164706fc0b08d9c963b2c7452380cb14692c7607080d516552c561a982a895af359c0c34ad587060e44210438586f60e12529c33b06721dc251fc33b067a0cdc3f64a37984230c411f8a86945f005c01b4a2b946e28fc51780d101d228aa51fca3701e2036c5154a2f945e03745924a37946e28fc06680e5145528fe5c480cf14d528de5a58b2d01b228da510c073000d243e4878a2101a203a45234a21946a0374595490f96c62a3c0678b988ff31fe45b98b7901e228fa3fcc7f914b6036c52947f981ba03645d345a196ee))) (q (q (ReplayFast.packedGroup 6 0x26841d98d3b08b2368449b80d513160b5c1f740eb815206d40758a03076630741ec89a71322035408ec0d3127903ae0758c1d023a30742ad8a12823b27e425e8ce9141d03ae65480eb130a0374069859481d7035c077892f01a7097c5174029804e27640da89eb0052009c4ec81b513d6081c26b8331065e02a41db8479035e2f4a05cc4d709a60aea014c9f1096232f44f94027804e34d401480d301d627ac05c89f1023a25546358178823b009c69a802901a603ac4f580b913e204b408e89ed077e07fc25c817f160605ec68c417f873a00342ab829313e2134c4b182f5103e1ac447a83fd08fe15fa096c11f02f104760818029004e034c07589eb073a12e44f6812d13de0fdc216811d12aa0a4c653800c823b034c01380eb13d634d401480b913e204740bcc9a301ae26340638cce825b034c01380eb13d6088c062898d01ba036c49c8185136d02e61ce84b9076e05e44d1811f04de27b44aa8293001a154c29b80b9020610244f780c5131a037406d812c81730edc05d80b9002e26dc078893882f303bc076812d927232dc4db40eb804e088c26580d3004e0eb4663844b13e9034e0138d3509ae135405483f501a60eb41e38397000a336405e80eb198e07040dd844f025a00141978c7b009903ae26b84d308861062069c02901a60a3414780eb140604944ab40eb82f20fd401480d3051e03aa0bcc02901a60a3414780271a6a047c635895881a70fd401480271a6a088c25c817903b605fc5018213134e031421b899111b2034c13c827d011626ea109c1db14060e8425c83d3132231ac1e7895682ff05e41fa80271a6a088c25c84d709aa06ec26981bf02fe236413c827d002e0614214837b010e138405e417f87ea05e41e980271a6a076c11184351326037406d893f030a26f20bcc3f5004e34d40bc817f024a047c075895682ff0fd4013822302fe114c10989a7018a264406a80d3127a06144dd421387ea05fc229817901d7009c11180c5042600741e2898501de03b449780eb130d0f1600e80270446037406b80db126203ac4ce4213929a035c4a5417f82f20fd40138d35044611bc062817f18d6252c06e80db125206144a7417f98d6255a0bcc3f5005212e40bc817f042603141e28a0313220e841e7c55100190f161fa80c509aa0f141e78b9c878b009c11181850935084e26a8453134e03144c280dd01b624c44ce8cb7079e33420bfc179005210ac1fa80271a6a12e402e8c8f007207040dd8141025a135450183a1001a0424062854f104e264466083c5093a0f3c504417987ea11140138d35023e0ecc1fa80c5133605e406e8c1282f3266c4d880d7127a12e406b80d3137632dc0bc8a070426259c0bf8a08816f047405b8c7b00a1076e26b84d31bbd00a60138d350446135c26983d7139a0eb40ed8029139d076e1eb89cd004e272426b81db085610bc4e884bf878e10a20edc1db07eb088c01384ca83b70fec1eb89cd075a009c4e48d3509ae070426a81bb01520f1c1cb80050176076c4a8812d0522113c35f41db87ae27341d680a909aa135c1e38397000a02f405d80271a6a0704197826f18f6076a08fc4d709a60ecc08f842087af009c11183f51366036c1eb43f587b6009c1118185126a03741ebc989073f03142654185802e03ae01b808b04f100360068c2a8053106422184ca804f009c0c289cd00520c2411180eb04fe12e42698ce9140e346c26082ef096622044dd8a0902f616720c2c0eb0052135425e84b719d2250c50c80dd0b4e265a075cce90052009c0758a0700fe13044dd40eb80fe03ac01484c3138103ae25e802981d60e7c014870b097e26e2014c029004e282426a83f50052009c50480eb13ee0e7c0c280c71376264406c8087127906164dd847d09ae13540dd81bf0152061405e8005002e0e5c49e83d701b226421cfc02709aa134c1cf8bce8ab711a4107439f873e03ac26a84d31b0a2704078855b128503ae075870b8052009c2548a090102251450e820f08d203bc4d7417f82fe2732373c4d50b4d16764e6896702ff0e8c2a78cc102fe0f5c5f3899082ff135425340eb805212e426a89cb13fe06bc4fe80eb12ca0fd40bc40eb89aa169c4c78551074500a6075808301d600a401389f702fe24ec07789a508d22802075c02701d62f244fb439f99d227f2075c39f0052009c07584690b3903ae04080ea8b3b009c505439f8052009c1cf846901d6156e1398a2e8053156c0148d2706da0ae44fd417f996e05fa1e9c4d707a5165649f8c1d1261156e013839f1415126e4a380dd13350e7e24d8213035e2e72014c02906f616542ce855b073d05e601081788b3b12c462789fc8b2b009c2ca89f68053009c014839f0ab616561078a0a8ab706bc24d8c4d17390e7e013839e8867083c509439f841e084e50584b11435083e2698cf48053009c4fb8029076e05fe25889fc8053135c26a80a9072e05fc4fc8c1d134a10cc014417f885a00a6385849d0dcd009e01382710b3a0eb4014839f189e25a42ca839f096616741cf802704e2126c1d68c4f0976322c2ad8cab0972274c4e0817f04ce0bc44b5417f8016084c107817f051234ea4b4c9a5096626b22cac0d517c2263a1cfc02909aa0e7c1e1c3c9094d0e7e1d6859d135e0e7c1f6846314390e7e1e680d5133100a60138271075a307423383ed0792) (ReplayFast.packedGroup 6 0x9c08f837681db03b41b882e104e503b60768273004e081c1bb844b19b503b61c0805d0d3e0d3435584830726123c1a5869d069e1874197800501da1794026803d161109ce013838907020fb212fc25f00aa017c566425f94ba0164513417b801a25f450180e3135105b61a684d31909009e1c48381000a097c01384fd16be055c1bb80bb01920ba401b8a2a804f097c1c080050726009c1bb8273163a01341b981f7069a05ec0ea81d316ee125c0b687050d86180c31d8657007a100c56c416d8702001405f8263040a292c5b58bf502da19ea139c36f004f009c133c34b1aad009e27d825f00ba0e3c1c082070726081420c802704f21a9c355869d07fe123c34f848317e2315c2618c4a804f03b427d825f05ba009a131c2630d7e1014329426387fe10043254027871e0e0420c805d0d4e1aac34e83ff13f2009c501425f80ba0e3c1c082070726081412f827906ee13ec27e81f30d561a9c1b8834b0d3e123c34e841909060ffc61e8bcb0872315a12fc2dd00ba0e241c08005034a02f4064807f0d4a243c187869e82f70e3c1c082a502f5088e5d98b3702162b1a108c34f06e50176002822b006e01720bfc10515e90176102820702fe06bc115838907020fac102820702fe01740d7846314f506be1ab823d04a609245ff417f80ba05fc1118463035e0842111c205040e29ea0d7c207040a06bc0bcc22f047629da02ec05d02f1084e36d84890d0d08461038205075d076e1c7838907020e4c6c086bd07fe1be20dac2f502de19ea0bfc381071208ac0bf8205040e0ec41f58a8e82ff0e041c4822b040e06d4117817e836b0814103822b07120e045388a7504760fac53b41af94e206161238a8082ff091c1f58a8082f70d3420c4179840e08140bc8a7514fe08b45434179840e08140bc8239048a2ff20bcc207040a30141198c20825b0e041c9848e823f112c6b4411d869635ba078c3f7194d03b6104820b06d60cca069c38907020faa02ec05d040e081406940eb849636aa069c0d314e208d453940d3848208bc53e405d8492017205cc349052a0a8205bc4830d69029618c808786261b3202ec207040a093c11e8bfa80af09d402b402d869a139a014c08b128d009e26189bc801b32c40138ca9001a009c0da80291922037407789848053009c0da800d0052264406c8185137500a6013800d01ba03c466a8986804f003401482c11a6a009c02e89dd005a277c08f8178805b009c4e3805d13ba0e7401482c1001a00b413e81fd1a6a12e4269828d1972236c34d854f01e203744da898b035e03144f189e107ee0ef46dc405d801a009c4e3800b00520b0469a84b901520eb404389df07420a3410885530a6e017408180b713c202942158cc6816f10bc680405d804e271c014808713be0a34006800b09720e84108854f075a07f426b84d50152284466c8005072e0f34111898b13c603640be89b4801b00a41608d35004e02a402e83ad036a271c006808713be0a3426580a589ae13541e383970d7e112c4f34087804e06d401482c11a6a076c22b89e6801b009c02e81b5001a268401482c11a6a10ac21b81db13bd003602e8027036a24dc1dc8103138e0eb401482c11a6a12e426b80a9023e09bc4ef895307420a3400685530a6e021c215842f097e2782043c4d709aa34044f083c7089e1afc1cb405d8052009c25c805d138e24dc4ee80a513be0a3421a808712a631cc2a9856b00b60b52043c087002e00a41608d35065e02da043c02713ba2684043802905820e7a052c02700520b0469a811f01da2682043c0d71315017601482c11a6a02a4043805d014a24fc1d9811f07b2347a052c081040e00a41608d3509aa02a467480a5097a12dc5078a1903b602e41ea840a814b081c26b8331065e02a44fc89fd076612c423c89fe80bb021c1038029058234d426b84d50152280c4e681250766047c4ab83d9072e269c147899107a2017450281330e7d021e05280d3010e0af45024087810e0af44e84087995200a41468207058234d425c84d709aa02a4075811d07a20e5c1db812d132e021c25e898e810f265c13180871936257a096c0d701b626b44ce84bd0116269208ec99501ae26aa075c029051a0af44ca80eb13f600a41608d35065e0dc41b1876d00b631ac4ad40eb81b6022c4df40d3814a081c26b84d5015224f44a083d1072e0edc4a184b1197a2512052c02907ee10bc069893d126a0e6c1de828d01d624c408e892918e6153c2a98537080e04b449a81fd014a036c280893308fe32ea08ec029058234d463540eb8052034c49a828d085e10941fd82c11a6a05040bd846d10b5034e0548017040e001a014c0270052034c075817f023a27720bfc1b50d3224da075c0d3005203ac01384b902fe271c4ee81fd07420eb41098267035e25844f183a30a9e088c4f3846307d9088e1dd83c707920f344f089e513160fdc23880a50a01084e01389b5004e03645f0898a82ff034c0da84b502fe06d4069818583e6282a0bfc0d3036a269c06a8ca91321034e01482b701a6009c49b817f01ba262c3738c7082ff03c44da40d3804e034c517827313b605fc26189b482ff009c65b84bd13c505ee099812d995224ba075c02701d6277c60e89a1025a27740bd893701db03b406b89b51316031c65b8c8082f704b44ee8c1d02f303bc4d0412d983a)) (q (ReplayFast.packedGroup 6 0x301a091cab901a22baa089c5d5000a013430185e9071e0e042ec842100821fe2076c12302260d6c076842502ee04b40ed84f30b9e15a41b2830900ba065c30e80a30bc9065e092839d040e081413c819704f6112c137c07f03f5084e2ee80a30c2505de21280ed0246044c1ce835b0232075c0bb8213024a0e74103820506120c4413c8197089607e2109c3650b0e147427981db83d607a4330413d893a1312091c42502260d6c09e839d01da17a42ee81eb09e617242dc8123024a081c1028197082e180c14f85d903aa2a4c0ed81f4827b03b41ce8123024a081c102813d03ae065c1b781f903b7112c03f827c832f0e741038205089e0acc13e413d859603b4051862282470b0c16582cf0d39044e1ce80ed0d9204941c08393027a048c27c87110c120b2c0f0868b092212140898bb8824703b4364812305961822091c13d01da0494002819715e601340488122832f182409e80ed0d9200f4091413d873a03b43648125000a114c0ab86090cb6013c165803f15e5049609281d3073a115422881f8824b0e74223844d08a2049424a8b4a824b0e041c98491000a02f40448389019231845d180d116dd048e2cf8640822718240a4867481db04f41ce8209040a03b414a835304262c54155844508922ef461d80e3024a28ca076c39d024603b4228811282470d7c1ce81db0146048c17281970bc9048e1ce812308a6112c09e8381000a09bc51981e1017909be1378bb5019603145ca426f87020e4c07180d116ea031c2478cca82470e7409e8361040a0ab41c08123089e30ec062826f1afa2e5a091c13d177a0d8410282ad070200141d98a33017602f40918d528767032c0628b9686c30e741c08005082a1114223844908862ef461d80e3017628ca0edc63b06760e74320835b027a081c102821303b60fec20a8445088618341d981cf0c3a137c13c85c10612342a109c2db0739076e313813d073a0e041c98205055a371c0ab81d503ea18b42478ad701060c2c61a413d873a082410282c101da084c1548b15027a18240518640827b076c212813d0baa17bc67d85b70a3a0c842f9413d866a076c1ad842501462b5c30981eb09e617242e680630b7214c409e84dc83b7076c31d421385820e7407683fb082a084c1b084450892167a1b0c4250c8218ec306835b0676073c26f86130b6e07ac6974213873a0fec16080ed084a076c1508361014616dc28e860909e607a42f140898112084a1dec6350806188a131c2630e0a195c20186c287770e4c0f081628773052c64443b78d1e127c25086ec8767081c1028c0b184a08c461d43b198062de21cec38f071210a20c1c1830bfa0b2c35f436f83ae07d20c1c2c903050aee4878d7706210a9611f8a72852b0824102844d08862c520f2c5670b19076e0518602832f0c7c02e418d892a0dba089c197022505de19d83390d8505465b78bd701962e8a096c33d0672188a08cc4f91a52104c088cb39017f0d540f28c3e80e305dc31885f900e2027405f839d193902fe1c4807101921a4436886f9025a120c15d40718bf205dc3188209040a02fc27c86f900e2055c23486510cd6165c22f8b150d7901c60bb86310da202fc27c86f909061bfc09685f9052a0e241c98691094e127c5ea8b1f00be01c454e8085054902fe2fc86d1000a1bcc05f86b9067e0b3408886f903b6120c0c6411182ee18c40eb839309a60d5464e8d5d187e1254275811902c6070a05fc6f302ee18c41c48381000a340c02486810ca202fc1f6811103e605421d7c3430912320a1b7c1e308261392076c35101d905de1b78091000a01dc0bb836f0d020a541c48381000a02f406483af092a2c4c58880cb16190ebe24486d082ef19ac1b7868101220e241c0800502ee055c05e80c90bf2371c32880b300762a8c060869082ef05dc0f983ae82ef19ac1b78681071e0e241c0839302ee360437f8429084e0fb40d183e117d104461c9838107120e3c6c083ed016604421d7c36f027505de1d7814102ee1be4335836f0d02072414a8157167217e432886bd1a5a00ec1a38d3e875f05dc37c8db307260e041c4838f1b0219ac1b786ff0852052c213868103462eaa0bbc36f07020e4c26c84910d0212141a481c9052a15342de85c10a6a142404c817703ea0754328803b0bf105de1b78681071e0e241c0839302ee19440ab8d8107da068c68a417786de1a0414a8176874707cc5e3439f89422e3a1cec005167213e402784131a510e6e1c48393094d0a6664c83ff0b7e159c14c436f8d220e241c981a50dfe129c33580c9093e0d5e0d080c1171d0b565a08b3101aa28ea15dc4db0cd50a9637c838107261a042488485033e2fe214ac6910dfe127c0f4829506121b4437082eb0b460d742e58ca306050a5614a80650da20a94340806b1ab618c2152cd5d05760a9214ac0650da20e041c9848f05290aee31881a50d0201ac36842a587120e4c37086910956032425081a1171e030433542958d220e241c982050dc212ac18784a118a22c6417a8c10836b134c1aa8c848113120c044418385a617a2043c08719090226242867a810f06fc0dd800d010e022403e800d130608144eb81b512d902260c480890305021e10289d714020bbc5008027010e1b42105c2090416286c19942738b72342208fccb506c903b610482051ac9009e076827305d2) (q (ReplayFast.packedGroup 6 0x25e4065898e802300cc008802b010a27a4122893a810b09241208938805700ac006897101a604cc4284011801a00444bf40339312035449a402b819603844974029801e0fcc22584630995003e006898302da279c0748a0b010a25b401489d7074a051c500822f001e153c6608033133600ac1138125143900ce0748be1141500a60748a0b022600344c1811b00660f344cd80cf0051046e002816d13ce03a450581130756339450e800d1306135c26a8a0105fa046c3508397079a266c096c0cf0259046e50080e9141605b44f3800d130608f411a811b128e27d44cd80cb00ae26c2092c4d5078503a60748a01024a00344c180d1018e266a074c113001a260c074802882db00344c1816d14160344654899a82db02144b68b29143a00344c181bb037e0f2c0db8a1b031205bc0b689d705ea225c24f887882db00144b6800d1306286c0b781bf0376062426b84d5075600cc1cb8a0105e619e20a3c083022504b603f8946824b12dc50e4113938a00344c1811301ca251a089c9c5001a260c08980df1361046e00280ab09ae135411d822f1416275c1e683ab072d044e08989c5001a260c0e0833103760cbc0df80851b4a03344b68181133605ac659845b12ba0cb4509812f05622cbc4eb4113801a369408d89c5001a260c0928cb308b6044a08dc9c5001a260c08d8125819a266a08dc9f517c2282c11b8ca913cd02160068983010a27140728015128d02160068983010a251c07480cf14162f844cd4113942627d4006898303820cc40dd832f055e257409782910216205a05ec1bd03720602044c089017a2ba41468ae0817b0a441498c04811330cc57a828f181d01c62b88564809f120c1a08574804f047c1124011935603844a04005804e01c400280890bfa18241ad80110bd20ce402780bc8023013c00280890bfa00440138071009210443048113017b17cc2ee82250b9e15a41898364809f00140138071009e081c1608b59030502960a681eb1a2d02260448005004e01c40da83b70736029427f8c55010629b205dc35b044902261db839b004e01c4109802700e200141c4838107da02241f0804f18ba028c2138640811300140138071014618d2002c01107120e04002839302ae02ec25380c903c20edc05e8495011200440ab8ba116da032c5ea4119823e171205dc01102ae001408c8413167213e45a5818d03aa334c0be81fa810f294406780e91735014e2dd805301be038c0658b8880a7065c066851280230e240648389072612bc00283810176009c1db8125071e040402982c10022009c038838105ae0b7c20e8159010e0024051811b077a1832092c07107120e0400283f1006e0c7c15d41238b8a047665a8d3c8237075c1dd81c282270d6c1ac86ec81e315341898d0c81db042c0828bb6810f17a430485d90bfa17741ad8403028d017654680cf172d014e0278d688023013c10384cb09a6009c029801100ba01c404382c105ae191c35586af0d4e0d6c20081470cc5021e269802700a60e3c1c0841b04c6021a029c2df05b6004402e84d30d56191c029838f0702108434e84050239034e00680ec80a7014c2698027071e0e04092841b01a60b5c13140ed92f225dc177898081a7134c043c4ff1425014e008805d001a191c069846308ce11644c18a13020e26c2008c32f0712014c00882711a62049408d80868023014c0dd84d3071e0e0409180111a42106a008c1230226014c1978207000a082410282b102f6004411580ec80230a24006804f040a00444e8899f12ee273421681070ca60b943234011809e04b41d0800d140a25ec4d384310022041c078412d801a04b44b980e9150a24c2096c00d01c603bc542892a8247044c029832f09a60824102812d0562048c6e3412d871e0e04230841a824706ec197807d013d044e02984d3071e0e041038005040a10840898123024a0b7c01b83b10d3a191c20286aa824b06ec231846703f1048e08e8463142504760bd84691425044e1c784d307021084131843281db00dc1d84053809e1f4a013c04f040e0824013805306da0afa029c04f004e081c104805306ce0afa062c23704a229c2029c16d00a502de51983e914ad0286649829e80a70e041c9848f010d013e076807100a60d3c642839d092603b40388053069e06ec050800d03820e74002845108a61114094811d009d021e043820a80a703b4038805306960e74173811d088a124a029c0ed00e20e740ed812500a6188c062844f02ae17a4325803b000a0134361802707020e4c18e848f016e1a741f28afa818b049402985e9000a01341ce80ed00e213f401381fb011605a2029c39d01da01c427e8a9304f2076c1ce838f07020014102805308420a5422780c50176044c01e812d02460a340bb412d800a0e0405d838f0842014c102812d15d9044e002838101760e3c2108053040a044c30185d9080a04b214ac39d01da01c427e802707020e4c0fd808b091e05a430185d90bde01042028483160109e613c81db073a03b403884fd05c20e041c98205091e2b5c6348c1f051a310a13cc1db073a03b403884fd071e0e04549842083b70e7407684f700e1065e5b980d1174d05de5718ab701a22a9a096c12d02ee03445a9828f155905de60a828f15f104b65c9828f1579048e0028381017628cc10281230216192c1498b9101a2) (ReplayFast.packedGroup 6 0x90c075402b80561f32006c00d12f904d6006897e826700344c14069839a01a207fc1e701fd03860f38134815b071c0b3404d81aa01340b780ad03aa0382093c19f02d903860a086730cbe00cc333866f07060e5432e84971a12122c2db851d02fa0382056c04d0cda05542ed404d82de02b4054814103aa0f9c093814b082610540a083fb0006013409985ff0c0a17842cf84fd0bea152c2f5413380c602ac0a080e303f2111422e89ef026626320a5c149029617ea0bec4fd0b8a19a20b7c141006d05b60ae806682a30c741bb40e3836a00da052c35b0149035e24e8b0a815f02bc0be40d589a60622065c60f0c66109c31e402987ce16cc01440af807600f43244053815602a45a18755175900de1c18395006e134c0dd8053092202bc0fc817709a60e440548981135a041c50780d701c6281a057c0a900a60e0c1ca803709a612440bd8981135a02ac0658996810b127c34a4053806e06ec2698033834a149a014c0ab015200a404289a6805302ac0548029006625ea01bc0ad015e00dc0ec81c2806f32340eb81d300a600dc0bb8383072a124400180a90096035203bc0a30305014e05680af00a6074c0e1405380a602b405780770385038605580a902a101de0f7838301560e54054849102f60542029c38b070607d403b805307da074c321865503ae03843054053815602a402940e196be193464386590b6e14742e2864480ef01dc0fa81d703a600dc05583950152014c0fd83a901c2118c0b686850cde02cc0a181a3166905b605480ab00a60e2c67783fb000610140b6867700960ab20b6c0a90006012c24280d481c302a4055805307160e0c1f640d581aa042c0848b4081ab2abc0838ace80ef00dc070816d03a601dc05580a902f6298c0838a3d01aa2cca0b6c1f901c302b405781c303de074c05583950152014c1d480a9015605dc02c40d3890a05b203bc383072a124405580a900b30b540708b7d019e297a01bcc8d03a600dc02c81ef0bae177c1c1839501521244059818d16dd01662ef81a303f60e441c180ab0152014c0698b4d1716032c5d44037991a075c001804b015602a402c807704be2b3459f8b7b00b62edc01b80d1178900de0018275006d01de64681d70006012c1c8838308362b5403b805b05b605a40018ad507220e0c20d81b704ca02a451980ab02de2dd20dbc0a9146602ac5ba8b59088605be0688bb480ef0b6c0548aa5191a075c0e9838300060e540b481b716b233245628077092e2a7c56782f502de19e20dbc44515a5016664681d303ae06dc001804b07220e0c0e0841b15aa0b6c0b48059088a09ba02cc0630156016455c81bd15dd0706031805915da0ae40558059157a2bfc0dec1330cd2028c30741b78006012c1c18395092206dc0e081bd00b2018c5808aed05c2065a0e0c3910706106c56a81bf89fa2c820dec1b707060e54248800300962b345e5805b032e05ec5db803f00760b9c30f41b787060e54248800300960e44215841b036e2b345e5817b007618540dcc4850c6d06de1c883830856106c1ca849100b2054c0bd8b00836b02b405781d50385065e34184850e0106362ff84850bbd06260ec8c8c81c303840658a4c81d30d2c07441838c6e1004305417d8c1600fc30f417782ee05b43424177890a05da0bdc643090a19520bbc4890dad05b6241867882d700fc01e879e828f1e2c24f875e82531dbc396873507fe1cda092c17914e1046e24e88d282270b041ba40e985b20dd2015c693013e00ac465409f83ae0d3c288801b013d00ae3b081d70d262304463833706160d64015858906ca0b2c45c8583000d00ae2dc856f1182231c18583370d2600ac4688d0910fa340c45c829f102a01d4003402b9182231c1758d5d1ab621f4032848905f5006e00d8006800b00145104007800a001a007c02b001e03a400681bb09a606fc03e84a90302107c4e140ef8682103a074c0e9001e00ac26a85a7170103a6007802b01bf003407480df12e903a600680e701b625c206fc0e701a2261a008c00d138226040668996801f004400740d7874e034e22b841a801f00ac007800d12f626ec06f89a6801f00344bd802b1376003c072893c801f003c01580d313d600344bd89bb03760cbc0df8079010206044b3809f13ee0dc40b583630f76024c659895681a700340dd81bf08d2035c15a8a05041e03a4069818100e600da074c00d12f626ec0b5801512cd034e4fb81bb065e01e44b3809f01a627341788895112e109c41d40d788d2083c4ee800d12f626ec0dd832f037e27dc03c818112ce027c0b580d3139a08bc178888081a7259c006897b038206ec00c82690436280c1518957025e024c08587948057003c008802b01a601fc49e40d381a607cc4d340d3801a03844bd402b8056003c06980d7130a1b9c04189af096e269206bc0d1001a07cc4b940d383e6003a042c97301a22612019c0e301962642015c07f01de0034071892a8053003406b80e312e100465f0800f0052171c008846307e500461e58331065e098467e83f30b6606dc1548465002226944d189a9133e26b4146824105de235a008c1c107960fc41cc800d037604a4197833119fa0aa40088499005600cc51980cb131900ce006803312fe032c4ca4033801a00cc09980cb01a625f44bb828d10a900ce4c98989129609042c8402b801a))))) (q (q (q (ReplayFast.packedGroup 6 0x18aa043c02d01c6044c03e80e91aaa1b1c3038689007a065c5e6810e805b01f40168097011e0d0c043830d01b9021e1ae84d1010e15e405480df0d1904ce2b680958aee0c02016c09500fa0d0c05486a301c6044c0fe820306360624374834d005a11f417b85730abe04cc1ba82e10dc9038e03e80a909f6004407181ab0d45038e089801101c613ec03e80a902ee186c31c830d068204820bbc1130022038c03e834302f5038e27d807d01521bac356870f0c7e06341868cfb01c604ca089c07d02ee0d0c1a0811309f6004431c411382ee0cd40894177815205dc0d886ad031a0b4430341b189f601f405481b10d461ba40c48094836301f40bdc30f024303740d8812082ef0b040bd837501520ddc184807d069a0d3c35481770c3505ee160837500fa0d341a7817b035718ac0c486e882f70d2c1608377061206ac1a7817b01b906ae1a586c7058e181a0bdc08f0c420b1c0bd412d83d2128c09640e38b721572065c0e90d8d01f636e807d012f025c008862b01c6328c2e58d9b0c21025e1ae8095802218aa03ec6cb093a06dc048808f0356032c1a481fd0952025c04a807d0db21acc5508b17054e32b2065c33506e20b6406541b7811e0d1c36581ab89a2080c100835d0af6038a06ec4d106ba0372038c33f052e01c417c413383fa07fc099419783fa080401e8347052d02ae0fe82030155063627e870883130c6c0bb4183869a13ec1b9417b811e174a065c33506e613ec0658639068e1b0206ec20303fe03720b6c1fd040634242458ccc826f287c10c413387be0952090c20303fe0482096c2ff0b45048624e85a306ba0bfa06ac5450a9102a607680a90c0203542f68177061e17c206ec0870af20c0206ac0a90022174a057c2dd025902a616e812101521c3c0088639011e1b641a180af09a2080c0ff820101a60c24374835d0af605b2057c12105ba02a400886390db20d0c360803d026e1b0438781fd04021c0c16682970ac214743388d410d2d02a6054808f03a204cc0bd837701a613f406a80dd06ba1b9405786b682f70c240bbc34903fa080c67d8483199904ce1a4808f099e1b7409986b3015e1b5409bc4fd02a104ce0ff80d306121b2c0b6835d010e15e2054c0a9002218fa054c0a9064e06ac09985b70a3a004461b861881530044312813701520d743154137861e18aa09ac4fd152504ce0088cff0c4902be0fe8201059a02ba090c2dd024104b618e85d082430d3427d837481db13ec0ec834d03ee020c1b940e3840607fc24e830681bf080c0ff84a3060d037636381d103fa1c2430382cd007a0a6206ac4cf040608041a0854719c1034e1a582e281970d241a2862081730ffc15040af87fe02e2054c341015102ae241834105ed02a60fe82030402133c2418c650655027e0f380c1029204da043c20104061512042c25701d901a619d8d050b8901360eb8db6806f2a6c5fb80d9173d00a60148a69019e2d22014c0cd01b228d200dc2d916b1000e001801a8023000c04f400580060012003c00700070044001838b006e0754014800301c50046026801080a70ba41bb40118156000c0548a6300fe014a006c08714a22ccc06e8b66800703541c180ab072a000c0f981f1191a149c24b81770021000e0c1838b072a02a400180a3001a032c31e8d550c5212bc30b86150946012e0598b70801b060c00180a3001a055c30581d702662c72001c00d01aa060c0ab839107160e0c001839500d2360c68780e9010a012c05781d302f6123c584406980d2032e0eb812d163901a606a800d02ae0e441c180030152012c034870d0df618f417080e906ee1b14210808101062a62034c00d02ae000c02580d5030602a404281d300d2183c32e803b01662aca042c12d03ed01a60ab814107060e5405481ed03a601a4317861501d2124405981b9015e2aba034c0f90076021403486850cfe03a40698be50ced01a607c81eb09a201a456f4085866a0d2424986f480ef0cec6868d088067128c0608ba4801b03540068701006618cc34986e30e0e04542e485b9168e06240cb4033801a060c06a870100ee1bbc0198c5900ca357c36986830682121467f85bd0ae2320c3714077814618cc0eb86e30da6323418582eb065e338c63d806501de1a0a019c0d5001a1c040e281cb00661a0a006c00d01aa1a541c580ab072a19bc0ac80c103aa323438684a5010a2662006c18301aa00340f881d50006075c02581d307060e4420d80cb00ee0272065c383072a03a424880af16122c14200817a80ef0e441c584290706106c03b8c670146032a006c159191a003c198832f07220e2c21480d5015604cc06f8135024200341ff842f031a1b142138664831b0cc419782d7057e0aa45ae89ea82430e441c180ab0152106409082d705560afc5ae825b1455060e0c181ed026707cc096c0ab191a266c09681328307060c2fd818d03e2176c3028391071602ac2148427191a04d609a89bf019a2652006c00d137a03344c9418d831a06d60e981f6831b177c0c185fb07160e0c1f683e103462fba0c1c0d502ae175c0c181b50bbe02cc2ef8383072a02a4248818d03462d3a0dac0d50313074c01941838bb602ac0f681f30bc203044cd8c8c82fb0d442754179867612142d6854c82df04ac58d82ac81db03b4564416d86ba0c120b3c06b075d052e11e817881d7) (ReplayFast.packedGroup 6 0x293206cca3b05de28c2067c0e501b22cc459582ef164d00a65a280e70052033c53740e7971a2e1c1778b8281a328cc06880e7019a2e52068cbdf01a22e120bbc1cb0f7905be5b4812a82db00a4523414f84a6091c53940a585a60292099c2d305961f82097c04702dd048e2c283ab1455047624182fa822735ac07582a517f5021e043871881ff068427740f785a601da071c49f19ae1712048c01d09f213ec03e804b0122245c432814d1236109c4628dc901fd024627c80a301221fdc3f987a9084e02ec169850c817b13e40ac407d8152007600e804b00fa02f400e804b026a0242070c91f093e231a05ec04b003a01f400e804b017a052443240bd8086007402581d5028207d403f80c3095202f4051805f02ee293a05ec14902d902460a4815510cd007604880e109fa007405e882f009600440df87f51aaa2324099890d113a043c0ae851510d2073404780f903ce150c26889208123007402589190122007448c804b12420d6c4868045119223f42e282cb023902f605e813501c3007448e892110d2232406ecd41093e03040d080d3832a172a05ec01d00962464021809181461fd200ec0dd003a0d2c68380dd003a0d2c048800f050a0ccc176859b19d6006a048c31d01a5007600e80dd09fa03dc048804b15263554028813301c201be20f8b08803b12a400e8867118e247c24f80c3034203045d28b7f03e62e3a00ec0f7012212a41a4804b003a04cc1be806f001205b40a78597053620c200ec04b01ba03dc0e88113018602f40ea84a9000e048c041807f01c2107c071801d00b207cc006837705ba0fca071c0e1083e2d1c2db851d02f600f4071816d160d048e06e80070096030c07b81f503ee04bc0018c6b024504be070841f168e16dc28e812f02f7215c6a088b4825f074401e8c7f15b6036c55f40bd83aa06940f08d550186001c00285c3016a02f4679812f0247004c0468a2b063a31f2089ccaf11fd03de06e80f7002206fc3d487f30f921fdc213817b01ff35042e585cd0a7a14c407f40f781ba012c00887dd022603dc3f940e1890a120c44840dd81ba219409187f10692074448d88c5095237240c48899033e03820c4c8c510ca069405540e182ba153407085b68247242c432804b008620b407c848317ca011447c40dd8096028c09187a901ba1e6c07c87f70f9217140bec0950b99037606e815703c21fdc3dc80690f9103763d4833b0fe61fdc27f80bb1aaa03742e4412380860114025817d10420b2c091417d839e05f4202859710be21ac2a5884682fb23c447f80cb1169048e414883110220d6c091417b83be1fda0bbc7a901821f220b6c86b093e213a0a7c8ff093e22d2099c133007e00f43cd4133904200ec3ee40438086001a037c3ff08022082021c06f008616d2016c02d090100060168000825b00b41bc41219a3a23a2089c4fd15261e6c2cb87a881ef1fdc3d480e3884e0ffc166814d0b3210f40d481a718e9037e0ae84ee81bb16e42a687b8813f148407b40958a62027a03ec149029e2022025c78501ba03b406e804b03c61dfc26980950282055c3c0874307c2109c05d85cd0a0e10fc21d82c907f61dac0be835100f9012e06e804b09f2056404a404b81ba07643988d5509521d743a883f9093e012a06ec785012a1d0c06f81f301b9037e3a18d550eba030c20f855909b503763ae84a9093e02ae0d080c101862e3a04ac0ab002202ac076871d0f0a1e0c04a81e10ea1025664385b70a721d740f48094815702ac3a1407580ea001a055c78501561dfa065ccff19261712055c35b03c21d44491875c812f0d44098807d850a11d2026c4d3009a02fa038c3b5043100b6038802d0146181c038802d014617c4038802d067a0c4c090402d805a01f43674095893e31e203ec02d00e20d0c37e817b0dbd01c603e802d00e21b3c18786de80fb01c418983190d9501c6038807d012a037406f835b012e1adc365833b03fa080407183650b12158c2b782970156032a071c2cb0be1025e681867d012e1b2a06fc07d00e202a437440dd80e200b436f40cb83fa080c1a082f8815700e46a140a9993a000c6ad409580e21baa03ec62b00e301c431f807101521862038c02d008a025403e85f7019600b435d8355005a07f41008ce3193e1b3c03280ab007215cc0388567059a0a7437883fb01b902ae01681fd0406019417c86ce80fb011404a807d1ab60d640fe820303fe019406580e30d6501f602280ab06b202540fe820105960ce464e803900f902ae04a85e706720d640fe820303fe356c03280e30bd902a61ae820303fe04b204ac113012a037c01681fd040216d401c80a90d7602ac14e84050c9e010c00340ab805a02ac36740a98226025406f80a901be04cc09086c682670d642da803903fa0804165807c822701bc0034095805a07f410181ff0c021b0437b83590672025403286d901c704cc17c40958b6a00b437b833906b20b2c0fe820303fe080401c8297012a158206fc02d06760d1435d40cb805a032c367833f0d7502ae2b285710155037627c8d2881970cdc19c86b2815304843034045808a001a04bc34102d9021e23e813080fb0d940f28296805b025c043802d01c6044c03e863f069e164c671803900ca032c038c1fd040608040384097810e038c03e80a90612025c18682110c35025e04380e30422)) (q (ReplayFast.packedGroup 6 0x1fac3d3859701ae1fb202ec01700ba028c006804b019603bc0f881b70e5503be0b581c0819705b43ac405d802e085402e81ff00961f743fb82cb0231017600b821501960d6402e82cb0e4a07c438b40cb8fca07c43e240ad862605e202ec30b06ca161c2bb81ad0067127425087d0802f050c02e8323067a0cdc51f87b70f322ce43f387ef0066005c05687c680bb03dc051877501ee028c02e80cb0efa2ce4077877a82231d043be875b02ea0792077c04b02861d3c24281a31a9d032e02e80f70146023c59c804b05d6003403580ef02221e443a481630ec5017607b80a3011e050c02e81250e9e1df43bc804b0e8202b43ad405d81ee028c047805d00960bac006806b01de04443c687910e9202b406540f781ee1fbc3f383130f321f9c1ad81430f6e1e9c3e38115094617242e5817b194606a2039c7e706261f9c03987a681ef07fc07b8b39003a0614006849d035a15e465185b90b9634240a587ce830b2ce40a1879f030a1f0207bc0f700961fdc3f982d3023304643e440f786b2017400680f7038634242db851d03f204543d141c38ffe1ebc039872281ef1c9409880f7100501760a184d306a20764142805c835f067c2644179833e05e20b6c15d02d90636244819f025906163fb88030fa2122c0cf84a1020105f6185807682db067c0af416382f6368a0a5c7f5022a200a069c0d30229050e0b2800c82632004051878e824b1e64051872e82231e740518736820316b418b40a18e561d8c050875881a30b4c40040cb81461d8a05eca41024a06bc0a58184816f08e4613407386b20b4c08f8d96809b03e40a18d4480670cf419b87ea802f0cf4026400d801a005c39d80730086003400b873b006601ce05187a08067003400b883d107620144218033022221040e781ba802f01cc00b40a59b22001a00bcd5503c20244052807502ae05b400b80a30e821d1c3a5873d0e7e0c6405b401782da1c4c0998313002e1ec2052cd550122029405e80a30e921c9c3a5873f01ca028205ec0a5067a355404884f901461d1c3a5873d0e7e0c4c05bc2c9023102966aa8091040a1ec40b687130f4a0b2c189801680e735540f08d0306be01cc27f8157014a028c3a4873d0e9607440658740814b1ec43c987af0f46073c06587a680e73554048835903c2340c59c8159026211f403980a30e8e1cf46e1874a80e71c4c3d887ad03fe1e8c3d382d30405013619b87a6802f04643d1400d802e013400b800d017a005c00680a500e607ac1ad849d09e2173405185070f7a0b4c21383b8814b028c3dc400d80860032039c00d002e2a4c0ab80910952030c0218073093a128443f407382922dfc05180c10f6500360068017009b1d5c025874f093a07b46cd400d802e0034019804d03b2005c03980a303f901ce269828506a20176199805d038604041c682ec80bb11ec0b1404d81460292019c35f08e6013427f400d802e003402e84f901461f043dc87b30952030c019405d802e003400e80a302f900360eb800d1ab613e403d81f6801b005c022800d0596223c446880d10ee0634444400d83ae034404d80c300e601fc05b859f001a01742338a3281a3075c58e836f08d2119404d80c301a102de0f98a2d08c602da02ec59f001a119c02e40a58f2a1f043df80a50f7906f601e803b101905f63ca87c10f6604f607c817d022902f605187c080e7050c0a48728804b06846994017802e028c0128072816b12843b240739aaa02440d280c30eca12a405a402581463554048835903c2069419e835f004a13fc189849d1b36172c2e78ca30a0a15a41b280070952169403985c302b101ce23e84e3098a002421a8778804b355404884a9000e0094039801301020c4c24e8af701262c6200bcd550122081400b81a5018612a43e880b5834203041cf4017840a355404881e1034a0d7c00b8157018613fc6cd85cb0a0a0c4c00380730b8602d404b847d037a375c51583db0279005e6aa81e1017a08146aa81e1034a0d7c27f845f08ca11a406184a9000e009401a80810032005c00982ad040e02241b180d0840f1c642468bdc840b35541af8d5d1a06354403a84ff09320092101c3370231029620080a48403128446a41fd8f6a0ce43e087bd0f720c4c24e81fc83130c4c24e818883ff0c4c18c87e683fb109c164818883f302ec01581150fe5025e269809683e3128c08a81ed8afa06b20f2c77d022a1d6a0f1cd03050e35420edc1db029f078c0a781b083c70904126824f14ed077e5448a37047629f20edcb25150d0736011821c838b0574281853b01fd05d60bd85c882e721c406088ce82bf059c2858174825b127467b8d9a805b306c0358dcc80030004096802d02be05ca0bac1c902e907060878d2b02cd06f60c384e31a4504e60cf813883770d7424e85a5194a33fa0dcc35d093a35842d241b782ce34ac60d411d85d60472050c0a10b45035626882eb01a906c66038c3104922a22092ca41035e04920d5c283079609ea0bcc4a102f106a61948302832f050c6614195836605c206bc4f90952035a0c6c1cf019506261ad811f09d905ee0f584d1088105de0e8817682d705ac39280410e71038e0f480e282db0cf419c87a482330d6c08c40e583d20392073cbe3188903960f5873c81b31e3c1648772819f0a0413d83ab198d00a601480cf02da03640668a4305de) (ReplayFast.packedGroup 6 0x83c0b98d5f03ee1f82107c8b911f601f43f0816d11e507de08081a503a6241c0fb84fb11f624140dc88f283db07b410780ed0f19083e03e872100961e3c0dc87788417007c676420997a210dc62042078f2e1e7c3cd849d06ba04542e58ca30b4a1e6203bc51b0a3214a429a8076832b01f40ca8d5503fa065404e815703f207f4092803b040e03ba0cac1f3041207e40ab8119032a047c0ee80a507c2068425084c70b56147408a80d8832b03bc03e8125032a047c0b681dc8413040c0ac84f903e2073c06c801d03760652103c11f03820652102c16b00761f92094c129195a078c0b0840303d90536549809c827705340a2813a82f30d241a0812e82ef0914596417382f205cc07688a482e7225444d8179002205dc0dd88a6801b00340b94147801a051a04ec00d0139064e00681928407003459e4191801a06420ffc00d0ebd07f6006874483f3003440541f1801a21ba0f6c00d0f0d079600687fa83c700343b641dd801a21220edc00d0f95075e006887a8387003445b41b7801a22b20d8c00d119906be00688ce835b003446f41a9801a22fa0cac00d10c106360068912831300344734185801a245a0bfc00d101d05f6006888a82f700343a94179801a227a0bac00d1141058e00688a282c30034399414f801a204a0a5c00d1069050e0068822827700344194133801a1ff2098c00d0fbd04be00687e8825b003438f4127801a1e22092c00d0f55047e0068864823300344364101801a240207bc00d119503c6006892481cf003448140e5801a249a071c00d0f150366006887081af003441b40d1801a23aa05dc00d110502d60068852815b003440d40a9801a204c251882c80fb009c03e40a38146039c5f18beb0976317a051c47d0b1e2f8c62384c117d9026e0ed80f7013606c41228c0c813709442064053863a014a013c011004d01d66d484dc804f0034013809b01de07746ae8d511a0621bc42c884909420694003807503c6372c4058cc5044210141bf80088137009c04d84d90146340c6a881e11aaa069427f807508ca030c24c8c6b1455028e00684d910f6228c4498193061e0684096409b801a009c01584a9013635740d280ab1199026e00680a91141022e006877680e70034449402780220034013807310c20d042458849008612840cf830f0202202a043c00d116e165c4094073801a009c043807309b205940eb841f032612a40158c6d0116055c0f980c301362fe45d080cd16d9022e1b78bd500fe017c54e4087801a1e2c6cd85c904e61dda039c00d004e13640b284ff0275009e008800d004e02a44374027802200340b280a9124e064c013891080bb127405a4017801a005a015c00d1b59009e18781a30259005e0598812801b009c051804b002e003401580e51b9d00ae00680270146012c00b80ad0ec9005e00680270146005c025835900562a4c27c87910e92248c3b1402b814600ac025835900ba1d84491874680bb012c0728313009612742d181190b9500ae00b80a30f2200ac04b80d88057028c025831306b20cf41b285890ade059c3be4027802e009c0a181d509b20074006805d0056055c0fa84a90066049c1b1806300c22f0c0458a60805701cc006802b010e0b4c3f540878676136400e80e3001900ae26c801d0296342416985b70a3a00aa039c00d02ca136400e8359067603c400b82c100e6034420a8157025e001a02ec027028600340b2833b00ba17242dc80d680bb1c9426c801d022a1c5a015c1150055009e09880270286021c00b815703c21f3c02e87be810f0494013404989f22a4a013c131004e050c00e87ff0f5e003421380450f9d009e01381310152005c04b835b026601243d687f30fc2366c1898339023d0126006805d0f461f243e2842706720622013c1430e46049409880270e4604c401387130e4202ec2e58505084e005c0258411062612740c483e10592021c262402781521e341ad804914a61dc43bd874900fa0b241858026826304c40a18803024b13e409241318262050c4014131828604c40688017012e1fdc1898359029e0d942c585050fa200cc01240d181a21c920a7c33d06721f920a5c35902f9050e02180168093012400b41278676038a092ca93002d0476496826d12dd037e0ce80de805b071c059815d033a00b208cc3e103460582069c0c101a501160ae804481a7128c069411786820472026c1e7009904461ae8d6281ef0c240a740ef801a20fa071c35901e1035e2a68714810b021451940cb87ca068c26640a1814213d40848aaa81432d940bf8bc080ef065408640738e4a0b2c3f2406982d61dca02ec19f02ba038a022c19d022d005e00b805d001a011403984e9014201dc1ad807d019601a416580f080d301a445940cb824e230a050c00d0efa1dec034875a80ef245441588f70b2e218a02ec01701960114039807d001a0c2c02e80770596028468485b70a3a04546cd8844814321740c688ba80ef0c2c1ad833706ca01dc2c3851d022a366c426405d81ca028408a85cb0a0a0172065c045002e01f41ac830b001a01cc06580d71a1201dc2de82cb0a0a017445e40d786b2242446a82cb00ba16c469e40cb86161e440bc876480e7005c05f8045808a005a02ec489035d005e00b8051028601740928073011e028c3a78111009501ce10a87db0fde1c6c01f80730fce))) (q (q (ReplayFast.packedGroup 6 0x7420f814b03d6018c0a688f51b9e2222031c03b00c6373c412414d838222342418b08829701a447b81c1111d051e6ac84f71a1e1f943ed81eb0fc61f941848157013e007424e84830f6a0d740d18cf0819b07440e782068127024c06684ac815b0b740a840a196c62d540798b50810b02140508107015904fe0f48dce807f092401f4135849600fa099c247007d00c6018803e825f0b1c01f412d85a200fa094c245007d049e121803e824b093c01f4121862a00fa08fc23f007d046611e803e822f08ec01f4111847200fa084c237007d041e11a803e820b08cc01f40ff846200fa079c22f007d03ae116803e81c7094c01f40df84a200fa06ec24d007d03661f2803e81ab0f7c01f404f861e013a034c16b00d1010e1a0804281a70fec09440d184d631da005c00b02ed032e1ae80d4818b090401f404f809e045c2418341034e15c4692409f810e069427e81b4810f06940f08195013e10ac01680c3010e12a4015835680d301a441340bd8356026e04d8283007d02ee2cd83c0816f0b1401f40b587e6025201ec03d03e1017602e804a815b088c0568aa9020e2b9a056c10502122d5a04bc281016e00fa04ac27d018a00fa03ac0bd007d011e106803e808b053c06f817e8087120c03a403f808e01140ae819f007e010c07680670039011e01f809700fa011c0768d55003a0114440888509420684075403f80fa025401f40a589b200b204ac0971aaa02ec0c4807d008e025401d81c10359025e022809709f6034403e8189022a17242b78047014a02ec0b381ac814b025c27d800d09f2027e0ac81e0812f01f4023809709fa10ac016834903a20344022818900ea120c0d64097808a007404b88ef022a172c651811111c5025e00e804500fa011c0e88349008607a403a81b9012e206468981a50149025e03e80470b4606e42e485b90b02238204ac00d0159022e04a8c61011631b204ac095096212f462a409598c612cc624408b896e314a021c0d100fa03b402388ef008604d427e81bf103a355446e88e50a3e221a021c04511da1d9c0aa84a907e6010c0d083e117da0e8c6314063837a1d32030c1f70fb600ec40f40478fae011401987d9022a0d742e58ca30b4a1f52022c1b700fa1f0c45580ed115e074445481bb1161010e090849d094222c201ec0d9090a072c03e81250692047c03a81dc806f01f401f400d808a037401b804501160244021803f000e01840ae819d008e019c07380d90266003401e81e7031e14ec28b810f0319018604580910086076c0d781dd03d601846e7802c80c306bc045809106ba08942e68507084e10ac021803f09fe0ee404b82cd0385011e16b804702d207cc09f4037806e075c04580910086018401f404581160244021803f006e01140eb806181de03040b1835d022a128c0cc85cd0366025202fc06300be01845dd406394c2018c545404581160244021803f03aa030c0228195016a07740fa8315094200c41f2808300fe16845478541152101160a4804501e2055c27c84a900562c8c04f40458292011204fc1b70362076c0e58349062a032a022c09f033a06dc0d783e30089027e04f83e3036e034c068409f840601140d7800d01a205740c78031013e14fa022c427008a365c64a81b6806f022c04881e1032a00dc0ab80f11b2e030c0794037808600fc06184a9005607840d2815701e60654078842701c6173428383e1077200dc0308477152903ce0d281af001a0684254802b171d038e254802b03c205040ca815701e2109c021803f0186173428381a51b3e0d5c0db80dd806a001a063c1af06ae0362055c483025d022e021814d007f02ac0bd808b025a00fc20b8127069215342db851d01c6031c0fe403f825a02ac0bd81c9011606540ab816101c602cc06385c90a4a16e40cb8c87007e2ce409340ab834a02aa063cd9b009502ae0fe81ff028e02aa045c1ff025a012c07880c7032a07840bd816d0115031e06e80e2817f13f4029404983b60304092402d818e00b407880f3009202fa07ac149024902fe20b80bf01ea014408984f903b206541fc80c3095200ac5608ab10182005c0eb40f589f23552079c0f11672031a072c1db093e04ca063c0c7018606c4072849f03e206942548356818f03c401680c702ae06c4072849f03e206440a480c3005f12a45bf4001839205740d08dd902e203d4079848707ba00bc00040c7836205d4072849f02ba052c0e380b303e2031c01d807d03c9031e07f81970a5214fa016c12701e213e45498b3902c200b46ae81a500a200fc0ff81fd0182051c0d08ab5018e2b72016c1611672078c0ff817b00fa04b4016808a822707dc01f814281ef01f410340f1822603c40d2817281e303dc0c2815d0226066c03380f082270464078818501ee128c055c4a9015503ae241830f1a9902de0758113016e077c53f4201893a0802104c009041210c42178bba8197121406584dc840b0d2c5b04077838e01dc04c403f807e078c020812c807f00fc01d813080d3040c102806884230b8466d849283ef00f401f820683570fb40d583f283bf044c11b8a8e822703ac05b824d046a2a0205bc251049e02da075c1df146e094c11e8c2281272c3c0498aba818b07dc08980eb0189083e47888b3094623da067c0cf19b507de08981f7048a08b454041f794ee08e45ff41018202) (ReplayFast.packedGroup 6 0xe1c6ce4031810202540c582ed0062003c04e40318062004c01bc083000100c604a8b29006e0124018805c809302542d78a89148a020c06d8048815300f461440a181422a0c08b8a94814304640718c2c805f02840548119005d02a652a811714b5029e03280b4809f013c03340a1977e296408f8bae81272a44623811f1851012e0f7807302dd00ce0508033007a30b2019c0930065002e053800a807f00fc025803f015229d40758a7e81570fcc232846700d902a601f811102522ff2053c0a901ba029a054c0a9020e03145ff40a9980e03cc61140a78016045c0998bfa808b0f54022400b801630145fe81091819002e0058c2101fe30c2005c0eb024e309a000c00b0001029605f8000814702b4000409f99ba000204ec205000102660578000811f060c000401b80360002043ccdf000101e659d800080ef3164000407589fa0002039c4fb000101be16e800080db0ddc000406b86e60002033c371000101961b6800080c70dac000405386d20002027c34d000101361a580008073099c0004037806e00e45458127152900e609a8129187100de60b8a7901be3022004c05d001100ae18e8000804b0b84000401380a6018c013400d84fe01d2000c037004a00e4000807d001a004401584a9009a001c16d801302262b42026c00d00220094000802b0952298402a8ad105b6014201cc025000200e401584a900bd00e601280010022001c01584a9002632fa017c0e31761009603e800d004a01440898011009e0132012c065005e0034012809d029e06a401c81c1012101960178025013a05740cf809102be019c0c64025804a003402781e0804b0274078816303ae00ac04881150b961414039830f0049018e05b805303d9012e0928107018a29c2021c1ed004e02e42de850500861df42418765034213240254043808607b401b800b034a066c05f804b00ba04842ac8d4c808707440138c990b6e147402183210095010e01381d1193216dc28e84270096045439e4027806e03b43b8807d0e3207443ac87730096010c3b440178256012c39780270e7200dc27d8737002e069c0dd4027804e35543944027804e081c0318737190e16f42b881670e5d018e076803680831dc439180410e6d00e601b803900763284017400981a60df4004400b80162d7a029c12d025e040201fc03f180a29cc08c8bfa807f014c01f81051841014e53e80f3150d012602980490252049c535405397b2299c09a8bde8093299406f8bda805b00b4070402f809200bc005810302b101260068206805f039401b80c301ea0124017404f80160562026c4a900562b42023c37f0145011629680a2807b00f408b80f3182d00f662380ff18210046008808300890046008803d09fa00f41928010808b00f4008814116bd004601e80ed003a05040f08011029205540b987ad10e621d409f884a807b00340a081e1008a105c0238145007a03ba023c14903f10116078813b02a607e2016c4a10235005e2d1804f0b9201942dc8c59019a33fa005c017006e02fc00b803709fa03a4005844f002e00dc27e85a90421002e005801709ee00da005c017006e13f4170800b08d6055c1c282290421002e0ab8017006e343c0288449195a002c39187710e6e0104016877b04ee03640238ae2805b005c01b8449195a002c3b881570e6e343c391804100a20b8406c8aeb144a2be4146811115c604dc572400b81b2055c00b803709fa343c1708045009a1cb42248051085600b462d8afd152e002c0858c1900da2d9a026c077006d01160ab8017006e343c0268207011e112465680450e7207ac17084fd01b2316c1a2872f005a012c14580ca809b112400b803709fa03642028c5a808b01443a487270e261cfc202804101b22be2016c0d91875005e00081bf00a500060ab8141032a018c0b28017005a029c07c80fb01fa03dc035814f008a030429d853f0a661484000402d802e018c0b2815700fa030c016808f009204744b7805508462522016c02d00c6072c267819502ae01340a7806b03ce0712026c07d005a018c267819500de076c0f3815d192e14bc026406f80c600b40e58195099e050400b803b021a148c617852b0a12043c0d4401780c600b40ab801680d702a406b4017816603dc1a48195002e04e406b406380fa055c0ca80531672018c0bf801d02c604f40eb4063834a00b40ab819500a62ce40a08d5508d2119422f806b01f2018c05881a503a60334267801d005612a410180c3018e28ac1ae807909e2061c0c085c908fa056c2dc850306461372031c0630072016c156806d146501ae0d280c3005612a41ab814e80c7033407c810d0a52018c0bc85bf019a137423e818700da35ec15640638a5216fc295850900ca05e404c80ab09b900b6215802c80a7014c21580a500a606540ab807d00a2018c0a0842b00de07cc04381f70326107c0358adb034605fa037c05302ae018c03e8051010e07dc0c9806e80d736d4016405389fa0b84031815700fa01440fb809f00d6288c029812e813f0b8427e807781020dda035c4fd00a600c2031c06b02ae018c043814302fa03e405981c701ce134403e81130262065c0478523185e070a031c06300d706540358d0f0f4901ae0ab88070076065427e8141108a21546aa8343107202cc035819d00ed018e0ab8d0f00a213f427b8147013e)) (q (ReplayFast.packedGroup 4 0x1a010c021004a0adc0334025811e00e400181370136018c012804504510096001808f034a12a420f808a804300e40018097001a0084031807104320dfc04540218072000c006806b03e602340e6850f008d000e001803d0002001603780cf00f1000e000803d04b2097404c800306fe02f2001c3cb000233e401e825d008200e4046806d0122013c12c8001000e00140018be10042107c0148025004e010c0444029805a080451c802907fe083a020c03d04ba013c0368259079600040f985b31b8202f465483ad057a0004020805f041207b2020c0590966168201fc00900a205a201ec00107e500ce01680d5006500260398075001100ee020803d03ee00ec3f1403d808207dc4124025809a2bc45144001814a00940004037807a02a460081331859005e05080928003000401b804900da021403f803f012e115c232808702d2161400b4085800216a403f8037013600e409b4017810a005a02dcb2917b9012601b80870092015603e8dd68093015402d8097009201b202dc03f0416025a02ac07d007208a42d4837b1492375c04d404d80b6015454540498b8e16a400d4043861e1dec021871a806300c4041804d00920204142821f04320dec0648a2a809b00c4040804d04320dec04180c902450126018800f0106020410f8a2b0192) (q (ReplayFast.packedGroup 3 0x45368083000700e4002800d000601fc0008007006a0064004801300b6002a006c08f00de00340558004801b0074254800100060adc03e8cb300fe0cb400a8a2f006e030c019400996b6015c23b809e800b000c002807f03f600e42aa84a90011001601c800500aa000a002c00300fe0034254801100090036001807f03f60244039807d0aaa00ec0348061019a06ea002cad1159612ec56140038952000c0108001001a0014017801700220172006c00d0042008c0d28b1b0072000403d8077000e0adc00f806d026e00fc10b804a8047008c006c003001a0adc04d40218006008403780a3013607cc011c08d0046) (ReplayFast.packedGroup 1 0x1802b000200140328053001e001c05d800901a200c2004c003010200ac0028001014d001e142833305da166c675801a800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18577 : (runProg 6 (evenMask 217) (s18577,get4 s18577 0) p18577).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [12] 0 0 (by decide))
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
  have Z6049 := (m.poolC false [5, 18] [12] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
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
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h20 h60 h64 h76 h79 h80 h84 h91 h96 h103 h106 h124 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u96 (R u93 (R u79 Z1582 79) 93) 96)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have u75 := (R (R (R (R u79 (R Z773 u77 77) 79) u80 80) u95 95) u111 111)
  have u71 := (R (R (R (R u79 (R Z774 u77 77) 79) u80 80) u95 95) u111 111)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u7 := (R u71 Z300 71)
  have u72 := (R u103 (R u79 (R u71 Z335 71) 79) 103)
  have u69 := (R u103 (R u79 (R u71 Z341 71) 79) 103)
  have u87 := (R u103 (R u79 (R u71 Z346 71) 79) 103)
  have u11 := (R u75 Z512 75)
  have u73 := (R u79 (R u76 (R u75 Z539 75) 76) 79)
  have u107 := (R u79 (R u76 (R u75 Z545 75) 76) 79)
  have good : Claims4 f s18577 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5189 u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6652 u64 64),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2749,Z7739,Z2749,Z2749⟩,(R Z4043 u72 72)⟩,⟨⟨(R u76 (R u75 Z600 75) 76),(R Z5610 u106 106),(R u76 (R u75 Z600 75) 76),(R u76 (R u75 Z600 75) 76)⟩,⟨Z1869,Z6850,Z1869,Z1869⟩,(R u60 Z2950 60),Z4452⟩,⟨⟨(R (R Z1091 u69 69) u87 87),Z5807,(R (R Z1091 u69 69) u87 87),(R (R Z1091 u69 69) u87 87)⟩,⟨(R Z2211 u11 11),Z7028,(R Z2211 u11 11),(R Z2211 u11 11)⟩,Z3318,Z4714⟩,⟨⟨Z1354,Z6392,Z1354,Z1354⟩,⟨(R u113 Z2509 113),(R Z7577 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3735,(R (R Z4890 u72 72) u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5475 u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1763 u106 106),Z6720,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2785,Z7769,Z2785,Z2785⟩,Z4155⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z5645,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨Z1962,Z6915,Z1962,Z1962⟩,(R u60 Z3009 60),(R Z4566 u107 107)⟩,⟨⟨Z1137,(R (R Z5862 u107 107) u127 127),Z1137,Z1137⟩,⟨(R u45 Z2299 45),(R Z7291 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3512,(R Z4764 u72 72)⟩,⟨⟨(R u60 (R u20 Z1422 20) 60),Z6460,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u49 Z2528 49),Z7630,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3826,(R Z5102 u87 87)⟩⟩,⟨⟨⟨Z267,(R Z5519 u87 87),Z267,Z267⟩,⟨Z1829,Z6807,Z1829,Z1829⟩,⟨(R Z2866 u64 64),Z7813,(R Z2866 u64 64),(R Z2866 u64 64)⟩,(R Z4188 u127 127)⟩,⟨⟨(R u20 Z941 20),(R (R Z5689 u91 91) u106 106),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z2030,Z6969,Z2030,Z2030⟩,(R u60 Z3068 60),Z4615⟩,⟨⟨Z1201,Z6016,Z1201,Z1201⟩,⟨(R u45 Z2335 45),Z7509,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3579,(R (R (R Z4819 u72 72) u87 87) u106 106)⟩,⟨⟨(R u93 Z1497 93),Z6524,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2588 49),Z7668,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3878,(R Z5126 u127 127)⟩⟩,⟨⟨⟨(R u16 Z371 16),(R (R Z5567 u87 87) u106 106),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1852,Z6827,Z1852,Z1852⟩,⟨Z2882,(R Z7841 u64 64),Z2882,Z2882⟩,(R (R Z4376 u87 87) u91 91)⟩,⟨⟨(R u20 Z1001 20),(R Z5770 u106 106),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u103 Z2064 103),Z6994,(R u103 Z2064 103),(R u103 Z2064 103)⟩,Z3183,(R Z4676 u107 107)⟩,⟨⟨(R u93 Z1287 93),Z6200,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u16 Z2444 16),(R Z7545 u64 64),(R u16 Z2444 16),(R u16 Z2444 16)⟩,Z3671,(R (R Z4845 u72 72) u91 91)⟩,⟨⟨(R u93 Z1534 93),Z6588,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u60 (R u20 Z2646 20) 60),Z7710,(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩,(R (R Z4002 u72 72) u91 91),Z5161⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5425 u87 87) u107 107),Z35,Z35⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6668,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2757,Z7746,Z2757,Z2757⟩,(R (R Z4048 u72 72) u127 127)⟩,⟨⟨(R u76 Z607 76),(R Z5618 u106 106),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1924,Z6857,Z1924,Z1924⟩,(R u60 Z2962 60),(R Z4467 u127 127)⟩,⟨⟨Z1111,(R Z5816 u127 127),Z1111,Z1111⟩,⟨Z2242,(R Z7035 u64 64),Z2242,Z2242⟩,Z3337,(R Z4719 u127 127)⟩,⟨⟨Z1358,Z6412,Z1358,Z1358⟩,⟨(R u113 Z2513 113),Z7582,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3759,(R Z4896 u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5488 u106 106) u107 107),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1815 u67 67) u107 107),Z6729,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨(R (R Z2835 u87 87) u127 127),Z7780,(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩,(R Z4166 u107 107)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5665 u91 91) u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1971,Z6950,Z1971,Z1971⟩,(R (R (R (R Z3048 u91 91) u107 107) u124 124) u127 127),Z4583⟩,⟨⟨Z1143,Z5956,Z1143,Z1143⟩,⟨(R u45 Z2308 45),Z7493,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3531,(R Z4800 u72 72)⟩,⟨⟨(R u29 Z1470 29),Z6476,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2550 113),Z7638,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3854,(R (R Z5109 u87 87) u107 107)⟩⟩,⟨⟨⟨Z293,(R (R Z5527 u87 87) u91 91),Z293,Z293⟩,⟨Z1833,Z6812,Z1833,Z1833⟩,⟨Z2870,(R Z7822 u64 64),Z2870,Z2870⟩,Z4334⟩,⟨⟨(R (R (R Z988 u67 67) u87 87) u91 91),(R (R Z5696 u91 91) u107 107),(R (R (R Z988 u67 67) u87 87) u91 91),(R (R (R Z988 u67 67) u87 87) u91 91)⟩,⟨Z2044,Z6974,Z2044,Z2044⟩,(R (R u60 Z3075 60) u64 64),(R Z4620 u127 127)⟩,⟨⟨(R u20 Z1207 20),Z6049,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u45 Z2339 45),Z7515,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3596,(R (R Z4824 u72 72) u87 87)⟩,⟨⟨(R u29 Z1506 29),Z6540,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2603 113),(R Z7677 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3882,(R (R Z5132 u91 91) u107 107)⟩⟩,⟨⟨⟨Z476,(R (R Z5575 u87 87) u107 107),Z476,Z476⟩,⟨Z1857,Z6832,Z1857,Z1857⟩,⟨Z2886,(R Z7847 u64 64),Z2886,Z2886⟩,(R Z4402 u87 87)⟩,⟨⟨(R u20 Z1005 20),(R (R Z5778 u107 107) u127 127),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z2073,Z7009,Z2073,Z2073⟩,Z3208,(R Z4687 u107 107)⟩,⟨⟨Z1310,Z6220,Z1310,Z1310⟩,⟨Z2473,Z7559,Z2473,Z2473⟩,Z3677,(R (R Z4869 u72 72) u106 106)⟩,⟨⟨(R u29 Z1566 29),Z6604,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2666,Z7719,Z2666,Z2666⟩,(R Z4016 u72 72),(R Z5173 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z5448 u91 91) u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1735,Z6684,Z1735,Z1735⟩,⟨Z2774,Z7752,Z2774,Z2774⟩,(R Z4135 u87 87)⟩,⟨⟨Z671,(R (R Z5632 u106 106) u107 107),Z671,Z671⟩,⟨Z1940,Z6867,Z1940,Z1940⟩,(R Z2994 u124 124),(R Z4496 u91 91)⟩,⟨⟨Z1119,(R Z5845 u106 106),Z1119,Z1119⟩,⟨Z2247,Z7224,Z2247,Z2247⟩,Z3353,(R Z4732 u127 127)⟩,⟨⟨Z1382,Z6428,Z1382,Z1382⟩,⟨(R u113 Z2517 113),Z7589,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3763,(R (R Z4903 u72 72) u127 127)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z5498 u107 107) u127 127),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1821,Z6796,Z1821,Z1821⟩,⟨Z2844,Z7797,Z2844,Z2844⟩,Z4172⟩,⟨⟨Z883,(R (R Z5671 u91 91) u127 127),Z883,Z883⟩,⟨Z1975,Z6957,Z1975,Z1975⟩,(R u60 Z3054 60),(R Z4593 u106 106)⟩,⟨⟨Z1147,Z5984,Z1147,Z1147⟩,⟨(R u109 Z2325 109),Z7498,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3540,(R (R Z4807 u72 72) u107 107)⟩,⟨⟨(R u29 Z1475 29),(R Z6492 u64 64),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u113 Z2554 113),Z7654,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3863,(R (R Z5114 u87 87) u127 127)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z5544 u87 87) u106 106),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1837,(R Z6817 u64 64),Z1837,Z1837⟩,⟨Z2874,Z7830,Z2874,Z2874⟩,Z4352⟩,⟨⟨(R u20 Z993 20),(R Z5703 u91 91),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z2049,Z6980,Z2049,Z2049⟩,(R u45 (R u29 Z3121 29) 45),(R Z4656 u106 106)⟩,⟨⟨(R u20 Z1214 20),Z6064,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u109 Z2363 109),Z7525,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3633,(R (R Z4832 u72 72) u107 107)⟩,⟨⟨(R u29 Z1510 29),Z6556,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2613 113),Z7683,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3886,(R (R Z5137 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u76 Z497 76),(R (R Z5580 u87 87) u127 127),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1861,Z6839,Z1861,Z1861⟩,(R u49 Z2895 49),(R Z4415 u87 87)⟩,⟨⟨(R u20 Z1009 20),(R (R Z5796 u106 106) u107 107),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z2151,Z7014,Z2151,Z2151⟩,(R Z3234 u64 64),Z4695⟩,⟨⟨Z1328,Z6352,Z1328,Z1328⟩,⟨(R (R Z2483 u80 80) u111 111),(R Z7566 u64 64),(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩,Z3710,(R Z4874 u72 72)⟩,⟨⟨(R u96 Z1647 96),Z6620,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R (R Z2678 u84 84) u124 124),Z7724,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,(R (R Z4027 u72 72) u107 107),(R Z5178 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z5466 u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1759 u106 106),Z6704,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2781,(R Z7758 u64 64),Z2781,Z2781⟩,(R Z4143 u91 91)⟩,⟨⟨Z696,(R Z5638 u107 107),Z696,Z696⟩,⟨Z1947,Z6876,Z1947,Z1947⟩,(R (R Z2998 u106 106) u124 124),(R (R Z4512 u91 91) u127 127)⟩,⟨⟨Z1131,(R Z5855 u107 107),Z1131,Z1131⟩,⟨(R u60 Z2254 60),Z7276,(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3454,(R Z4759 u72 72)⟩,⟨⟨(R Z1386 u11 11),Z6444,(R Z1386 u11 11),(R Z1386 u11 11)⟩,⟨Z2522,Z7612,Z2522,Z2522⟩,Z3774,(R Z5095 u106 106)⟩⟩,⟨⟨⟨Z247,(R Z5512 u87 87),Z247,Z247⟩,⟨Z1825,Z6801,Z1825,Z1825⟩,⟨Z2859,Z7806,Z2859,Z2859⟩,Z4183⟩,⟨⟨(R Z931 u84 84),(R Z5676 u91 91),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u103 (R u71 Z2013 71) 103),Z6963,(R u103 (R u71 Z2013 71) 103),(R u103 (R u71 Z2013 71) 103)⟩,(R u60 Z3061 60),Z4602⟩,⟨⟨Z1170,Z6000,Z1170,Z1170⟩,⟨(R u45 Z2331 45),Z7504,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3572,(R (R Z4812 u72 72) u127 127)⟩,⟨⟨(R u93 Z1486 93),Z6508,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2558 113),Z7664,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3874,(R Z5121 u107 107)⟩⟩,⟨⟨⟨(R u16 Z367 16),(R Z5554 u87 87),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1847,Z6822,Z1847,Z1847⟩,⟨Z2878,Z7835,Z2878,Z2878⟩,(R Z4366 u127 127)⟩,⟨⟨(R u20 Z997 20),Z5757,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u103 Z2058 103),Z6987,(R u103 Z2058 103),(R u103 Z2058 103)⟩,Z3158,(R Z4667 u106 106)⟩,⟨⟨(R (R (R Z1250 u72 72) u84 84) u87 87),Z6084,(R (R (R Z1250 u72 72) u84 84) u87 87),(R (R (R Z1250 u72 72) u84 84) u87 87)⟩,⟨(R u45 Z2383 45),Z7539,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3642,(R (R Z4840 u72 72) u91 91)⟩,⟨⟨(R u96 (R u93 Z1530 93) 96),Z6572,(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨(R u113 Z2617 113),Z7689,(R u113 Z2617 113),(R u113 Z2617 113)⟩,(R Z3992 u72 72),(R Z5156 u127 127)⟩⟩,⟨⟨⟨(R u76 (R u75 Z593 75) 76),(R (R Z5591 u91 91) u106 106),(R u76 (R u75 Z593 75) 76),(R u76 (R u75 Z593 75) 76)⟩,⟨Z1865,Z6846,Z1865,Z1865⟩,(R u113 Z2933 113),(R Z4442 u106 106)⟩,⟨⟨(R u29 Z1044 29),(R Z5802 u107 107),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2158,Z7022,Z2158,Z2158⟩,(R u96 Z3305 96),Z4704⟩,⟨⟨Z1335,Z6376,Z1335,Z1335⟩,⟨(R u49 Z2505 49),Z7572,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3718,(R (R Z4885 u72 72) u106 106)⟩,⟨⟨(R u96 (R (R Z1656 u80 80) u95 95) 96),Z6636,(R u96 (R (R Z1656 u80 80) u95 95) 96),(R u96 (R (R Z1656 u80 80) u95 95) 96)⟩,⟨(R u113 Z2708 113),Z7730,(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R Z4032 u72 72),Z5183⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z5192 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6656,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2750,(R Z7740 u64 64),Z2750,Z2750⟩,(R Z4044 u72 72)⟩,⟨⟨(R u76 (R u75 Z601 75) 76),Z5612,(R u76 (R u75 Z601 75) 76),(R u76 (R u75 Z601 75) 76)⟩,⟨Z1870,Z6854,Z1870,Z1870⟩,(R u60 Z2958 60),Z4454⟩,⟨⟨Z1095,(R Z5810 u127 127),Z1095,Z1095⟩,⟨(R Z2212 u11 11),Z7029,(R Z2212 u11 11),(R Z2212 u11 11)⟩,Z3327,Z4715⟩,⟨⟨Z1355,(R Z6400 u64 64),Z1355,Z1355⟩,⟨(R u113 Z2510 113),Z7578,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3737,(R (R Z4892 u72 72) u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5476,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1765,Z6723,Z1765,Z1765⟩,⟨Z2786,Z7770,Z2786,Z2786⟩,Z4156⟩,⟨⟨(R u16 Z792 16),(R Z5646 u127 127),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1963,Z6946,Z1963,Z1963⟩,Z3018,(R Z4567 u107 107)⟩,⟨⟨Z1138,Z5864,Z1138,Z1138⟩,⟨(R u45 Z2301 45),Z7489,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3527,(R Z4766 u72 72)⟩,⟨⟨(R u60 (R u20 Z1428 20) 60),Z6464,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u49 Z2530 49),(R Z7631 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3827,(R (R Z5103 u87 87) u91 91)⟩⟩,⟨⟨⟨Z290,(R (R Z5520 u87 87) u127 127),Z290,Z290⟩,⟨Z1830,Z6808,Z1830,Z1830⟩,⟨Z2867,(R Z7816 u64 64),Z2867,Z2867⟩,Z4318⟩,⟨⟨(R (R (R (R Z983 u67 67) u84 84) u87 87) u91 91),(R (R Z5691 u91 91) u106 106),(R (R (R (R Z983 u67 67) u84 84) u87 87) u91 91),(R (R (R (R Z983 u67 67) u84 84) u87 87) u91 91)⟩,⟨Z2041,Z6971,Z2041,Z2041⟩,(R u60 Z3072 60),Z4616⟩,⟨⟨(R u20 Z1202 20),Z6020,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u45 Z2336 45),(R Z7511 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3589,(R (R (R Z4820 u72 72) u87 87) u107 107)⟩,⟨⟨(R (R u93 (R Z1499 u77 77) 93) u95 95),Z6528,(R (R u93 (R Z1499 u77 77) 93) u95 95),(R (R u93 (R Z1499 u77 77) 93) u95 95)⟩,⟨(R u49 Z2589 49),Z7671,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3879,(R Z5128 u91 91)⟩⟩,⟨⟨⟨(R u16 Z373 16),(R (R (R Z5571 u87 87) u106 106) u127 127),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1853,(R Z6828 u64 64),Z1853,Z1853⟩,⟨Z2883,(R Z7842 u64 64),Z2883,Z2883⟩,(R Z4384 u87 87)⟩,⟨⟨(R u20 Z1002 20),(R Z5772 u106 106),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z2067,Z6995,Z2067,Z2067⟩,Z3195,(R Z4678 u107 107)⟩,⟨⟨(R (R Z1304 u73 73) u91 91),Z6204,(R (R Z1304 u73 73) u91 91),(R (R Z1304 u73 73) u91 91)⟩,⟨(R u16 Z2453 16),Z7546,(R u16 Z2453 16),(R u16 Z2453 16)⟩,Z3672,(R (R Z4847 u72 72) u91 91)⟩,⟨⟨(R u93 Z1535 93),Z6592,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u20 Z2647 20),Z7712,(R u20 Z2647 20),(R u20 Z2647 20)⟩,(R (R Z4004 u72 72) u91 91),Z5163⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z5426 u87 87),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6672 u64 64),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2764,(R Z7747 u64 64),Z2764,Z2764⟩,Z4130⟩,⟨⟨(R u76 Z611 76),Z5620,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1927,Z6861,Z1927,Z1927⟩,Z2965,(R Z4468 u127 127)⟩,⟨⟨Z1114,(R (R Z5838 u106 106) u107 107),Z1114,Z1114⟩,⟨Z2243,(R Z7036 u64 64),Z2243,Z2243⟩,Z3339,(R Z4720 u127 127)⟩,⟨⟨Z1359,Z6416,Z1359,Z1359⟩,⟨(R u113 Z2514 113),Z7583,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3760,(R (R Z4897 u72 72) u127 127)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5493 u106 106) u127 127),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1818,Z6793,Z1818,Z1818⟩,⟨Z2840,(R Z7781 u64 64),Z2840,Z2840⟩,(R Z4167 u107 107)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5666 u91 91) u107 107),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1972,Z6952,Z1972,Z1972⟩,(R (R (R Z3049 u91 91) u107 107) u124 124),Z4584⟩,⟨⟨Z1144,Z5976,Z1144,Z1144⟩,⟨(R u45 Z2312 45),Z7494,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3533,(R (R Z4801 u72 72) u91 91)⟩,⟨⟨(R u29 Z1471 29),Z6480,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u113 Z2551 113),Z7639,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3858,(R Z5110 u87 87)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z5528 u87 87) u91 91),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1834,Z6813,Z1834,Z1834⟩,⟨Z2871,Z7824,Z2871,Z2871⟩,Z4336⟩,⟨⟨(R u20 Z990 20),(R Z5698 u91 91),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z2045,Z6975,Z2045,Z2045⟩,(R (R u60 Z3077 60) u64 64),(R (R Z4651 u106 106) u107 107)⟩,⟨⟨(R u20 Z1208 20),Z6052,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R u109 Z2357 109),Z7516,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3613,(R (R (R Z4825 u72 72) u87 87) u127 127)⟩,⟨⟨(R u29 Z1507 29),Z6544,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2604 113),Z7679,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3883,(R Z5133 u91 91)⟩⟩,⟨⟨⟨Z478,(R (R (R Z5576 u87 87) u107 107) u127 127),Z478,Z478⟩,⟨Z1858,Z6833,Z1858,Z1858⟩,⟨Z2887,(R Z7851 u64 64),Z2887,Z2887⟩,(R Z4404 u87 87)⟩,⟨⟨(R u20 Z1006 20),(R Z5782 u127 127),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u45 Z2084 45),Z7010,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3209,(R (R Z4691 u107 107) u127 127)⟩,⟨⟨Z1321,Z6224,Z1321,Z1321⟩,⟨Z2475,(R Z7560 u64 64),Z2475,Z2475⟩,Z3691,(R (R Z4870 u72 72) u107 107)⟩,⟨⟨(R u29 Z1568 29),Z6608,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2675 u124 124),Z7720,(R Z2675 u124 124),(R Z2675 u124 124)⟩,(R (R Z4022 u72 72) u106 106),(R Z5174 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z5449 u91 91),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1736,(R Z6688 u64 64),Z1736,Z1736⟩,⟨Z2775,(R Z7753 u64 64),Z2775,Z2775⟩,(R Z4136 u87 87)⟩,⟨⟨(R u16 Z682 16),(R Z5633 u106 106),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1943,(R Z6868 u64 64),Z1943,Z1943⟩,(R (R Z2995 u106 106) u124 124),(R Z4498 u91 91)⟩,⟨⟨Z1121,(R (R Z5846 u106 106) u127 127),Z1121,Z1121⟩,⟨(R u60 Z2248 60),Z7235,(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3417,(R (R Z4754 u72 72) u87 87)⟩,⟨⟨(R Z1383 u11 11),Z6432,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨(R u113 Z2518 113),Z7592,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3765,(R Z5088 u87 87)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5499,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1822,Z6798,Z1822,Z1822⟩,⟨Z2847,Z7798,Z2847,Z2847⟩,Z4174⟩,⟨⟨(R u20 Z894 20),(R (R Z5673 u91 91) u106 106),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1976,(R Z6958 u64 64),Z1976,Z1976⟩,(R u60 Z3055 60),(R Z4595 u106 106)⟩,⟨⟨Z1155,Z5988,Z1155,Z1155⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),(R Z7500 u64 64),(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,Z3564,(R Z4808 u72 72)⟩,⟨⟨(R u29 Z1477 29),Z6496,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2555 113),Z7655,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3866,(R Z5115 u91 91)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z5546 u87 87),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1838,Z6818,Z1838,Z1838⟩,⟨Z2875,(R Z7831 u64 64),Z2875,Z2875⟩,Z4356⟩,⟨⟨(R u20 Z994 20),(R (R Z5704 u91 91) u127 127),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z2050,(R Z6981 u64 64),Z2050,Z2050⟩,(R u109 (R u93 Z3141 93) 109),(R Z4658 u106 106)⟩,⟨⟨Z1217,Z6068,Z1217,Z1217⟩,⟨(R u109 Z2364 109),Z7526,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3635,(R Z4833 u72 72)⟩,⟨⟨(R u96 (R u93 Z1527 93) 96),Z6560,(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u113 Z2614 113),(R Z7684 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,(R Z3979 u72 72),Z5148⟩⟩,⟨⟨⟨(R u76 Z499 76),(R Z5582 u87 87),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1862,Z6840,Z1862,Z1862⟩,(R u113 Z2921 113),(R (R Z4418 u87 87) u127 127)⟩,⟨⟨(R u20 Z1010 20),(R Z5798 u106 106),(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨Z2152,(R Z7015 u64 64),Z2152,Z2152⟩,(R Z3235 u64 64),Z4696⟩,⟨⟨Z1329,Z6356,Z1329,Z1329⟩,⟨(R (R Z2484 u80 80) u111 111),Z7567,(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩,Z3712,(R (R Z4875 u72 72) u127 127)⟩,⟨⟨(R u96 Z1650 96),Z6624,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R (R Z2679 u84 84) u124 124),Z7725,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩,(R (R Z4028 u72 72) u107 107),(R Z5179 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z5468,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1760 u106 106),(R Z6708 u64 64),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2782,Z7761,Z2782,Z2782⟩,Z4151⟩,⟨⟨(R (R Z718 u77 77) u80 80),(R Z5639 u107 107),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨Z1948,Z6879,Z1948,Z1948⟩,Z2999,Z4553⟩,⟨⟨Z1132,(R (R Z5856 u107 107) u127 127),Z1132,Z1132⟩,⟨(R u60 Z2256 60),Z7285,(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3455,(R (R Z4761 u72 72) u106 106)⟩,⟨⟨Z1413,(R Z6448 u64 64),Z1413,Z1413⟩,⟨(R u49 Z2523 49),(R Z7622 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3813,(R Z5096 u107 107)⟩⟩,⟨⟨⟨Z261,(R (R Z5514 u87 87) u106 106),Z261,Z261⟩,⟨Z1826,Z6803,Z1826,Z1826⟩,⟨(R Z2862 u64 64),(R Z7807 u64 64),(R Z2862 u64 64),(R Z2862 u64 64)⟩,Z4184⟩,⟨⟨(R Z932 u84 84),(R Z5678 u91 91),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u103 (R u71 Z2016 71) 103),Z6965,(R u103 (R u71 Z2016 71) 103),(R u103 (R u71 Z2016 71) 103)⟩,(R u60 Z3062 60),Z4603⟩,⟨⟨(R Z1171 u7 7),Z6004,(R Z1171 u7 7),(R Z1171 u7 7)⟩,⟨(R u45 Z2332 45),Z7505,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3574,(R (R Z4813 u72 72) u87 87)⟩,⟨⟨(R u93 Z1488 93),Z6512,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2575,Z7665,Z2575,Z2575⟩,Z3875,Z5122⟩⟩,⟨⟨⟨(R u16 Z368 16),(R Z5555 u87 87),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1848,Z6823,Z1848,Z1848⟩,⟨Z2879,(R Z7836 u64 64),Z2879,Z2879⟩,(R Z4368 u127 127)⟩,⟨⟨(R u20 Z998 20),Z5759,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u103 Z2059 103),Z6989,(R u103 Z2059 103),(R u103 Z2059 103)⟩,(R Z3179 u64 64),(R Z4668 u106 106)⟩,⟨⟨Z1254,Z6088,Z1254,Z1254⟩,⟨(R u45 Z2385 45),Z7540,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3644,(R (R (R Z4842 u72 72) u91 91) u106 106)⟩,⟨⟨(R u93 Z1531 93),Z6576,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2628,Z7691,Z2628,Z2628⟩,(R (R Z3994 u72 72) u87 87),(R Z5158 u106 106)⟩⟩,⟨⟨⟨(R u76 (R u75 Z594 75) 76),(R Z5593 u91 91),(R u76 (R u75 Z594 75) 76),(R u76 (R u75 Z594 75) 76)⟩,⟨Z1866,(R Z6847 u64 64),Z1866,Z1866⟩,(R u113 Z2939 113),(R Z4444 u106 106)⟩,⟨⟨(R u29 Z1056 29),(R Z5803 u107 107),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z2159,Z7024,Z2159,Z2159⟩,(R u96 Z3306 96),(R Z4706 u127 127)⟩,⟨⟨Z1347,Z6380,Z1347,Z1347⟩,⟨(R u113 Z2506 113),Z7573,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3719,(R (R Z4887 u72 72) u106 106)⟩,⟨⟨(R u96 (R (R Z1657 u80 80) u95 95) 96),Z6640,(R u96 (R (R Z1657 u80 80) u95 95) 96),(R u96 (R (R Z1657 u80 80) u95 95) 96)⟩,⟨Z2734,Z7733,Z2734,Z2734⟩,(R Z4034 u72 72),Z5185⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R Z5418 u87 87),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6660,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2754,Z7741,Z2754,Z2754⟩,(R (R Z4046 u72 72) u127 127)⟩,⟨⟨(R u76 Z605 76),Z5615,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6855 u64 64),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u60 Z2959 60),Z4462⟩,⟨⟨Z1107,Z5812,Z1107,Z1107⟩,⟨(R Z2214 u11 11),(R Z7030 u64 64),(R Z2214 u11 11),(R Z2214 u11 11)⟩,Z3333,Z4716⟩,⟨⟨Z1356,Z6404,Z1356,Z1356⟩,⟨(R u113 Z2511 113),Z7580,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3756,(R (R (R Z4893 u72 72) u107 107) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5479,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1788 u39 39),Z6725,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2787,(R Z7775 u64 64),Z2787,Z2787⟩,(R Z4163 u106 106)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5648,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1964,Z6947,Z1964,Z1964⟩,(R (R (R Z3046 u107 107) u124 124) u127 127),(R Z4568 u107 107)⟩,⟨⟨Z1140,(R Z5865 u127 127),Z1140,Z1140⟩,⟨(R u45 Z2303 45),Z7490,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3528,(R (R Z4767 u72 72) u127 127)⟩,⟨⟨(R u96 (R u76 Z1451 76) 96),Z6468,(R u96 (R u76 Z1451 76) 96),(R u96 (R u76 Z1451 76) 96)⟩,⟨(R u49 Z2532 49),(R Z7632 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3829,(R Z5106 u87 87)⟩⟩,⟨⟨⟨Z291,(R (R Z5523 u87 87) u91 91),Z291,Z291⟩,⟨Z1831,Z6810,Z1831,Z1831⟩,⟨Z2868,Z7820,Z2868,Z2868⟩,(R Z4322 u91 91)⟩,⟨⟨(R (R (R Z985 u67 67) u84 84) u87 87),(R (R Z5693 u91 91) u107 107),(R (R (R Z985 u67 67) u84 84) u87 87),(R (R (R Z985 u67 67) u84 84) u87 87)⟩,⟨Z2042,Z6972,Z2042,Z2042⟩,(R (R u60 Z3073 60) u64 64),(R Z4618 u127 127)⟩,⟨⟨Z1204,Z6024,Z1204,Z1204⟩,⟨(R u45 Z2337 45),Z7512,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3591,(R (R Z4821 u72 72) u87 87)⟩,⟨⟨Z1500,(R Z6532 u64 64),Z1500,Z1500⟩,⟨(R u49 Z2591 49),Z7673,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3880,(R Z5129 u91 91)⟩⟩,⟨⟨⟨Z459,(R (R Z5572 u87 87) u107 107),Z459,Z459⟩,⟨Z1854,Z6829,Z1854,Z1854⟩,⟨Z2884,Z7844,Z2884,Z2884⟩,(R Z4386 u87 87)⟩,⟨⟨(R u20 Z1003 20),(R (R Z5773 u106 106) u127 127),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z2068,Z7003,Z2068,Z2068⟩,Z3206,(R Z4679 u107 107)⟩,⟨⟨Z1307,Z6208,Z1307,Z1307⟩,⟨(R Z2456 u64 64),Z7547,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3674,(R (R (R Z4848 u72 72) u91 91) u127 127)⟩,⟨⟨(R u93 Z1536 93),Z6596,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u60 (R u20 Z2648 20) 60),Z7715,(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩,(R Z4012 u72 72),(R Z5164 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5434,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1723,Z6676,Z1723,Z1723⟩,⟨Z2771,Z7748,Z2771,Z2771⟩,Z4132⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z5623,(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨Z1936,(R Z6862 u64 64),Z1936,Z1936⟩,Z2990,(R Z4475 u91 91)⟩,⟨⟨Z1116,(R (R Z5841 u106 106) u107 107),Z1116,Z1116⟩,⟨Z2244,Z7212,Z2244,Z2244⟩,Z3341,(R Z4730 u127 127)⟩,⟨⟨Z1375,Z6420,Z1375,Z1375⟩,⟨(R u113 Z2515 113),Z7585,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3761,(R Z4899 u72 72)⟩⟩,⟨⟨⟨Z141,(R Z5494 u107 107),Z141,Z141⟩,⟨Z1819,Z6794,Z1819,Z1819⟩,⟨Z2841,Z7785,Z2841,Z2841⟩,(R Z4168 u107 107)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5667 u91 91),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1973,Z6954,Z1973,Z1973⟩,(R (R (R (R Z3050 u91 91) u107 107) u124 124) u127 127),(R Z4587 u127 127)⟩,⟨⟨Z1145,Z5977,Z1145,Z1145⟩,⟨(R u109 Z2315 109),Z7495,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3536,(R Z4804 u72 72)⟩,⟨⟨(R u29 Z1473 29),Z6484,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2552 113),(R Z7642 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3860,(R Z5111 u87 87)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R (R Z5530 u87 87) u91 91),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1835,Z6815,Z1835,Z1835⟩,⟨Z2872,Z7825,Z2872,Z2872⟩,Z4350⟩,⟨⟨(R u20 Z991 20),(R Z5700 u91 91),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z2046,Z6977,Z2046,Z2046⟩,(R (R u60 Z3078 60) u64 64),(R (R Z4652 u106 106) u107 107)⟩,⟨⟨Z1211,Z6056,Z1211,Z1211⟩,⟨(R u109 Z2358 109),Z7517,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3620,(R Z4829 u72 72)⟩,⟨⟨(R u29 Z1508 29),Z6548,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2605 113),Z7680,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3884,(R Z5134 u91 91)⟩⟩,⟨⟨⟨(R Z485 u12 12),(R Z5577 u87 87),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1859,Z6834,Z1859,Z1859⟩,⟨Z2889,(R Z7852 u64 64),Z2889,Z2889⟩,(R Z4406 u87 87)⟩,⟨⟨(R u20 Z1007 20),(R Z5785 u127 127),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R (R (R Z2133 u73 73) u106 106) u107 107),Z7011,(R (R (R Z2133 u73 73) u106 106) u107 107),(R (R (R Z2133 u73 73) u106 106) u107 107)⟩,(R Z3232 u64 64),(R (R Z4692 u107 107) u127 127)⟩,⟨⟨Z1322,(R Z6232 u64 64),Z1322,Z1322⟩,⟨Z2478,Z7564,Z2478,Z2478⟩,Z3707,(R Z4871 u72 72)⟩,⟨⟨(R u96 Z1643 96),Z6612,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R Z2676 u84 84) u124 124),Z7721,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,(R (R Z4023 u72 72) u106 106),(R Z5176 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R Z5450 u91 91),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1751,Z6692,Z1751,Z1751⟩,⟨Z2776,Z7754,Z2776,Z2776⟩,Z4138⟩,⟨⟨(R u16 Z684 16),(R Z5634 u106 106),(R u16 Z684 16),(R u16 Z684 16)⟩,⟨Z1945,Z6872,Z1945,Z1945⟩,(R (R Z2996 u106 106) u124 124),(R Z4506 u91 91)⟩,⟨⟨Z1122,(R (R Z5852 u106 106) u127 127),Z1122,Z1122⟩,⟨(R u60 Z2250 60),Z7242,(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3451,(R Z4755 u72 72)⟩,⟨⟨(R Z1384 u11 11),Z6436,(R Z1384 u11 11),(R Z1384 u11 11)⟩,⟨(R u113 Z2519 113),Z7606,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3767,Z5089⟩⟩,⟨⟨⟨(R u76 Z182 76),Z5501,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1823,Z6799,Z1823,Z1823⟩,⟨Z2852,Z7800,Z2852,Z2852⟩,Z4176⟩,⟨⟨Z926,(R (R Z5674 u91 91) u107 107),Z926,Z926⟩,⟨(R u103 Z2009 103),Z6960,(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R u60 Z3056 60),(R Z4596 u106 106)⟩,⟨⟨Z1161,Z5992,Z1161,Z1161⟩,⟨Z2329,Z7501,Z2329,Z2329⟩,Z3566,(R Z4809 u72 72)⟩,⟨⟨(R u29 Z1483 29),Z6500,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2556 113),Z7661,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3868,Z5118⟩⟩,⟨⟨⟨(R u16 Z364 16),(R (R Z5552 u87 87) u106 106),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1839,Z6820,Z1839,Z1839⟩,⟨Z2876,(R Z7832 u64 64),Z2876,Z2876⟩,Z4362⟩,⟨⟨(R u20 Z995 20),(R (R Z5707 u91 91) u127 127),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R Z2053 u39 39),Z6984,(R Z2053 u39 39),(R Z2053 u39 39)⟩,(R u109 (R u93 Z3150 93) 109),(R Z4659 u106 106)⟩,⟨⟨(R u20 Z1220 20),Z6072,(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨(R u109 Z2365 109),Z7533,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3637,(R Z4836 u72 72)⟩,⟨⟨(R u96 (R u93 Z1528 93) 96),Z6564,(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨(R u113 Z2615 113),Z7685,(R u113 Z2615 113),(R u113 Z2615 113)⟩,(R Z3980 u72 72),(R Z5150 u106 106)⟩⟩,⟨⟨⟨Z502,(R (R Z5583 u87 87) u127 127),Z502,Z502⟩,⟨Z1863,Z6841,Z1863,Z1863⟩,(R u113 Z2927 113),(R (R Z4420 u87 87) u127 127)⟩,⟨⟨(R u20 Z1011 20),(R Z5800 u106 106),(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨Z2156,Z7017,Z2156,Z2156⟩,Z3237,Z4702⟩,⟨⟨Z1330,Z6360,Z1330,Z1330⟩,⟨(R (R Z2485 u80 80) u111 111),Z7570,(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩,Z3715,(R (R (R Z4883 u72 72) u106 106) u107 107)⟩,⟨⟨(R u96 (R (R Z1653 u80 80) u95 95) 96),(R Z6628 u64 64),(R u96 (R (R Z1653 u80 80) u95 95) 96),(R u96 (R (R Z1653 u80 80) u95 95) 96)⟩,⟨(R (R Z2680 u84 84) u124 124),(R Z7726 u64 64),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩,(R Z4030 u72 72),(R Z5181 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R Z5472 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1761,(R Z6712 u64 64),Z1761,Z1761⟩,⟨Z2783,(R Z7762 u64 64),Z2783,Z2783⟩,Z4152⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R Z5641 u107 107),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨Z1949,Z6881,Z1949,Z1949⟩,(R u60 Z3005 60),Z4556⟩,⟨⟨Z1133,(R Z5858 u107 107),Z1133,Z1133⟩,⟨(R u76 Z2286 76),(R Z7289 u64 64),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3456,(R (R Z4762 u72 72) u107 107)⟩,⟨⟨(R u20 Z1415 20),Z6452,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u49 Z2525 49),Z7625,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3816,Z5100⟩⟩,⟨⟨⟨Z262,(R (R Z5515 u87 87) u107 107),Z262,Z262⟩,⟨Z1827,(R Z6805 u64 64),Z1827,Z1827⟩,⟨(R Z2864 u64 64),Z7809,(R Z2864 u64 64),(R Z2864 u64 64)⟩,(R Z4186 u127 127)⟩,⟨⟨(R Z933 u84 84),(R (R Z5679 u91 91) u127 127),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u103 (R u71 Z2022 71) 103),Z6966,(R u103 (R u71 Z2022 71) 103),(R u103 (R u71 Z2022 71) 103)⟩,(R u60 Z3066 60),Z4604⟩,⟨⟨(R Z1172 u7 7),Z6008,(R Z1172 u7 7),(R Z1172 u7 7)⟩,⟨(R u45 Z2333 45),Z7506,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3575,(R (R (R Z4814 u72 72) u87 87) u91 91)⟩,⟨⟨(R u93 Z1493 93),Z6516,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2576 49),(R Z7666 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3876,Z5123⟩⟩,⟨⟨⟨Z369,(R Z5557 u87 87),Z369,Z369⟩,⟨Z1850,Z6824,Z1850,Z1850⟩,⟨Z2880,Z7838,Z2880,Z2880⟩,(R Z4370 u87 87)⟩,⟨⟨(R u20 Z999 20),(R Z5760 u127 127),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u103 Z2061 103),Z6990,(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R Z3181 u64 64),(R (R Z4671 u106 106) u127 127)⟩,⟨⟨(R u29 Z1255 29),(R Z6100 u64 64),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2394 45),Z7543,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3653,(R (R (R Z4843 u72 72) u91 91) u107 107)⟩,⟨⟨(R u93 Z1532 93),Z6580,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u60 (R u20 Z2637 20) 60),Z7705,(R u60 (R u20 Z2637 20) 60),(R u60 (R u20 Z2637 20) 60)⟩,(R (R Z3996 u72 72) u87 87),(R Z5159 u107 107)⟩⟩,⟨⟨⟨(R u76 (R u75 Z595 75) 76),(R Z5594 u91 91),(R u76 (R u75 Z595 75) 76),(R u76 (R u75 Z595 75) 76)⟩,⟨Z1867,Z6848,Z1867,Z1867⟩,Z2946,(R Z4447 u107 107)⟩,⟨⟨(R u29 Z1057 29),(R Z5805 u107 107),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z2197,(R Z7026 u64 64),Z2197,Z2197⟩,(R u96 Z3310 96),(R Z4707 u127 127)⟩,⟨⟨Z1348,Z6384,Z1348,Z1348⟩,⟨(R u113 Z2507 113),Z7575,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3722,(R (R (R Z4888 u72 72) u106 106) u127 127)⟩,⟨⟨(R u49 (R u1 Z1669 1) 49),Z6644,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2743,Z7734,Z2743,Z2743⟩,(R Z4036 u72 72),(R Z5186 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R Z5422 u87 87),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6664,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2755,Z7742,Z2755,Z2755⟩,(R (R Z4047 u72 72) u127 127)⟩,⟨⟨(R u76 Z606 76),(R Z5616 u127 127),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6856,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u60 Z2961 60),Z4464⟩,⟨⟨Z1108,(R Z5813 u127 127),Z1108,Z1108⟩,⟨(R Z2215 u11 11),Z7034,(R Z2215 u11 11),(R Z2215 u11 11)⟩,Z3335,(R Z4718 u127 127)⟩,⟨⟨Z1357,Z6408,Z1357,Z1357⟩,⟨(R u113 Z2512 113),Z7581,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3758,(R Z4894 u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5480 u127 127),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1789,Z6726,Z1789,Z1789⟩,⟨Z2796,Z7776,Z2796,Z2796⟩,(R Z4164 u106 106)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5649 u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1969,Z6949,Z1969,Z1969⟩,(R (R (R Z3047 u91 91) u124 124) u127 127),Z4576⟩,⟨⟨Z1142,(R Z5868 u127 127),Z1142,Z1142⟩,⟨(R u45 Z2305 45),Z7491,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3530,(R (R Z4799 u72 72) u87 87)⟩,⟨⟨(R u29 Z1468 29),Z6472,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2549 113),Z7637,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3830,(R (R Z5108 u87 87) u106 106)⟩⟩,⟨⟨⟨Z292,(R (R (R Z5526 u87 87) u91 91) u107 107),Z292,Z292⟩,⟨Z1832,Z6811,Z1832,Z1832⟩,⟨Z2869,Z7821,Z2869,Z2869⟩,Z4332⟩,⟨⟨(R (R (R Z986 u67 67) u84 84) u91 91),(R (R Z5694 u91 91) u107 107),(R (R (R Z986 u67 67) u84 84) u91 91),(R (R (R Z986 u67 67) u84 84) u91 91)⟩,⟨Z2043,Z6973,Z2043,Z2043⟩,(R (R u60 Z3074 60) u64 64),(R Z4619 u127 127)⟩,⟨⟨Z1205,(R Z6028 u64 64),Z1205,Z1205⟩,⟨(R u45 Z2338 45),Z7514,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3594,(R (R Z4822 u72 72) u87 87)⟩,⟨⟨(R u29 Z1505 29),Z6536,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2602 113),Z7676,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3881,(R (R Z5131 u91 91) u106 106)⟩⟩,⟨⟨⟨Z465,(R (R Z5573 u87 87) u107 107),Z465,Z465⟩,⟨Z1856,Z6831,Z1856,Z1856⟩,⟨Z2885,(R Z7845 u64 64),Z2885,Z2885⟩,(R (R Z4394 u87 87) u106 106)⟩,⟨⟨(R u20 Z1004 20),(R Z5774 u107 107),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z2070,Z7004,Z2070,Z2070⟩,Z3207,(R Z4680 u107 107)⟩,⟨⟨Z1309,Z6212,Z1309,Z1309⟩,⟨Z2472,(R Z7556 u64 64),Z2472,Z2472⟩,Z3675,(R (R Z4867 u72 72) u127 127)⟩,⟨⟨(R u29 Z1564 29),(R Z6600 u64 64),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2660,Z7716,Z2660,Z2660⟩,(R Z4015 u72 72),(R (R Z5172 u106 106) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z5438,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1734,Z6680,Z1734,Z1734⟩,⟨Z2773,Z7749,Z2773,Z2773⟩,(R Z4134 u87 87)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5624 u127 127),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1937,Z6863,Z1937,Z1937⟩,(R (R Z2993 u106 106) u124 124),(R (R Z4492 u91 91) u107 107)⟩,⟨⟨Z1118,(R Z5843 u106 106),Z1118,Z1118⟩,⟨(R u60 Z2245 60),Z7221,(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3351,(R Z4731 u127 127)⟩,⟨⟨(R Z1381 u11 11),Z6424,(R Z1381 u11 11),(R Z1381 u11 11)⟩,⟨(R u113 Z2516 113),Z7586,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3762,(R (R Z4900 u72 72) u127 127)⟩⟩,⟨⟨⟨(R u20 Z147 20),(R Z5497 u107 107),(R u20 Z147 20),(R u20 Z147 20)⟩,⟨Z1820,Z6795,Z1820,Z1820⟩,⟨Z2843,Z7789,Z2843,Z2843⟩,Z4170⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5670 u91 91),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1974,Z6956,Z1974,Z1974⟩,(R (R (R Z3051 u91 91) u107 107) u127 127),(R Z4588 u127 127)⟩,⟨⟨Z1146,Z5980,Z1146,Z1146⟩,⟨(R u109 Z2316 109),Z7496,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3538,(R (R Z4806 u72 72) u106 106)⟩,⟨⟨(R u29 Z1474 29),Z6488,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2553 113),Z7653,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3861,(R Z5113 u87 87)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R (R (R Z5531 u87 87) u91 91) u127 127),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1836,Z6816,Z1836,Z1836⟩,⟨Z2873,(R Z7826 u64 64),Z2873,Z2873⟩,Z4351⟩,⟨⟨(R u20 Z992 20),(R (R Z5701 u91 91) u127 127),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z2048,Z6979,Z2048,Z2048⟩,(R u45 (R u29 Z3115 29) 45),(R Z4655 u106 106)⟩,⟨⟨(R u20 Z1213 20),Z6060,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u109 Z2359 109),Z7519,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3632,(R (R Z4831 u72 72) u106 106)⟩,⟨⟨(R u29 Z1509 29),Z6552,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2612 113),(R Z7681 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3885,(R Z5136 u91 91)⟩⟩,⟨⟨⟨(R u76 Z496 76),(R Z5579 u87 87),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1860,Z6836,Z1860,Z1860⟩,Z2892,(R Z4414 u87 87)⟩,⟨⟨(R u20 Z1008 20),(R Z5788 u127 127),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z2150,Z7012,Z2150,Z2150⟩,(R Z3233 u64 64),Z4694⟩,⟨⟨Z1327,Z6349,Z1327,Z1327⟩,⟨(R Z2482 u111 111),(R Z7565 u64 64),(R Z2482 u111 111),(R Z2482 u111 111)⟩,Z3708,(R Z4872 u72 72)⟩,⟨⟨(R u96 Z1645 96),Z6616,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R Z2677 u84 84),(R Z7722 u64 64),(R Z2677 u84 84),(R Z2677 u84 84)⟩,(R (R Z4024 u72 72) u106 106),(R (R Z5177 u106 106) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z5464,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1754,Z6696,Z1754,Z1754⟩,⟨Z2780,Z7757,Z2780,Z2780⟩,(R Z4142 u91 91)⟩,⟨⟨(R u16 Z686 16),(R (R Z5637 u106 106) u127 127),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1946,(R Z6873 u64 64),Z1946,Z1946⟩,(R Z2997 u106 106),(R Z4507 u91 91)⟩,⟨⟨Z1125,(R Z5853 u107 107),Z1125,Z1125⟩,⟨Z2253,Z7255,Z2253,Z2253⟩,Z3452,(R (R Z4756 u72 72) u91 91)⟩,⟨⟨(R Z1385 u11 11),Z6440,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u113 Z2521 113),(R Z7611 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3773,(R Z5090 u91 91)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R Z5502 u127 127),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨Z1824,Z6800,Z1824,Z1824⟩,⟨Z2856,Z7801,Z2856,Z2856⟩,Z4182⟩,⟨⟨(R Z930 u84 84),(R Z5675 u91 91),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u103 (R u71 Z2010 71) 103),Z6961,(R u103 (R u71 Z2010 71) 103),(R u103 (R u71 Z2010 71) 103)⟩,(R u60 Z3060 60),(R Z4599 u107 107)⟩,⟨⟨(R Z1169 u7 7),Z5996,(R Z1169 u7 7),(R Z1169 u7 7)⟩,⟨(R u45 Z2330 45),Z7503,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3570,(R Z4811 u72 72)⟩,⟨⟨(R u93 Z1485 93),Z6504,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2557 113),Z7662,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3873,(R Z5120 u106 106)⟩⟩,⟨⟨⟨Z366,(R (R Z5553 u87 87) u107 107),Z366,Z366⟩,⟨Z1846,Z6821,Z1846,Z1846⟩,⟨Z2877,Z7834,Z2877,Z2877⟩,Z4364⟩,⟨⟨(R u20 Z996 20),(R Z5754 u106 106),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u103 Z2057 103),Z6986,(R u103 Z2057 103),(R u103 Z2057 103)⟩,(R u109 (R u93 Z3151 93) 109),(R Z4666 u106 106)⟩,⟨⟨(R u96 Z1242 96),Z6080,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2381 u106 106),Z7534,(R Z2381 u106 106),(R Z2381 u106 106)⟩,Z3639,(R (R Z4837 u72 72) u127 127)⟩,⟨⟨(R u96 (R u93 Z1529 93) 96),(R Z6568 u64 64),(R u96 (R u93 Z1529 93) 96),(R u96 (R u93 Z1529 93) 96)⟩,⟨(R u113 Z2616 113),(R Z7686 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,(R Z3990 u72 72),(R Z5151 u107 107)⟩⟩,⟨⟨⟨(R (R Z510 u73 73) u106 106),(R Z5589 u91 91),(R (R Z510 u73 73) u106 106),(R (R Z510 u73 73) u106 106)⟩,⟨Z1864,Z6842,Z1864,Z1864⟩,(R u113 Z2928 113),Z4434⟩,⟨⟨(R u20 Z1014 20),(R (R Z5801 u106 106) u127 127),(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨Z2157,Z7020,Z2157,Z2157⟩,Z3304,Z4703⟩,⟨⟨Z1333,Z6364,Z1333,Z1333⟩,⟨(R (R Z2486 u80 80) u111 111),Z7571,(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩,Z3716,(R (R Z4884 u72 72) u106 106)⟩,⟨⟨(R u96 (R (R Z1655 u80 80) u95 95) 96),Z6632,(R u96 (R (R Z1655 u80 80) u95 95) 96),(R u96 (R (R Z1655 u80 80) u95 95) 96)⟩,⟨(R u49 Z2682 49),Z7728,(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R Z4031 u72 72),(R (R Z5182 u107 107) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R Z5474 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1762 u106 106),Z6719,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2784,(R Z7767 u64 64),Z2784,Z2784⟩,Z4154⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z5643,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨Z1950,Z6905,Z1950,Z1950⟩,(R u60 Z3006 60),(R Z4564 u106 106)⟩,⟨⟨Z1134,(R (R Z5859 u107 107) u127 127),Z1134,Z1134⟩,⟨(R (R (R Z2289 u106 106) u107 107) u124 124),Z7290,(R (R (R Z2289 u106 106) u107 107) u124 124),(R (R (R Z2289 u106 106) u107 107) u124 124)⟩,Z3458,(R Z4763 u72 72)⟩,⟨⟨(R u60 Z1417 60),Z6456,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u49 Z2527 49),Z7628,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3823,(R Z5101 u127 127)⟩⟩,⟨⟨⟨Z263,(R Z5516 u87 87),Z263,Z263⟩,⟨Z1828,Z6806,Z1828,Z1828⟩,⟨(R Z2865 u64 64),Z7810,(R Z2865 u64 64),(R Z2865 u64 64)⟩,(R Z4187 u127 127)⟩,⟨⟨Z934,(R (R Z5688 u91 91) u106 106),Z934,Z934⟩,⟨(R (R u103 Z2024 103) u111 111),Z6968,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,(R u60 Z3067 60),Z4608⟩,⟨⟨(R Z1173 u7 7),Z6012,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u45 Z2334 45),Z7507,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3577,(R (R Z4817 u72 72) u87 87)⟩,⟨⟨(R u93 Z1495 93),Z6520,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2578 49),Z7667,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3877,Z5125⟩⟩,⟨⟨⟨(R u16 Z370 16),(R (R (R Z5566 u87 87) u106 106) u107 107),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1851,Z6826,Z1851,Z1851⟩,⟨Z2881,Z7840,Z2881,Z2881⟩,(R (R Z4374 u87 87) u91 91)⟩,⟨⟨(R u20 Z1000 20),(R Z5769 u106 106),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u103 Z2062 103),(R Z6991 u64 64),(R u103 Z2062 103),(R u103 Z2062 103)⟩,(R Z3182 u64 64),(R Z4675 u107 107)⟩,⟨⟨(R u29 Z1261 29),Z6184,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2435,Z7544,Z2435,Z2435⟩,Z3656,(R (R Z4844 u72 72) u91 91)⟩,⟨⟨(R u93 Z1533 93),Z6584,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u60 Z2645 60),Z7706,(R u60 Z2645 60),(R u60 Z2645 60)⟩,(R Z3998 u72 72),Z5160⟩⟩,⟨⟨⟨(R u76 (R u75 Z599 75) 76),(R (R Z5597 u91 91) u127 127),(R u76 (R u75 Z599 75) 76),(R u76 (R u75 Z599 75) 76)⟩,⟨Z1868,Z6849,Z1868,Z1868⟩,(R u60 Z2947 60),Z4450⟩,⟨⟨(R u93 Z1077 93),(R (R Z5806 u107 107) u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2210,Z7027,Z2210,Z2210⟩,(R (R Z3311 u124 124) u127 127),(R Z4708 u127 127)⟩,⟨⟨Z1353,Z6388,Z1353,Z1353⟩,⟨(R u113 Z2508 113),Z7576,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3733,(R (R Z4889 u72 72) u107 107)⟩,⟨⟨(R u49 (R u1 Z1675 1) 49),Z6648,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2748,Z7735,Z2748,Z2748⟩,(R Z4042 u72 72),Z5188⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18577 ok18577)
