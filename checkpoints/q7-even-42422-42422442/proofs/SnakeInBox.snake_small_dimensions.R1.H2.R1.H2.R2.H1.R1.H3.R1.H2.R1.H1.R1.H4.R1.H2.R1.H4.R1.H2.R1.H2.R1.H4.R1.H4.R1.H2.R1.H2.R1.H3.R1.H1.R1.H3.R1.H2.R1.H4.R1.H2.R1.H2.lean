import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1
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
private def s32530 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211591) (lf 57349) (lf 57349)) (node (lf 90673421184014633310388236) (lf 963886881576763476) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 16107839692) (lf 9371846808334429126708) (lf 16107839692) (lf 16107839692)) (node (lf 68726792429613) (lf 1130531061630828592) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 109960357789828) (lf 3211639) (lf 109960357789828) (lf 109960357789828)) (node (lf 132503030833321) (lf 9150368779262130241576) (lf 132503030833321) (lf 132503030833321)) (node (lf 1777753) (lf 1144030862041055296) (lf 1777753) (lf 1777753)) (node (lf 132507192074449) (lf 936826796945555464) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 954862087049461892) (lf 963864884029186092) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362592303) (lf 8855220876281263800364) (lf 4362592303) (lf 4362592303)) (node (lf 17114587351) (lf 138546787385422) (lf 17114587351) (lf 17114587351)) (node (lf 140204444672243) (lf 130851414065166) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 10846892702916925472774) (lf 112155286831139) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 119310502125705) (lf 9371756733043346669614) (lf 119310502125705) (lf 119310502125705)) (node (lf 7986798631) (lf 747674506507804684) (lf 7986798631) (lf 7986798631)) (node (lf 1148555360443678942) (lf 118759067680816) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1597587) (lf 3391829) (lf 1597587) (lf 1597587)) (node (lf 1062944631225090188) (lf 1117010363385823267) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 64327403610181) (lf 8855392017465150701620) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104127590573) (lf 1130534361507938372) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5167489035) (lf 3359103) (lf 5167489035) (lf 5167489035)) (node (lf 7852171315) (lf 92364211748904) (lf 7852171315) (lf 7852171315)) (node (lf 119311441764553) (lf 7822338331533634011208) (lf 119311441764553) (lf 119311441764553)) (node (lf 16443662547) (lf 96766150443016) (lf 16443662547) (lf 16443662547))) (node (node (lf 729111) (lf 878300895061114926) (lf 729111) (lf 729111)) (node (lf 97926681115941660810297348) (lf 94563235004460) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 106994141370981130044981282) (lf 9298276022413756923988) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9372063017957968363734) (lf 13959872534) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 22542605918217) (lf 131952334995520) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560262142083443753096) (lf 918829986730311726) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 57731139051561) (lf 1130537656418992142) (lf 57731139051561) (lf 57731139051561)) (node (lf 3375377) (lf 134153572876356) (lf 3375377) (lf 3375377)))) (node (node (node (lf 10000375941) (lf 3514795) (lf 10000375941) (lf 10000375941)) (node (lf 131403519221927) (lf 139648916504672) (lf 131403519221927) (lf 131403519221927)) (node (lf 121510330671253) (lf 9298276004821570879540) (lf 121510330671253) (lf 121510330671253)) (node (lf 69826438291535) (lf 138003206504536) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 5301985295) (lf 92363473551400) (lf 5301985295) (lf 5301985295)) (node (lf 16577355927) (lf 9371846801737359360040) (lf 16577355927) (lf 16577355927)) (node (lf 104576584825608356753915930) (lf 1135019264605536332) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 112434676557187076642734132) (lf 7969660049559096819724) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 303139) (lf 1135014320159031342) (lf 303139) (lf 303139)) (node (lf 98530627489893313900199942) (lf 963864884029276204) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8929278100447367282850) (lf 1144052852273938528) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1121531563521933528) (lf 936845490656772134) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 92919941079177) (lf 1080973874818842696) (lf 92919941079177) (lf 92919941079177)) (node (lf 12249052438445024641036) (lf 9298113871936450363438) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 132506789388457) (lf 9933119508) (lf 132506789388457) (lf 132506789388457)) (node (lf 3162407) (lf 129756868477016) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208302727) (lf 3342701) (lf 11208302727) (lf 11208302727)) (node (lf 3288719401) (lf 1144052852273938499) (lf 3288719401) (lf 3288719401)) (node (lf 103367511432038939215151126) (lf 1080976068271767616) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9372026984762366017710) (lf 1130534363923857512) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 14161191059) (lf 1135014319756378152) (lf 14161191059) (lf 14161191059)) (node (lf 499755) (lf 1116985074618466344) (lf 499755) (lf 499755)) (node (lf 6241820749) (lf 9298276018015710412876) (lf 6241820749) (lf 6241820749)) (node (lf 134705544077493) (lf 9002983962463372509196) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 99517413531813) (lf 963877534721294388) (lf 99517413531813) (lf 99517413531813)) (node (lf 57730333745223) (lf 1144008871808598060) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443613413) (lf 1130500272620437512) (lf 16443613413) (lf 16443613413)) (node (lf 14020088513050675216444) (lf 107763951239216) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 11745468587) (lf 116553870327875) (lf 11745468587) (lf 11745468587)) (node (lf 8117504253868195217548) (lf 900818886352961588) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906726059) (lf 1130511269750145062) (lf 15906726059) (lf 15906726059)) (lf 3359035)))) (node (node (node (node (lf 1106053) (lf 3457353) (lf 1106053) (lf 1106053)) (node (lf 97318390292621) (lf 1080980471888609364) (lf 97318390292621) (lf 97318390292621)) (node (lf 7718215763) (lf 918833286473154612) (lf 7718215763) (lf 7718215763)) (node (lf 132507057873101) (lf 1130537658700693552) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 109962438189188) (lf 3342711) (lf 109962438189188) (lf 109962438189188)) (node (lf 131953275011240) (lf 7379508369780556333096) (lf 131953275011240) (lf 131953275011240)) (node (lf 66526963769431) (lf 1135024762163740736) (lf 66526963769431) (lf 66526963769431)) (node (lf 132507057856689) (lf 78074452492296) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1237139) (lf 1080971124496269356) (lf 1237139) (lf 1237139)) (node (lf 1597507) (lf 810742495222071340) (lf 1597507) (lf 1597507)) (node (lf 1585320401457348696) (lf 1135043453861691470) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 140204444672215) (lf 108861583835156) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 11745435815) (lf 5235015715) (lf 11745435815) (lf 11745435815)) (node (lf 114912455598217) (lf 954858784151830574) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257863) (lf 1130522263121756172) (lf 15638257863) (lf 15638257863)) (node (lf 3318163) (lf 9076870037741356564528) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483101701) (lf 3424599) (lf 2483101701) (lf 2483101701)) (node (lf 61026184060967) (lf 1144031964036055126) (lf 61026184060967) (lf 61026184060967)) (node (lf 102762974726248130400632900) (lf 963869282746941492) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9298240007368016167084) (lf 13154345028) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9887797121270128132100) (lf 3473791) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 7852171301) (lf 1080956277062369320) (lf 7852171301) (lf 7852171301)) (node (lf 119311374647496) (lf 1144024264971239496) (lf 119311374647496) (lf 119311374647496)) (node (lf 2007157) (lf 936857583271591944) (lf 2007157) (lf 2007157))) (node (node (lf 729097) (lf 107214061174830) (lf 729097) (lf 729097)) (node (lf 125908377215173) (lf 1080958476085624876) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876163) (lf 1144031961552781398) (lf 1876163) (lf 1876163)) (node (lf 8121147509) (lf 8707655926492527198244) (lf 8121147509) (lf 8121147509))) (node (node (lf 2751782921) (lf 136352529055808) (lf 2751782921) (lf 2751782921)) (node (lf 5167996939) (lf 9150503890549486485550) (lf 5167996939) (lf 5167996939)) (node (lf 108807751488355205487820840) (lf 1130500273425743892) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3522833) (lf 118760544075846) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221666949) (lf 3228003) (lf 13221666949) (lf 13221666949)) (node (lf 131403384971407) (lf 1117024662070427760) (lf 131403384971407) (lf 131403384971407)) (node (lf 9003002018649834406036) (lf 109956397858880) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 110621361578709332567834702) (lf 138005085552756) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 1006739465) (lf 900827139132686376) (lf 1006739465) (lf 1006739465)) (node (lf 16510238870) (lf 9298077839840896450600) (lf 16510238870) (lf 16510238870)) (node (lf 2056413) (lf 9150539935839179931724) (lf 2056413) (lf 2056413)) (node (lf 139104664576213) (lf 7231916387398939181068) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1368227) (lf 98960341893155) (lf 1368227) (lf 1368227)) (node (lf 127008023060679) (lf 1135001672419491884) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047258181) (lf 137998104748044) (lf 7047258181) (lf 7047258181)) (node (lf 136905708339416) (lf 107763280150566) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 128104447402121) (lf 112163272900684) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912724082885) (lf 9150548926545760272430) (lf 114912724082885) (lf 114912724082885)) (node (lf 136905372803273) (lf 882787994900324374) (lf 136905372803273) (lf 136905372803273)) (node (lf 3375405) (lf 129757942218856) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13355835527) (lf 3285391) (lf 13355835527) (lf 13355835527)) (node (lf 3288703017) (lf 774711499179786280) (lf 3288703017) (lf 3288703017)) (node (lf 122610110881991) (lf 116553870327872) (lf 122610110881991) (lf 122610110881991)) (node (lf 1144045712696983726) (lf 16846258284) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 3556941843) (lf 783720896249823267) (lf 3556941843) (lf 3556941843)) (node (lf 1007679) (lf 9298239969427482083368) (lf 1007679) (lf 1007679)) (node (lf 16980353237) (lf 116554675683406) (lf 16980353237) (lf 16980353237)) (node (lf 9150688575524852891828) (lf 82472901722126) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 125906229469349) (lf 1080962874132160564) (lf 125906229469349) (lf 125906229469349)) (node (lf 48933166948361) (lf 9298276000423524368428) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443547813) (lf 1130512367248523272) (lf 16443547813) (lf 16443547813)) (node (lf 139105000128732) (lf 8707755012281399296048) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 15772016811) (lf 10939531342) (lf 15772016811) (lf 15772016811)) (node (lf 8707854109071898083468) (lf 963869282075672628) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941613) (lf 1130531060959739942) (lf 1941613) (lf 1941613)) (lf 3408193)))) (node (node (node (node (lf 1597573) (lf 3490125) (lf 1597573) (lf 1597573)) (node (lf 130303739125901) (lf 1135023667417153620) (lf 130303739125901) (lf 130303739125901)) (node (lf 16309199059) (lf 9371864822732938641460) (lf 16309199059) (lf 16309199059)) (node (lf 130307900154029) (lf 891820483057057819) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 11476770955) (lf 3219847) (lf 11476770955) (lf 11476770955)) (node (lf 11289920812058490978322) (lf 7896017203845363302440) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 8120901719) (lf 138546787385408) (lf 8120901719) (lf 8120901719)) (node (lf 1085498367919587504) (lf 91268592222216) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14429642887) (lf 1135014320024813612) (lf 14429642887) (lf 14429642887)) (node (lf 680003) (lf 7822230229749414133804) (lf 680003) (lf 680003)) (node (lf 193520556802136) (lf 9150548947436481200212) (lf 193520556802136) (lf 193520556802136)) (node (lf 16712130775) (lf 127553281785876) (lf 16712130775) (lf 16712130775))) (node (node (lf 15503532199) (lf 116553870237760) (lf 15503532199) (lf 15503532199)) (node (lf 128107668971721) (lf 1116988373153087534) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040911015) (lf 16845471756) (lf 16040911015) (lf 16040911015)) (node (lf 3449251) (lf 8560181070686570725444) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630618117) (lf 3440987) (lf 4630618117) (lf 4630618117)) (node (lf 91277957943850287122169894) (lf 131954482479200) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 134704738771155) (lf 9371909858729212428340) (lf 134704738771155) (lf 134704738771155)) (node (lf 9298240007367613317292) (lf 1130522267014070342) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 13758472325) (lf 774711505823563816) (lf 13758472325) (lf 13758472325)) (node (lf 134702322573461) (lf 7527172394363048755240) (lf 134702322573461) (lf 134702322573461)) (node (lf 778333) (lf 9298122893429356281928) (lf 778333) (lf 778333)) (node (lf 68727597867093) (lf 118756383326216) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1220749) (lf 963865983540813870) (lf 1220749) (lf 1220749)) (node (lf 8412670172896167502018) (lf 7527172396562072010796) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892547) (lf 9298276023513268551766) (lf 1892547) (lf 1892547)) (node (lf 8121131113) (lf 108862657576996) (lf 8121131113) (lf 8121131113))) (node (node (lf 57727649128485) (lf 139646432968739) (lf 57727649128485) (lf 57727649128485)) (node (lf 15772246155) (lf 963865983540903982) (lf 15772246155) (lf 15772246155)) (node (lf 108807751488355205353373736) (lf 138002669142036) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3424537) (lf 1062968273274765400) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1543626759) (lf 3178857) (lf 1543626759) (lf 1543626759)) (node (lf 1071953480082866318) (lf 1144046255204073539) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 1761367) (lf 1080973869248479296) (lf 1761367) (lf 1761367)) (node (lf 140203907735787) (lf 2056400) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 149534520999944) (lf 954855485616971816) (lf 149534520999944) (lf 149534520999944)) (node (lf 532533) (lf 1134999473396236328) (lf 532533) (lf 532533)) (node (lf 1728715) (lf 9150548943038434689100) (lf 1728715) (lf 1728715)) (node (lf 139104933028053) (lf 9002803818478277361676) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 29140078370853) (lf 900827139937992756) (lf 29140078370853) (lf 29140078370853)) (node (lf 963880284776317062) (lf 963864884700430380) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7315693605) (lf 138000520839195) (lf 7315693605) (lf 7315693605)) (node (lf 1040507) (lf 13960003622) (lf 1040507) (lf 1040507))) (node (node (lf 792726454291169416) (lf 112156629106755) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 130305886871693) (lf 1116988373153349678) (lf 130305886871693) (lf 130305886871693)) (node (lf 9150666052579048063144) (lf 1130533258909286422) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3522861))) (node (node (node (lf 1122313) (lf 3457393) (lf 1122313) (lf 1122313)) (node (lf 4362477609) (lf 9150359772062875484200) (lf 4362477609) (lf 4362477609)) (node (lf 135804653068487) (lf 136347495546944) (lf 135804653068487) (lf 135804653068487)) (node (lf 62129856913457) (lf 1130538762775740532) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10182981059645083369476) (lf 878300894926897196) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 2056363) (lf 9372080988917983051816) (lf 2056363) (lf 2056363)) (node (lf 2072797) (lf 1144030862041055310) (lf 2072797) (lf 2072797)) (node (lf 69827109511283) (lf 7969786151448175050766) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 125905692565637) (lf 1135006070465912884) (lf 125905692565637) (lf 125905692565637)) (node (lf 12101532535098123534344) (lf 7527082325669036064814) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 7449944167) (lf 1130531058946473992) (lf 7449944167) (lf 7449944167)) (node (lf 14093884496544902529118) (lf 1044949474571255856) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 24741897609229) (lf 136352529055822) (lf 24741897609229) (lf 24741897609229)) (node (lf 12322920488879339946054) (lf 1135006070465888308) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 68726792478797) (lf 1130538757541249062) (lf 68726792478797) (lf 68726792478797)) (lf 3547567)))) (node (node (node (node (lf 1597575) (lf 3457359) (lf 1597575) (lf 1597575)) (node (lf 130303739076749) (lf 117654187327555) (lf 130303739076749) (lf 130303739076749)) (node (lf 8929188018558074372242) (lf 1080962874132250676) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104396091597) (lf 972885279906660420) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 13624500363) (lf 3441021) (lf 13624500363) (lf 13624500363)) (node (lf 1466515) (lf 9297969753449839362088) (lf 1466515) (lf 1466515)) (node (lf 5973385289) (lf 1144046255204073536) (lf 5973385289) (lf 5973385289)) (node (lf 1990771) (lf 7969786148149640167432) (lf 1990771) (lf 1990771))) (node (node (lf 188437) (lf 1144021519279570988) (lf 188437) (lf 188437)) (node (lf 1728707) (lf 9150395803058917769260) (lf 1728707) (lf 1728707)) (node (lf 942183) (lf 1144030862041153620) (lf 942183) (lf 942183)) (node (lf 140204310323415) (lf 7969786155846221561878) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 8486285992611741450374) (lf 117660831105088) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8560262142083443769540) (lf 900815589428756526) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9076870068535266164902) (lf 138002669092878) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178765) (lf 9002983993249698086980) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9463472261) (lf 3408225) (lf 9463472261) (lf 9463472261)) (node (lf 97318524510375) (lf 138549404860512) (lf 97318524510375) (lf 97318524510375)) (node (lf 121510599237781) (lf 1144013269855109172) (lf 121510599237781) (lf 121510599237781)) (node (lf 62129856700463) (lf 1130537660177088582) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1171471) (lf 810740296400142376) (lf 1171471) (lf 1171471)) (node (lf 134152566751380) (lf 900812290893873192) (lf 134152566751380) (lf 134152566751380)) (node (lf 778323) (lf 9372026963314640552008) (lf 778323) (lf 778323)) (node (lf 68727329300533) (lf 134149546344456) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1237135) (lf 1080971124630487086) (lf 1237135) (lf 1237135)) (node (lf 8412670172895966150788) (lf 9150503889449974857772) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925283) (lf 1135039055815114848) (lf 1925283) (lf 1925283)) (node (lf 136905775554793) (lf 130852890460196) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 7046832169) (lf 954873077803057219) (lf 7046832169) (lf 7046832169)) (node (lf 42336231399437) (lf 1144009971320078382) (lf 42336231399437) (lf 42336231399437)) (node (lf 136904835915945) (lf 1130534358286712852) (lf 136904835915945) (lf 136904835915945)) (node (lf 3227941) (lf 15973613678) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4764917767) (lf 3178861) (lf 4764917767) (lf 4764917767)) (node (lf 35737416622125) (lf 1144050655733727352) (lf 35737416622125) (lf 35737416622125)) (node (lf 65426781003799) (lf 112155421147200) (lf 65426781003799) (lf 65426781003799)) (node (lf 140203907735727) (lf 1130537661385048152) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1543675923) (lf 1080971124227833896) (lf 1543675923) (lf 1543675923)) (node (lf 532521) (lf 8855401018067335692328) (lf 532521) (lf 532521)) (node (lf 1810525) (lf 1144026463994642508) (lf 1810525) (lf 1810525)) (node (lf 136905641074869) (lf 108861046964236) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 88255274414894044227608610) (lf 98961281540148) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1646665) (lf 9371909854331165917228) (lf 1646665) (lf 1646665)) (node (lf 15906709733) (lf 1130480481410842632) (lf 15906709733) (lf 15906709733)) (node (lf 2056427) (lf 7305793455477668479024) (lf 2056427) (lf 2056427))) (node (node (lf 1044931881915957384) (lf 1135019269370642508) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 130306155323533) (lf 9298239972726016966702) (lf 130306155323533) (lf 130306155323533)) (node (lf 9150666052578913616040) (lf 1130494776941264932) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3506479))) (node (node (node (lf 4899282953) (lf 3195253) (lf 4899282953) (lf 4899282953)) (node (lf 91882494649641645491191848) (lf 783718698434543656) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 9076798002144061571222) (lf 116554675683392) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1657386792527921200) (lf 7969624018563054534664) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 12147925125) (lf 107213926957100) (lf 12147925125) (lf 12147925125)) (node (lf 8389140541) (lf 783720898397323308) (lf 8389140541) (lf 8389140541)) (node (lf 8523620447) (lf 1135024762163740750) (lf 8523620447) (lf 8523620447)) (node (lf 13798732086666477846630) (lf 972891878251495438) (lf 13798732086666477846630) (lf 13798732086666477846630))) (node (node (lf 8412490009117514285188) (lf 1144021519816441908) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 119311039013063) (lf 810743596881182766) (lf 119311039013063) (lf 119311039013063)) (node (lf 7986864231) (lf 1130538755527983112) (lf 7986864231) (lf 7986864231)) (node (lf 115457101795695841518534718) (lf 8560262124484747264048) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 59926672416781) (lf 139648916504654) (lf 59926672416781) (lf 59926672416781)) (node (lf 100949364644899552838074382) (lf 7896107282434980642868) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 68727060930637) (lf 138002669371440) (lf 68727060930637) (lf 68727060930637)) (lf 3260741))))) (node (node (node (node (node (lf 286725) (lf 3293511) (lf 286725) (lf 286725)) (node (lf 90673421238059478307651596) (lf 116554675683395) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16107839688) (lf 918833285265195060) (lf 16107839688) (lf 16107839688)) (node (lf 68726792233005) (lf 1130533260654116912) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 900812293645844612) (lf 3228023) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 97318457409704) (lf 9297942731852075089960) (lf 97318457409704) (lf 97318457409704)) (node (lf 53332287348821) (lf 117654187327552) (lf 53332287348821) (lf 53332287348821)) (node (lf 132507192074417) (lf 7969633025762309292040) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1237015) (lf 94568939520044) (lf 1237015) (lf 1237015)) (node (lf 8523358271) (lf 9150368781461153497132) (lf 8523358271) (lf 8523358271)) (node (lf 1827031) (lf 139646433230926) (lf 1827031) (lf 1827031)) (node (lf 136905775538391) (lf 7969786154746709934100) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 10847144907794660253730) (lf 112161125400640) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 128106595147913) (lf 900815587818078254) (lf 128106595147913) (lf 128106595147913)) (node (lf 6912794663) (lf 882782497342185484) (lf 6912794663) (lf 6912794663)) (node (lf 3162371) (lf 9076843016143592292400) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7158066364012550996100) (lf 3424597) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1062946280693858444) (lf 1117010363385823299) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 48933972254741) (lf 9150539922645040398388) (lf 48933972254741) (lf 48933972254741)) (node (lf 130307497500845) (lf 1130537660042870852) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 3020005381) (lf 3383707) (lf 3020005381) (lf 3020005381)) (node (lf 64324987412517) (lf 954855485616947240) (lf 64324987412517) (lf 64324987412517)) (node (lf 136903762043093) (lf 9371864833728054919240) (lf 136903762043093) (lf 136903762043093)) (node (lf 16577880275) (lf 7305793433487435923464) (lf 16577880275) (lf 16577880275))) (node (node (lf 172041) (lf 95661806960675) (lf 172041) (lf 172041)) (node (lf 97926681115943859833552900) (lf 954857684640202796) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892581) (lf 9372062998708729348180) (lf 1892581) (lf 1892581)) (node (lf 2039929) (lf 118757322850326) (lf 2039929) (lf 2039929))) (node (node (lf 3288670247) (lf 131948912074816) (lf 3288670247) (lf 3288670247)) (node (lf 1663051) (lf 7822338317239982850094) (lf 1663051) (lf 1663051)) (node (lf 66528037642313) (lf 16845488142) (lf 66528037642313) (lf 66528037642313)) (node (lf 3408145) (lf 972891882009591878) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11074117765) (lf 3539297) (lf 11074117765) (lf 11074117765)) (node (lf 131403519221903) (lf 139646433230915) (lf 131403519221903) (lf 131403519221903)) (node (lf 134704470204565) (lf 9372062981116543303732) (lf 134704470204565) (lf 134704470204565)) (node (lf 69826438291503) (lf 138004280246376) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 11745222795) (lf 107213658521640) (lf 11745222795) (lf 11745222795)) (node (lf 16577257623) (lf 918826688195428392) (lf 16577257623) (lf 16577257623)) (node (lf 1827037) (lf 1144026463994495052) (lf 1827037) (lf 1827037)) (node (lf 139104933028083) (lf 82472767504396) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 319523) (lf 1144009973803499566) (lf 319523) (lf 319523)) (node (lf 98531217785703672605851654) (lf 94564443078700) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876069) (lf 9298276037806919712880) (lf 1876069) (lf 1876069)) (node (lf 136905708437736) (lf 7969786164642314584102) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 128104447402149) (lf 1117002669690388552) (lf 128104447402149) (lf 128104447402149)) (node (lf 12249124496039062568972) (lf 9371900848231422787630) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 136904835899593) (lf 16845537300) (lf 136904835899593) (lf 136904835899593)) (node (lf 3211559) (lf 130856380121176) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355786375) (lf 3162479) (lf 13355786375) (lf 13355786375)) (node (lf 4362477615) (lf 1144052856904466556) (lf 4362477615) (lf 4362477615)) (node (lf 119311441748167) (lf 1117004865827602496) (lf 119311441748167) (lf 119311441748167)) (node (lf 1080995317913796782) (lf 16846225512) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 14161207443) (lf 1144006672784883747) (lf 14161207443) (lf 14161207443)) (node (lf 499739) (lf 1134999473396383784) (lf 499739) (lf 499739)) (node (lf 8389369941) (lf 9372062994310682837068) (lf 8389369941) (lf 8389369941)) (node (lf 9298276040563618513108) (lf 118756651761676) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 95119098552453) (lf 98966986031156) (lf 95119098552453) (lf 95119098552453)) (node (lf 48933166964745) (lf 9150666019036560490540) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906676933) (lf 882780298318929928) (lf 15906676933) (lf 15906676933)) (node (lf 14020088513050138345532) (lf 936857585955946544) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 11611234443) (lf 116561319460942) (lf 11611234443) (lf 11611234443)) (node (lf 8707800064226900869260) (lf 918833285130879028) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040943819) (lf 1130512369261789222) (lf 16040943819) (lf 16040943819)) (lf 3391803)))) (node (node (node (node (lf 1138821) (lf 3375437) (lf 1138821) (lf 1138821)) (node (lf 130304007577771) (lf 1117009263874179139) (lf 130304007577771) (lf 130304007577771)) (node (lf 5704933395) (lf 8855355988668131672116) (lf 5704933395) (lf 5704933395)) (node (lf 132507057873069) (lf 1130538758212337712) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1138699) (lf 3424633) (lf 1138699) (lf 1138699)) (node (lf 1466419) (lf 7527082322370501181480) (lf 1466419) (lf 1466419)) (node (lf 6510288983) (lf 1144031961552699456) (lf 6510288983) (lf 6510288983)) (node (lf 132507057660081) (lf 81372987424776) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14429642899) (lf 1116987273641295907) (lf 14429642899) (lf 14429642899)) (node (lf 565315) (lf 7379508371979579588652) (lf 565315) (lf 565315)) (node (lf 1585320401457348696) (lf 1144050653250650190) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 17114800375) (lf 1071971070456479764) (lf 17114800375) (lf 17114800375))) (node (node (lf 96218610196615) (lf 10939383872) (lf 96218610196615) (lf 96218610196615)) (node (lf 128107668906181) (lf 963865983540789294) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257831) (lf 1130531059214909452) (lf 15638257831) (lf 15638257831)) (node (lf 3326211) (lf 130853695766576) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630585349) (lf 3490135) (lf 4630585349) (lf 4630585349)) (node (lf 61026184060943) (lf 1144031961552699459) (lf 61026184060943) (lf 61026184060943)) (node (lf 102762089264516544363790356) (lf 8855401024664405458996) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8855504637150434525356) (lf 16845930564) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 11610988683) (lf 3506559) (lf 11610988683) (lf 11610988683)) (node (lf 64324987297813) (lf 1116985074618204200) (lf 64324987297813) (lf 64324987297813)) (node (lf 136354006221012) (lf 9150539933640156676168) (lf 136354006221012) (lf 136354006221012)) (node (lf 68727597867123) (lf 108860778528776) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1261056275651919880) (lf 95668451000366) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 117111478853765) (lf 1116987273641459756) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876131) (lf 9150666042126304673878) (lf 1876131) (lf 1876131)) (node (lf 8121147497) (lf 8781442902787499622436) (lf 8121147497) (lf 8121147497))) (node (node (lf 7046766631) (lf 138549404860480) (lf 7046766631) (lf 7046766631)) (node (lf 5302214667) (lf 9298077843139431333934) (lf 5302214667) (lf 5302214667)) (node (lf 108807456308923179341512744) (lf 882786895388696596) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3358995) (lf 129755660517446) (lf 3358995) (lf 3358995)))) (node (node (node (lf 13221798021) (lf 3260771) (lf 13221798021) (lf 13221798021)) (node (lf 131403384938639) (lf 1135039058432458864) (lf 131403384938639) (lf 131403384938639)) (node (lf 9002984002601856041108) (lf 954873077803057216) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 110621361578709332567834670) (lf 138005219770486) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 3288457229) (lf 918826693899681832) (lf 3288457229) (lf 3288457229)) (node (lf 16510140566) (lf 9371864816135868874792) (lf 16510140566) (lf 16510140566)) (node (lf 1827027) (lf 9298113888429124780108) (lf 1827027) (lf 1827027)) (node (lf 139104664576181) (lf 936845488911941644) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1400995) (lf 98960543318068) (lf 1400995) (lf 1400995)) (node (lf 127007083520135) (lf 1144008871808450604) (lf 127007083520135) (lf 127007083520135)) (node (lf 7047258149) (lf 137998641618964) (lf 7047258149) (lf 7047258149)) (node (lf 136905574121688) (lf 936857585284857894) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 97318121808009) (lf 954875276826345539) (lf 97318121808009) (lf 97318121808009)) (node (lf 130306155323595) (lf 9298122879135705120814) (lf 130306155323595) (lf 130306155323595)) (node (lf 136905372803241) (lf 1130511268676403222) (lf 136905372803241) (lf 136905372803241)) (node (lf 3391789) (lf 134156257230956) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11208417415) (lf 3309935) (lf 11208417415) (lf 11208417415)) (node (lf 4362477613) (lf 7379472340983537303592) (lf 4362477613) (lf 4362477613)) (node (lf 135804250415303) (lf 117653516173376) (lf 135804250415303) (lf 135804250415303)) (node (lf 1974385) (lf 1130537662861443182) (lf 1974385) (lf 1974385))) (node (node (lf 5704425491) (lf 783720904101576748) (lf 5704425491) (lf 5704425491)) (node (lf 94905178124558540946620442) (lf 9372026945722454507560) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810645) (lf 1080980466318344270) (lf 1810645) (lf 1810645)) (node (lf 9298262528114529304756) (lf 6494001589552452780046) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 125905424130181) (lf 1080971125033140276) (lf 125905424130181) (lf 125905424130181)) (node (lf 57729259970569) (lf 9372062976718496792620) (lf 57729259970569) (lf 57729259970569)) (node (lf 15369543845) (lf 138002669043720) (lf 15369543845) (lf 15369543845)) (node (lf 139105000063196) (lf 9002902917461288992816) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 15771984011) (lf 131952334995534) (lf 15771984011) (lf 15771984011)) (node (lf 61028197556295) (lf 98962489475124) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727060930667) (lf 1130533259983028262) (lf 68727060930667) (lf 68727060930667)) (lf 3473729)))) (node (node (node (node (lf 1138823) (lf 3539277) (lf 1138823) (lf 1138823)) (node (lf 97318390243469) (lf 1144030864524427348) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916691) (lf 954862082686828596) (lf 14295916691) (lf 14295916691)) (node (lf 139104396091621) (lf 1130512371275055172) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13624254603) (lf 3375485) (lf 13624254603) (lf 13624254603)) (node (lf 1482931) (lf 810740298346299432) (lf 1482931) (lf 1482931)) (node (lf 53332287332425) (lf 139646433230912) (lf 53332287332425) (lf 53332287332425)) (node (lf 8892402629997261095088) (lf 7231916385199915925512) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1761431) (lf 1144008871808172067) (lf 1761431) (lf 1761431)) (node (lf 1614019) (lf 7896017206044386557996) (lf 1614019) (lf 1614019)) (node (lf 843877) (lf 9298122900026426048596) (lf 843877) (lf 843877)) (node (lf 140204310421719) (lf 129752305074196) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 11745419399) (lf 116561319460928) (lf 11745419399) (lf 11745419399)) (node (lf 119311039013001) (lf 1135002771931004974) (lf 119311039013001) (lf 119311039013001)) (node (lf 16577781959) (lf 1130494775464869902) (lf 16577781959) (lf 16577781959)) (node (lf 3482023) (lf 108864805060676) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483200005) (lf 3473755) (lf 2483200005) (lf 2483200005)) (node (lf 91277957880799342247591950) (lf 136347495694371) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 119311307530389) (lf 1080962874132398132) (lf 119311307530389) (lf 119311307530389)) (node (lf 1957999) (lf 1130531063107223622) (lf 1957999) (lf 1957999))) (node (node (lf 112711552835717) (lf 878296496611885096) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702322458773) (lf 900812289685913640) (lf 134702322458773) (lf 134702322458773)) (node (lf 761939) (lf 1080973869248675912) (lf 761939) (lf 761939)) (node (lf 68727597867061) (lf 127552476479496) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1810581) (lf 95668451147822) (lf 1810581) (lf 1810581)) (node (lf 7822338331541218279556) (lf 918828887218683948) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892515) (lf 9372062999808240975958) (lf 1892515) (lf 1892515)) (node (lf 8121131097) (lf 13959987236) (lf 8121131097) (lf 8121131097))) (node (node (lf 2751766537) (lf 139648916504640) (lf 2751766537) (lf 2751766537)) (node (lf 1053954476615417994) (lf 95663954706478) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 136905372803303) (lf 972858889278283796) (lf 136905372803303) (lf 136905372803303)) (node (lf 3522841) (lf 14497218648) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2617368583) (lf 3211625) (lf 2617368583) (lf 2617368583)) (node (lf 1071953480082833550) (lf 1144046259834699888) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 65426915254343) (lf 1117002666804314176) (lf 65426915254343) (lf 65426915254343)) (node (lf 132507192090799) (lf 1130531064315183192) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 149536802717708) (lf 92369916264488) (lf 149536802717708) (lf 149536802717708)) (node (lf 8120705077) (lf 8855392010868080934952) (lf 8120705077) (lf 8120705077)) (node (lf 2056403) (lf 9298122895628379537484) (lf 2056403) (lf 2056403)) (node (lf 139104933028021) (lf 96766418878476) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 24741763391493) (lf 918833285130780707) (lf 24741763391493) (lf 24741763391493)) (node (lf 1035937878814244998) (lf 8855401020266358947884) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7852564549) (lf 138003205521435) (lf 7852564549) (lf 7852564549)) (node (lf 2072827) (lf 118758396592166) (lf 2072827) (lf 2072827))) (node (node (lf 1044931881915957412) (lf 112163273048140) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 121510062301381) (lf 1135002771931267118) (lf 121510062301381) (lf 121510062301381)) (node (lf 8855486620552901755048) (lf 1130534358420930582) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3359023))) (node (node (node (lf 73735) (lf 3482023) (lf 73735) (lf 73735)) (node (lf 62126769446953) (lf 9297933724652820332584) (lf 62126769446953) (lf 62126769446953)) (node (lf 135804116066455) (lf 138546787237952) (lf 135804116066455) (lf 135804116066455)) (node (lf 62129722695729) (lf 16846323828) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12147925139) (lf 94562295316515) (lf 12147925139) (lf 12147925139)) (node (lf 16778674346) (lf 6641611587432091074604) (lf 16778674346) (lf 16778674346)) (node (lf 1826911) (lf 117654187327566) (lf 1826911) (lf 1826911)) (node (lf 69827109511255) (lf 8560081961807954444302) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 125906229436549) (lf 1135014320561684532) (lf 125906229436549) (lf 125906229436549)) (node (lf 114912455614661) (lf 810743595673223214) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986815079) (lf 1130533257969762312) (lf 7986815079) (lf 7986815079)) (node (lf 14093884496544902529086) (lf 1071971072335527984) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 59926403964941) (lf 138549404860494) (lf 59926403964941) (lf 59926403964941)) (node (lf 12322848423038629232654) (lf 1144013269854847028) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 68726792478765) (lf 16845684774) (lf 68726792478765) (lf 68726792478765)) (lf 3178821)))) (node (node (node (node (lf 1204363) (lf 3490127) (lf 1204363) (lf 1204363)) (node (lf 792728653582860428) (lf 1080981565829988387) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1744981) (lf 1116991671688085556) (lf 1744981) (lf 1744981)) (node (lf 139104396091565) (lf 1130522266879852612) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 909820592747806859) (lf 3473789) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 1990835) (lf 9371756729744811786280) (lf 1990835) (lf 1990835)) (node (lf 8120901717) (lf 1135043453861691456) (lf 8120901717) (lf 8120901717)) (node (lf 7986913395) (lf 8560081958509419560968) (lf 7986913395) (lf 7986913395))) (node (node (lf 5972877333) (lf 810743593928343587) (lf 5972877333) (lf 5972877333)) (node (lf 1613893) (lf 9297969755648862617644) (lf 1613893) (lf 1613893)) (node (lf 843843) (lf 9150666041026793046100) (lf 843843) (lf 843843)) (node (lf 17114783975) (lf 96767089967126) (lf 17114783975) (lf 17114783975))) (node (node (lf 1384489) (lf 10939531328) (lf 1384489) (lf 1384489)) (node (lf 7969930299079227113608) (lf 8855337970971087274030) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1908841) (lf 1130522263255973902) (lf 1908841) (lf 1908841)) (node (lf 3195149) (lf 118760409858116) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10000343173) (lf 3440993) (lf 10000343173) (lf 10000343173)) (node (lf 97318524510351) (lf 138546787385411) (lf 97318524510351) (lf 97318524510351)) (node (lf 134704738771141) (lf 9150666023434607001652) (lf 134704738771141) (lf 134704738771141)) (node (lf 69826438324303) (lf 1130538759688732742) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 5301723147) (lf 878300894658461736) (lf 5301723147) (lf 5301723147)) (node (lf 1098977826827436180) (lf 8855337967672552390696) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 778315) (lf 954875276826361932) (lf 778315) (lf 778315)) (node (lf 68727329169461) (lf 936826797213990924) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1826967) (lf 1116988376039227438) (lf 1826967) (lf 1826967)) (node (lf 1630279) (lf 9298077842039919706156) (lf 1630279) (lf 1630279)) (node (lf 1990851) (lf 1144046255204073568) (lf 1990851) (lf 1990851)) (node (lf 136905775554777) (lf 134151425392676) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 57727649128457) (lf 954873085252239432) (lf 57727649128457) (lf 57727649128457)) (node (lf 59929625468997) (lf 954858784957300782) (lf 59929625468997) (lf 59929625468997)) (node (lf 128108608430249) (lf 1130537656821645332) (lf 128108608430249) (lf 128108608430249)) (node (lf 3260709) (lf 16376266868) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4765048839) (lf 3195245) (lf 4765048839) (lf 4765048839)) (node (lf 3288719405) (lf 1144050653250650179) (lf 3288719405) (lf 3288719405)) (node (lf 65426780905495) (lf 954875276826345536) (lf 65426780905495) (lf 65426780905495)) (node (lf 140203773485231) (lf 1130538760896692312) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 82814444134824463330082835) (lf 1116985074618228776) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 991297) (lf 9150548923247225389096) (lf 991297) (lf 991297)) (node (lf 6510321749) (lf 9150666036628746534988) (lf 6510321749) (lf 6510321749)) (node (lf 139104664461525) (lf 972891878117277708) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 88255274378863047984037892) (lf 954862082686738484) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933166964805) (lf 1080958476085887020) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443580645) (lf 1130484879457419272) (lf 16443580645) (lf 16443580645)) (node (lf 2072701) (lf 936856486444302384) (lf 2072701) (lf 2072701))) (node (node (lf 1044931881915941000) (lf 1144026466477916236) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 130306960629957) (lf 9298276001523035996206) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449976939) (lf 1130531060825522212) (lf 7449976939) (lf 7449976939)) (lf 3522863))) (node (node (node (lf 110512261111943) (lf 3277173) (lf 110512261111943) (lf 110512261111943)) (node (lf 97318524526761) (lf 7379481348182792060968) (lf 97318524526761) (lf 97318524526761)) (node (lf 9076770979996205891734) (lf 1080980466318344256) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 132507192107241) (lf 76974940848136) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14295408773) (lf 918841537910636588) (lf 14295408773) (lf 14295408773)) (node (lf 4094074925) (lf 7822203208151649861676) (lf 4094074925) (lf 4094074925)) (node (lf 6376054863) (lf 1144031961552699470) (lf 6376054863) (lf 6376054863)) (node (lf 13798732086666477846614) (lf 13959806990) (lf 13798732086666477846614) (lf 13798732086666477846614))) (node (node (lf 8412526037914533249156) (lf 109962102112320) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 128107132035271) (lf 8855247898978539700270) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449927751) (lf 16845438984) (lf 7449927751) (lf 7449927751)) (node (lf 140204511772910) (lf 8707836077074692112432) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 59926403915789) (lf 139646433083459) (lf 59926403915789) (lf 59926403915789)) (node (lf 132505178579145) (lf 900818887963639860) (lf 132505178579145) (lf 132505178579145)) (node (lf 68727060930605) (lf 972874282441244699) (lf 68727060930605) (lf 68727060930605)) (lf 3293509))))) (node (node (node (node (node (lf 548871) (lf 3342663) (lf 548871) (lf 548871)) (node (lf 90673421238059478307602444) (lf 116561319559252) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1728595) (lf 7822338320538517733428) (lf 1728595) (lf 1728595)) (node (lf 110016382146554406048989228) (lf 1071953475719790619) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 900812293645844612) (lf 3252619) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 131953275027628) (lf 9371729708147047514152) (lf 131953275027628) (lf 131953275027628)) (node (lf 48934106603593) (lf 1080981565829988416) (lf 48934106603593) (lf 48934106603593)) (node (lf 132507191877809) (lf 8559928836122088685576) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5838659603) (lf 107213927219244) (lf 5838659603) (lf 5838659603)) (node (lf 8523341871) (lf 9297942734051098345516) (lf 8523341871) (lf 8523341871)) (node (lf 2089183) (lf 1135039055815114830) (lf 2089183) (lf 2089183)) (node (lf 16712130803) (lf 96766955749396) (lf 16712130803) (lf 16712130803))) (node (node (lf 88859811084653856798556166) (lf 112155286855744) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 119311039013061) (lf 918829986595995694) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040927463) (lf 1130512367516958732) (lf 16040927463) (lf 16040927463)) (node (lf 3187075) (lf 127555160834096) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1089541) (lf 3539285) (lf 1089541) (lf 1089541)) (node (lf 1433647) (lf 1117010368419266646) (lf 1433647) (lf 1433647)) (node (lf 51132995510293) (lf 9298113875234985246772) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104127393965) (lf 1130538759554515012) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5167489029) (lf 3408255) (lf 5167489029) (lf 5167489029)) (node (lf 64324987412501) (lf 963862685005905960) (lf 64324987412501) (lf 64324987412501)) (node (lf 136903762043081) (lf 963880277192065096) (lf 136903762043081) (lf 136903762043081)) (node (lf 16577880243) (lf 8560172030501967134728) (lf 16577880243) (lf 16577880243))) (node (node (lf 5972860937) (lf 95668450885678) (lf 5972860937) (lf 5972860937)) (node (lf 117111747322053) (lf 963864884029161516) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925349) (lf 9372081013107238862932) (lf 1925349) (lf 1925349)) (node (lf 66528440393833) (lf 91270471270436) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 26940786663433) (lf 131954482479168) (lf 26940786663433) (lf 26940786663433)) (node (lf 5302231115) (lf 7896125293534955274286) (lf 5302231115) (lf 5302231115)) (node (lf 66528037642281) (lf 1130485979774369812) (lf 66528037642281) (lf 66528037642281)) (node (lf 3457297) (lf 13960265798) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221601413) (lf 3162467) (lf 13221601413) (lf 13221601413)) (node (lf 96218744414351) (lf 139651063988320) (lf 96218744414351) (lf 96218744414351)) (node (lf 9003002018649834406084) (lf 9372080995515052818484) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 61029808201775) (lf 138004548681836) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 11745222791) (lf 900812289282998307) (lf 11745222791) (lf 11745222791)) (node (lf 11946737814) (lf 918826689403387944) (lf 11946737814) (lf 11946737814)) (node (lf 1810643) (lf 7896161338824648720460) (lf 1810643) (lf 1810643)) (node (lf 136905641320661) (lf 90169349013516) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 417827) (lf 1144009971319988270) (lf 417827) (lf 417827)) (node (lf 98531217821732469624815622) (lf 1080958476085739564) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315726437) (lf 9372081028500401651824) (lf 7315726437) (lf 7315726437)) (node (lf 136905708437720) (lf 8560081975002093977638) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 97318121824393) (lf 1135017070347386952) (lf 97318121824393) (lf 97318121824393)) (node (lf 12249124504285601153036) (lf 963865984212058158) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 136904835899561) (lf 1130494776001740822) (lf 136904835899561) (lf 136904835899561)) (node (lf 3309863) (lf 134154915053656) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10134610055) (lf 3211631) (lf 10134610055) (lf 10134610055)) (node (lf 62126769446959) (lf 6420241649148895789096) (lf 62126769446959) (lf 62126769446959)) (node (lf 135804250415315) (lf 1135019264605519936) (lf 135804250415315) (lf 135804250415315)) (node (lf 1144046262788374702) (lf 1130534364192292972) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 945853788350218387) (lf 1144006675268616232) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 516139) (lf 1144006672785342504) (lf 516139) (lf 516139)) (node (lf 8389369933) (lf 9372081008709192351820) (lf 8389369933) (lf 8389369933)) (node (lf 9298276040563618513076) (lf 129751768203276) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 125905692598437) (lf 98962489499700) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729259986953) (lf 9298239971626505338924) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676901) (lf 1130511267736879112) (lf 15906676901) (lf 15906676901)) (node (lf 114852565098911132447113276) (lf 7969885249331675054128) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 15772000427) (lf 117653516173379) (lf 15772000427) (lf 15772000427)) (node (lf 8707854109071898132620) (lf 98961281515572) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040943787) (lf 138002669289510) (lf 16040943787) (lf 16040943787)) (lf 3350935)))) (node (node (node (node (lf 1204357) (lf 3391821) (lf 1204357) (lf 1204357)) (node (lf 95119232770189) (lf 1117009268907638868) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839151123) (lf 9150503893848021368884) (lf 5839151123) (lf 5839151123)) (node (lf 139104127639757) (lf 11811553307) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1006739467) (lf 3449251) (lf 1006739467) (lf 1006739467)) (node (lf 3557187603) (lf 810740297138339880) (lf 3557187603) (lf 3557187603)) (node (lf 66526426882121) (lf 131948912312384) (lf 66526426882121) (lf 66526426882121)) (node (lf 132506789224625) (lf 82472499068936) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14429642899) (lf 1116999921515298860) (lf 14429642899) (lf 14429642899)) (node (lf 581699) (lf 7527082324569524437036) (lf 581699) (lf 581699)) (node (lf 193520556818524) (lf 1144052852273938510) (lf 193520556818524) (lf 193520556818524)) (node (lf 136905775440087) (lf 13959856148) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 127005338443943) (lf 5235040320) (lf 127005338443943) (lf 127005338443943)) (node (lf 119310502109321) (lf 95663954591790) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577847527) (lf 1130533258238197772) (lf 16577847527) (lf 16577847527)) (node (lf 3350935) (lf 134152230699056) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409392645) (lf 3359067) (lf 1409392645) (lf 1409392645)) (node (lf 61026049777679) (lf 1144031966183538774) (lf 61026049777679) (lf 61026049777679)) (node (lf 102762974726248130400632852) (lf 9150548929844295155764) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9298240007368015970476) (lf 138002669551686) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 13758472331) (lf 13086752803) (lf 13758472331) (lf 13758472331)) (node (lf 99517816152213) (lf 1134999473396121640) (lf 99517816152213) (lf 99517816152213)) (node (lf 136354006221000) (lf 8855401035659521736776) (lf 136354006221000) (lf 136354006221000)) (node (lf 68727329415253) (lf 972891877848842248) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 221203) (lf 107214061289518) (lf 221203) (lf 221203)) (node (lf 125908377247941) (lf 1135001672419377196) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925351) (lf 9298239994716249522262) (lf 1925351) (lf 1925351)) (node (lf 8121147481) (lf 96768029491236) (lf 8121147481) (lf 8121147481))) (node (node (lf 57727112241161) (lf 138546787147840) (lf 57727112241161) (lf 57727112241161)) (node (lf 15772262603) (lf 9371864819434403758126) (lf 15772262603) (lf 15772262603)) (node (lf 108807751456828358694338600) (lf 1130511268542185492) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3391763) (lf 134153707094086) (lf 3391763) (lf 3391763)))) (node (node (node (lf 2617319431) (lf 3309923) (lf 2617319431) (lf 2617319431)) (node (lf 792729753094504590) (lf 1135039060579942512) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 9003002017000365523092) (lf 963880277192015936) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 110620845065368920025317422) (lf 1703963) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 3288457225) (lf 918841537642201128) (lf 3288457225) (lf 3288457225)) (node (lf 135251876954262) (lf 92365419823144) (lf 135251876954262) (lf 135251876954262)) (node (lf 1827019) (lf 9371900864724097204300) (lf 1827019) (lf 1827019)) (node (lf 134706483601589) (lf 7969786150348663422988) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1466531) (lf 107214463828020) (lf 1466531) (lf 1466531)) (node (lf 127008023044231) (lf 7896161321232462676012) (lf 127008023044231) (lf 127008023044231)) (node (lf 7852630117) (lf 137998775836694) (lf 7852630117) (lf 7852630117)) (node (lf 2056315) (lf 108862791794726) (lf 2056315) (lf 2056315))) (node (node (lf 128104447385737) (lf 954875284275494988) (lf 128104447385737) (lf 128104447385737)) (node (lf 130305886871749) (lf 9371909855430677545006) (lf 130305886871749) (lf 130305886871749)) (node (lf 132506789159081) (lf 1130522263792844822) (lf 132506789159081) (lf 132506789159081)) (node (lf 3457325) (lf 135255768875116) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13355901063) (lf 3375473) (lf 13355901063) (lf 13355901063)) (node (lf 62126769446957) (lf 7895981175048344272936) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311441649815) (lf 6443089984) (lf 119311441649815) (lf 119311441649815)) (node (lf 62129856946281) (lf 1130538762373087342) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5704425477) (lf 878297596391964716) (lf 5704425477) (lf 5704425477)) (node (lf 1466539) (lf 9298275998224501112872) (lf 1466539) (lf 1466539)) (node (lf 16980353229) (lf 1117009263874179150) (lf 16980353229) (lf 16980353229)) (node (lf 9298276040562678857908) (lf 8560036925811680657422) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 99517413499013) (lf 1116991671687995444) (lf 99517413499013) (lf 99517413499013)) (node (lf 57730333745161) (lf 9372080991117006307372) (lf 57730333745161) (lf 57730333745161)) (node (lf 9003074085041038983332) (lf 972852292208517128) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 1139548161054703836) (lf 108863462883376) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 8633859947400709554314) (lf 131954482479182) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 43435743043599) (lf 1080962874132135988) (lf 43435743043599) (lf 43435743043599)) (node (lf 62129722712141) (lf 1130534359494672422) (lf 62129722712141) (lf 62129722712141)) (lf 3506497)))) (node (node (node (node (lf 1204359) (lf 3359055) (lf 1204359) (lf 1204359)) (node (lf 130304007577765) (lf 1144030862041055299) (lf 130304007577765) (lf 130304007577765)) (node (lf 16309215443) (lf 963869282075787316) (lf 16309215443) (lf 16309215443)) (node (lf 132507057823949) (lf 138002669535300) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 11476787339) (lf 3391869) (lf 11476787339) (lf 11476787339)) (node (lf 12148170899) (lf 8855247895680004816936) (lf 12148170899) (lf 12148170899)) (node (lf 66526963769429) (lf 1117024657037197376) (lf 66526963769429) (lf 66526963769429)) (node (lf 1085498367919390896) (lf 7305703361494888349704) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14429642887) (lf 1144008874291871788) (lf 14429642887) (lf 14429642887)) (node (lf 1630403) (lf 810742497369554988) (lf 1630403) (lf 1630403)) (node (lf 942181) (lf 9371909876321398472788) (lf 942181) (lf 942181)) (node (lf 17114783987) (lf 134150351650836) (lf 17114783987) (lf 17114783987))) (node (node (lf 15503581351) (lf 117653516058659) (lf 15503581351) (lf 15503581351)) (node (lf 128107132035209) (lf 1144009971319963694) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577781927) (lf 1130511268139532302) (lf 16577781927) (lf 16577781927)) (node (lf 3514795) (lf 13960249412) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630683653) (lf 3318163) (lf 4630683653) (lf 4630683653)) (node (lf 91277957943850287122169870) (lf 136347495694403) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 117112149942421) (lf 1116991671688233012) (lf 117112149942421) (lf 117112149942421)) (node (lf 69826572574799) (lf 1130533262130511942) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 13758734477) (lf 783718705078321192) (lf 13758734477) (lf 13758734477)) (node (lf 99517749035156) (lf 7822320299542938452008) (lf 99517749035156) (lf 99517749035156)) (node (lf 761931) (lf 1144024264971386952) (lf 761931) (lf 761931)) (node (lf 66528305913909) (lf 129751499767816) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1810573) (lf 107214061436974) (lf 1810573) (lf 1810573)) (node (lf 8412634141899923931268) (lf 7896125292435443646508) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990891) (lf 9372081014206750490710) (lf 1990891) (lf 1990891)) (node (lf 8121032793) (lf 118758262374436) (lf 8121032793) (lf 8121032793))) (node (node (lf 7046766629) (lf 139646432993344) (lf 7046766629) (lf 7046766629)) (node (lf 1679437) (lf 1116988373153202222) (lf 1679437) (lf 1679437)) (node (lf 132506789404873) (lf 1130522263658627092) (lf 132506789404873) (lf 132506789404873)) (node (lf 3178789) (lf 15570960488) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4764852231) (lf 3228009) (lf 4764852231) (lf 4764852231)) (node (lf 1071952929991475342) (lf 1135043453861691459) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 48934106488855) (lf 1135017065582231616) (lf 48934106488855) (lf 48934106488855)) (node (lf 140203907735783) (lf 1130533263338471512) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 149536802717704) (lf 107213658783784) (lf 149536802717704) (lf 149536802717704)) (node (lf 434217) (lf 9150539916047970631720) (lf 434217) (lf 434217)) (node (lf 2056395) (lf 9371909871923351961676) (lf 2056395) (lf 2056395)) (node (lf 136905641205973) (lf 7969876222341210996748) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 55528894341157) (lf 918833285130903604) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486466154191170060422) (lf 9150548925446248644652) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852564517) (lf 138005084799003) (lf 7852564517) (lf 7852564517)) (node (lf 2089211) (lf 127554489745446) (lf 2089211) (lf 2089211))) (node (node (lf 8560081976655523119240) (lf 1080976073842098252) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 130306155323589) (lf 1144009971320225838) (lf 130306155323589) (lf 130306155323589)) (node (lf 9150634525732254580904) (lf 1130537656955863062) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3408175))) (node (node (node (lf 335881) (lf 3506545) (lf 335881) (lf 335881)) (node (lf 7583703081) (lf 9371720700947792756776) (lf 7583703081) (lf 7583703081)) (node (lf 9076798002144061571270) (lf 139646433083456) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1657386792662171696) (lf 16846340214) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 14295408787) (lf 94568939257900) (lf 14295408787) (lf 14295408787)) (node (lf 4362575925) (lf 783720897457799212) (lf 4362575925) (lf 4362575925)) (node (lf 6510338135) (lf 1080981565829988430) (lf 6510338135) (lf 6510338135)) (node (lf 69826975260759) (lf 8781442890692871716878) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 6641602578041397330052) (lf 1144013272338382900) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 119310502125765) (lf 7822230230848925761582) (lf 119310502125765) (lf 119310502125765)) (node (lf 7047274567) (lf 1130534357481406472) (lf 7047274567) (lf 7047274567)) (node (lf 14093884496544902398014) (lf 1098992670099800112) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 26941055082509) (lf 138546787237955) (lf 26941055082509) (lf 26941055082509)) (node (lf 12322920488879339945998) (lf 7527172400960118521908) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 62129722662989) (lf 1130511270421233712) (lf 62129722662989) (lf 62129722662989)) (lf 3195205)))) (node (node (node (node (lf 1335435) (lf 3539279) (lf 1335435) (lf 1335435)) (node (lf 1062946280693907620) (lf 1080981565829988419) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 64327135158341) (lf 1135006070466002996) (lf 64327135158341) (lf 64327135158341)) (node (lf 132507057627309) (lf 1130531062973005892) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1155085) (lf 3506557) (lf 1155085) (lf 1155085)) (node (lf 16308920467) (lf 900812289283194920) (lf 16308920467) (lf 16308920467)) (node (lf 6510288969) (lf 1144050653250650176) (lf 6510288969) (lf 6510288969)) (node (lf 7986896979) (lf 8707655911099364409352) (lf 7986896979) (lf 7986896979))) (node (node (lf 188425) (lf 810743601377476654) (lf 188425) (lf 188425)) (node (lf 97926090784102505085681668) (lf 9371756731943835041836) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 876611) (lf 9298239993616737894484) (lf 876611) (lf 876611)) (node (lf 17114783959) (lf 107762206408726) (lf 17114783959) (lf 17114783959))) (node (node (lf 26940786663461) (lf 6442999872) (lf 26940786663461) (lf 26940786663461)) (node (lf 8560226109437932765320) (lf 9298059828740921819182) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 62129454227529) (lf 1130531059349127182) (lf 62129454227529) (lf 62129454227529)) (node (lf 3244301) (lf 129755526299716) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074084997) (lf 3473761) (lf 11074084997) (lf 11074084997)) (node (lf 131403519221931) (lf 138551552344160) (lf 131403519221931) (lf 131403519221931)) (node (lf 119311307415701) (lf 9298239976024551850036) (lf 119311307415701) (lf 119311307415701)) (node (lf 69826438324271) (lf 16845946950) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 3154239495) (lf 92363272028195) (lf 3154239495) (lf 3154239495)) (node (lf 134152566636692) (lf 9150485872852442087464) (lf 134152566636692) (lf 134152566636692)) (node (lf 680011) (lf 963882476215320652) (lf 680011) (lf 680011)) (node (lf 112434676557187077582258228) (lf 7969633027961332547596) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1826959) (lf 1116999921649516590) (lf 1826959) (lf 1826959)) (node (lf 47834058006599) (lf 9371864818334892130348) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990819) (lf 1135043453861691488) (lf 1990819) (lf 1990819)) (node (lf 136905775456473) (lf 135250937036836) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 7046766601) (lf 963880277192015939) (lf 7046766601) (lf 7046766601)) (node (lf 59928551661581) (lf 8855392014166615818286) (lf 59928551661581) (lf 59928551661581)) (node (lf 136905372803301) (lf 1130538756333289492) (lf 136905372803301) (lf 136905372803301)) (node (lf 3309861) (lf 16510484598) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9597689991) (lf 3244397) (lf 9597689991) (lf 9597689991)) (node (lf 62125695688749) (lf 1144050657881211000) (lf 62125695688749) (lf 62125695688749)) (node (lf 103367511432038939215151174) (lf 963882476215304256) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140203773452463) (lf 16846094424) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10134659219) (lf 1116999921246863400) (lf 10134659219) (lf 10134659219)) (node (lf 991273) (lf 9298122875837170237480) (lf 991273) (lf 991273)) (node (lf 6510321741) (lf 9298239989218691383372) (lf 6510321741) (lf 6510321741)) (node (lf 139104664461493) (lf 1071971069919608844) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 88255274414891845003001860) (lf 954870335466537012) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57729259987013) (lf 1116987273641721900) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241477) (lf 1130485978969063432) (lf 15638241477) (lf 15638241477)) (node (lf 14020088513050675347548) (lf 8560172052492199690288) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1400875) (lf 1144026463994478659) (lf 1400875) (lf 1400875)) (node (lf 130305886822541) (lf 9372062977818008420398) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040960235) (lf 16845668388) (lf 16040960235) (lf 16040960235)) (lf 3326257))) (node (node (node (lf 110512261111941) (lf 3309941) (lf 110512261111941) (lf 110512261111941)) (node (lf 132503030849709) (lf 7895990182247599030312) (lf 132503030849709) (lf 132503030849709)) (node (lf 9076798002144061472918) (lf 1117009263874179136) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 132507192107217) (lf 6124958618387998687240) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14295670933) (lf 107213927071788) (lf 14295670933) (lf 14295670933)) (node (lf 8389107765) (lf 7895990184446622285868) (lf 8389107765) (lf 8389107765)) (node (lf 8523604055) (lf 131948912312398) (lf 8523604055) (lf 8523604055)) (node (lf 13798705064518622167126) (lf 118756785979406) (lf 13798705064518622167126) (lf 13798705064518622167126))) (node (node (lf 8412526040113556504708) (lf 109955995164736) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114912455614601) (lf 9150395804158429397038) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449927719) (lf 666609712476880908) (lf 7449927719) (lf 7449927719)) (node (lf 140204511772894) (lf 9002983982254581809200) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 90671650296583557193433100) (lf 139651063988302) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14027423944) (lf 8855337974269622157364) (lf 14027423944) (lf 14027423944)) (node (lf 62129722466349) (lf 972874284790382640) (lf 62129722466349) (lf 62129722466349)) (lf 3342661))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3424585) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318390292645) (lf 1080980466318344259) (lf 97318390292645) (lf 97318390292645)) (node (lf 5839167571) (lf 7896125296833490157620) (lf 5839167571) (lf 5839167571)) (node (lf 139104396091627) (lf 1130534360165761072) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 109962438189190) (lf 3277175) (lf 109962438189190) (lf 109962438189190)) (node (lf 131953275027624) (lf 810740296198815784) (lf 131953275027624) (lf 131953275027624)) (node (lf 5973401685) (lf 1117010363385823296) (lf 5973401685) (lf 5973401685)) (node (lf 132507057856721) (lf 8781289765007005958152) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5838659591) (lf 1080958479508570156) (lf 5838659591) (lf 5838659591)) (node (lf 1441187619047702576) (lf 9371729710346070769708) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1585320401457348696) (lf 1144046255204073550) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 140204444672231) (lf 107762072190996) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 10847144904496058220550) (lf 112163272884288) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 128107132035269) (lf 95662746632238) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577798375) (lf 972854491231772684) (lf 16577798375) (lf 16577798375)) (node (lf 3293443) (lf 129754184122416) (lf 3293443) (lf 3293443)))) (node (node (node (lf 872488965) (lf 3359063) (lf 872488965) (lf 872488965)) (node (lf 26941189316623) (lf 1135024762163740739) (lf 26941189316623) (lf 26941189316623)) (node (lf 64327135043605) (lf 9371900851529957670964) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298240007368016167116) (lf 13153894427) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5167751181) (lf 3441023) (lf 5167751181) (lf 5167751181)) (node (lf 3557072917) (lf 92365419708456) (lf 3557072917) (lf 3557072917)) (node (lf 136903762026697) (lf 1080973869248528456) (lf 136903762026697) (lf 136903762026697)) (node (lf 9224480056519836713138) (lf 107761266884616) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 729109) (lf 95662008434734) (lf 729109) (lf 729109)) (node (lf 125907840344261) (lf 94564442964012) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990885) (lf 1080981565830070358) (lf 1990885) (lf 1990885)) (node (lf 66528440393817) (lf 7969786163542802956324) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 57727649128487) (lf 136347495456832) (lf 57727649128487) (lf 57727649128487)) (node (lf 7181279307) (lf 918829987938271278) (lf 7181279307) (lf 7181279307)) (node (lf 108807751488355205487820872) (lf 1130494775867523092) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3490065) (lf 8560262136579375169606) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11074183301) (lf 3195235) (lf 11074183301) (lf 11074183301)) (node (lf 131403384971431) (lf 1117024657037197347) (lf 131403384971431) (lf 131403384971431)) (node (lf 8117540287063797563540) (lf 918844280247222336) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 69826438094895) (lf 138004682899566) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 95667109314694) (lf 900812289283219496) (lf 95667109314694) (lf 95667109314694)) (node (lf 16510238886) (lf 9150503887250951602216) (lf 16510238886) (lf 16510238886)) (node (lf 1810635) (lf 954875277631717452) (lf 1810635) (lf 1810635)) (node (lf 136905641320629) (lf 91268860657676) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1351843) (lf 1144021519413788718) (lf 1351843) (lf 1351843)) (node (lf 98531217821735768159698950) (lf 1116987273641574444) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7852597349) (lf 9372081032898448162936) (lf 7852597349) (lf 7852597349)) (node (lf 1121531563521933528) (lf 96768163708966) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 128104984289447) (lf 1144024269602144328) (lf 128104984289447) (lf 128104984289447)) (node (lf 12249124504285601103884) (lf 8855401021365870575662) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 128108474212521) (lf 1130500273559961622) (lf 128108474212521) (lf 128108474212521)) (node (lf 3326247) (lf 135254426697816) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11208351879) (lf 3244399) (lf 11208351879) (lf 11208351879)) (node (lf 7583703087) (lf 6641602578033813061672) (lf 7583703087) (lf 7583703087)) (node (lf 119311441748119) (lf 1144026463994478656) (lf 119311441748119) (lf 119311441748119)) (node (lf 1144046262788341934) (lf 1130537662727225452) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1220629) (lf 1144021519011135528) (lf 1220629) (lf 1220629)) (node (lf 516123) (lf 9150666016837537234984) (lf 516123) (lf 516123)) (node (lf 14832804045) (lf 963886874261880910) (lf 14832804045) (lf 14832804045)) (node (lf 9298276040563618382004) (lf 134149814779916) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 99517145063557) (lf 107214464090164) (lf 99517145063557) (lf 99517145063557)) (node (lf 57730333745221) (lf 9372026947921477763116) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443547845) (lf 891787497707888648) (lf 16443547845) (lf 16443547845)) (node (lf 139105000128748) (lf 8560181059691454447664) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 11745452171) (lf 117660831105102) (lf 11745452171) (lf 11745452171)) (node (lf 8707854107422429315212) (lf 954862082686713908) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9224444023324234301610) (lf 1130522264866586662) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3375425)))) (node (node (node (node (lf 1335429) (lf 3457357) (lf 1335429) (lf 1335429)) (node (lf 130303739125925) (lf 1135023662652096579) (lf 130303739125925) (lf 130303739125925)) (node (lf 14430150867) (lf 9298077846437966217268) (lf 14430150867) (lf 14430150867)) (node (lf 139104127639725) (lf 16845766704) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9597722763) (lf 3187075) (lf 9597722763) (lf 9597722763)) (node (lf 7717937171) (lf 7822230227550390878248) (lf 7717937171) (lf 7717937171)) (node (lf 5973401673) (lf 136347495694400) (lf 5973401673) (lf 5973401673)) (node (lf 1085498367919587536) (lf 90169080578056) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1237127) (lf 1135001675037114412) (lf 1237127) (lf 1237127)) (node (lf 614467) (lf 810742496161595436) (lf 614467) (lf 614467)) (node (lf 193520556818520) (lf 8855401042256591503444) (lf 193520556818520) (lf 193520556818520)) (node (lf 16712130791) (lf 118757188632596) (lf 16712130791) (lf 16712130791))) (node (node (lf 11342766215) (lf 13086867520) (lf 11342766215) (lf 11342766215)) (node (lf 128106595131529) (lf 1080959575597252654) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911047) (lf 1130534357749841932) (lf 16040911047) (lf 16040911047)) (node (lf 3416479) (lf 7969885260326791331908) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2483134469) (lf 3391835) (lf 2483134469) (lf 2483134469)) (node (lf 91276186993368266130636814) (lf 131952334995552) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 102762974726248130400518164) (lf 9298122882434240004148) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9298226494919463764140) (lf 972886377069330459) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 11610988677) (lf 131954482479139) (lf 11610988677) (lf 11610988677)) (node (lf 134702322573477) (lf 1144006672785080360) (lf 134702322573477) (lf 134702322573477)) (node (lf 136354006204616) (lf 9150548940839411433544) (lf 136354006204616) (lf 136354006204616)) (node (lf 68727329415221) (lf 13959757832) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 221195) (lf 954870335063883822) (lf 221195) (lf 221195)) (node (lf 117111747289221) (lf 1144008871808335916) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990887) (lf 9372026971011221946454) (lf 1990887) (lf 1990887)) (node (lf 66528306077785) (lf 107763145932836) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 3288670245) (lf 138551552344128) (lf 3288670245) (lf 3288670245)) (node (lf 13758980235) (lf 954858784151945262) (lf 13758980235) (lf 13758980235)) (node (lf 108807751488355205487591464) (lf 1130512368053829652) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3277077) (lf 1044953874765250648) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4764803079) (lf 3342691) (lf 4764803079) (lf 4764803079)) (node (lf 1071953480082866342) (lf 1144046257687216240) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 9003002018649834291348) (lf 109957605818432) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 110621361574202983892762670) (lf 1704059) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 3288440841) (lf 107213658636328) (lf 3288440841) (lf 3288440841)) (node (lf 4362510377) (lf 1116985074618318888) (lf 4362510377) (lf 4362510377)) (node (lf 2056415) (lf 8855401037858544992332) (lf 2056415) (lf 2056415)) (node (lf 139104933028069) (lf 8560081960708442816524) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1351717) (lf 900818886352986164) (lf 1351717) (lf 1351717)) (node (lf 1035945575462789314) (lf 9371900847131911159852) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7315693637) (lf 137999849668635) (lf 7315693637) (lf 7315693637)) (node (lf 1024123) (lf 972891879862108198) (lf 1024123) (lf 1024123))) (node (node (lf 128104984289417) (lf 963882476215304259) (lf 128104984289417) (lf 128104984289417)) (node (lf 112713566560397) (lf 1080959575597514798) (lf 112713566560397) (lf 112713566560397)) (node (lf 136904835670185) (lf 1130531059885998102) (lf 136904835670185) (lf 136904835670185)) (node (lf 3506477) (lf 134156391448686) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13356032135) (lf 3408241) (lf 13356032135) (lf 13356032135)) (node (lf 7583703085) (lf 774711501327269928) (lf 7583703085) (lf 7583703085)) (node (lf 135804250415255) (lf 131948912164928) (lf 135804250415255) (lf 135804250415255)) (node (lf 62129856946225) (lf 16846274670) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 5704687637) (lf 810742495423397932) (lf 5704687637) (lf 5704687637)) (node (lf 2056371) (lf 9372062974519473537064) (lf 2056371) (lf 2056371)) (node (lf 1810637) (lf 1135023662652096590) (lf 1810637) (lf 1810637)) (node (lf 2023543) (lf 936845489046159374) (lf 2023543) (lf 2023543))) (node (node (lf 125906229502117) (lf 1116999922052169780) (lf 125906229502117) (lf 125906229502117)) (node (lf 12101460469257547055112) (lf 810743594733699118) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1892455) (lf 1130522262853320712) (lf 1892455) (lf 1892455)) (node (lf 2089087) (lf 972891880533196848) (lf 2089087) (lf 2089087))) (node (node (lf 1417261) (lf 136350381572174) (lf 1417261) (lf 1417261)) (node (lf 61028197523471) (lf 1116991671687970868) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129722712109) (lf 1130537658029604902) (lf 62129722712109) (lf 62129722712109)) (lf 3522881)))) (node (node (node (node (lf 1335431) (lf 3408207) (lf 1335431) (lf 1335431)) (node (lf 130304007577741) (lf 1144030866671910996) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430134419) (lf 98962489589812) (lf 14430134419) (lf 14430134419)) (node (lf 132507057823917) (lf 972885277557686299) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13624270987) (lf 3416479) (lf 13624270987) (lf 13624270987)) (node (lf 16308936883) (lf 9150395800859894513704) (lf 16308936883) (lf 16308936883)) (node (lf 6510288981) (lf 1135039055815114816) (lf 6510288981) (lf 6510288981)) (node (lf 1085497268139327664) (lf 936845488643506184) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1543675913) (lf 1144008871808360492) (lf 1543675913) (lf 1543675913)) (node (lf 1663171) (lf 8855247897879028072492) (lf 1663171) (lf 1663171)) (node (lf 827459) (lf 1080980466318442580) (lf 827459) (lf 827459)) (node (lf 16577880279) (lf 91269531746326) (lf 16577880279) (lf 16577880279))) (node (node (lf 15503515783) (lf 117653516083264) (lf 15503515783) (lf 15503515783)) (node (lf 128107668906121) (lf 900815588220796974) (lf 128107668906121) (lf 128107668906121)) (node (lf 15503777959) (lf 1130512367651176462) (lf 15503777959) (lf 15503777959)) (node (lf 3547567) (lf 8560262135479863541828) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 3375457) (lf 4630814725) (lf 4630814725)) (node (lf 91277957943850287122137102) (lf 136352529055840) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 134705007239381) (lf 1135006070466150452) (lf 134705007239381) (lf 134705007239381)) (node (lf 69826572574767) (lf 1130534361642156102) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 918828891447050372) (lf 878297596123529256) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134152566751396) (lf 7896107275837910876200) (lf 134152566751396) (lf 134152566751396)) (node (lf 761883) (lf 9150666034429723279432) (lf 761883) (lf 761883)) (node (lf 68727329300565) (lf 130851011411976) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 14765162636) (lf 1080959579020197934) (lf 14765162636) (lf 14765162636)) (node (lf 8412670170696942895236) (lf 918828888426643500) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925315) (lf 1117024657037197408) (lf 1925315) (lf 1925315)) (node (lf 13872496543863466164312) (lf 127554355527716) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 3288670217) (lf 139651063988288) (lf 3288670217) (lf 3288670217)) (node (lf 59928551710789) (lf 1135002771931119662) (lf 59928551710789) (lf 59928551710789)) (node (lf 136904835915977) (lf 1130533258775068692) (lf 136904835915977) (lf 136904835915977)) (node (lf 3195173) (lf 15839395948) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617434119) (lf 3309929) (lf 2617434119) (lf 2617434119)) (node (lf 1450033) (lf 1135043458626453624) (lf 1450033) (lf 1450033)) (node (lf 65426781003847) (lf 1144024264971190336) (lf 65426781003847) (lf 65426781003847)) (node (lf 132507192058031) (lf 1130534362850115672) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 149536802701320) (lf 1080956277062172707) (lf 149536802701320) (lf 149536802701320)) (node (lf 991285) (lf 9298113868637915480104) (lf 991285) (lf 991285)) (node (lf 1126021967398977738) (lf 1080976068271931468) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 136905641205941) (lf 107761535320076) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 88253503491431971867082756) (lf 98966985883700) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1035945575395639430) (lf 9298122878036193493036) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6778560549) (lf 2056219) (lf 6778560549) (lf 6778560549)) (node (lf 2056435) (lf 129753513033766) (lf 2056435) (lf 2056435))) (node (node (lf 1044928033423917192) (lf 1117004870861127756) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 114912724033677) (lf 9150666020136072118318) (lf 114912724033677) (lf 114912724033677)) (node (lf 9150666052579047833768) (lf 16845553686) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3457327))) (node (node (node (lf 598025) (lf 3178869) (lf 598025) (lf 598025)) (node (lf 7583834161) (lf 6641611585233067819048) (lf 7583834161) (lf 7583834161)) (node (lf 8191327264458147414166) (lf 963886874261880896) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1657386792662138928) (lf 936825697433911304) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 117110136283283) (lf 94562496806956) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362575917) (lf 7527055302971760164908) (lf 4362575917) (lf 4362575917)) (node (lf 6510338127) (lf 1117010363385823310) (lf 6510338127) (lf 6510338127)) (node (lf 69826975162455) (lf 107761669537806) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 8412526040113757855906) (lf 1144013269854871604) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 110514274869385) (lf 7896017207143898185774) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047274535) (lf 1130537656016338952) (lf 7047274535) (lf 7047274535)) (node (lf 14093884496544365527102) (lf 13960085552) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 59926672416805) (lf 138551552344142) (lf 59926672416805) (lf 59926672416805)) (node (lf 12322920488879339913230) (lf 7822320306140008218676) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 62129722662957) (lf 1130512369932877872) (lf 62129722662957) (lf 62129722662957)) (lf 3227973)))) (node (node (node (node (lf 1597579) (lf 3375445) (lf 1597579) (lf 1597579)) (node (lf 1062946280693907596) (lf 1080981571400237142) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 46734814781461) (lf 1144013269854961716) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104127590605) (lf 1130533261996294212) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3020005387) (lf 3539325) (lf 3020005387) (lf 3020005387)) (node (lf 1482805) (lf 918826688061112360) (lf 1482805) (lf 1482805)) (node (lf 8120967257) (lf 1144052852273938496) (lf 8120967257) (lf 8120967257)) (node (lf 16577896691) (lf 9002803816279254106120) (lf 16577896691) (lf 16577896691))) (node (node (lf 5972877321) (lf 810743594935025710) (lf 5972877321) (lf 5972877321)) (node (lf 97926681079912863791333380) (lf 918828887084367916) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942147) (lf 9372026969911710318676) (lf 942147) (lf 942147)) (node (lf 16577781975) (lf 108861718052886) (lf 16577781975) (lf 16577781975))) (node (node (lf 2751782949) (lf 13087014976) (lf 2751782949) (lf 2751782949)) (node (lf 8560262138234951729288) (lf 9371846805035894243374) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 66527500738633) (lf 1130533258372415502) (lf 66527500738633) (lf 66527500738633)) (node (lf 3293453) (lf 130855037943876) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221568645) (lf 3490145) (lf 13221568645) (lf 13221568645)) (node (lf 97318524477583) (lf 139646433230883) (lf 97318524477583) (lf 97318524477583)) (node (lf 134704738771093) (lf 9372026952319524274228) (lf 134704738771093) (lf 134704738771093)) (node (lf 61030076637231) (lf 118761215164443) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 5301723143) (lf 92369916002344) (lf 5301723143) (lf 5301723143)) (node (lf 12013854871) (lf 9298059825442386935848) (lf 12013854871) (lf 12013854871)) (node (lf 679963) (lf 1117004865827618892) (lf 679963) (lf 679963)) (node (lf 112434528969722038816768052) (lf 8559928838321111941132) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14899396750) (lf 1135002774548742190) (lf 14899396750) (lf 14899396750)) (node (lf 47834057990151) (lf 954857684640317484) (lf 47834057990151) (lf 47834057990151)) (node (lf 1597603) (lf 1144050653250650208) (lf 1597603) (lf 1597603)) (node (lf 136905641238745) (lf 7231916401692590342182) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 97318121824421) (lf 1080973869248479267) (lf 97318121824421) (lf 97318121824421)) (node (lf 12249124504285601153092) (lf 9150539919346505515054) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 132506789388489) (lf 9932333076) (lf 132506789388489) (lf 132506789388489)) (node (lf 3326245) (lf 127557845188696) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10134560903) (lf 3260781) (lf 10134560903) (lf 10134560903)) (node (lf 35737416622121) (lf 1144052854756982908) (lf 35737416622121) (lf 35737416622121)) (node (lf 103366625961301253300994070) (lf 112156629106752) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1144046262788374758) (lf 1130533264412213352) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 12013707411) (lf 1134999476013858856) (lf 12013707411) (lf 12013707411)) (node (lf 516157) (lf 1080956277062631464) (lf 516157) (lf 516157)) (node (lf 8389402717) (lf 9372026965513663807564) (lf 8389402717) (lf 8389402717)) (node (lf 139104664330421) (lf 13959790604) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 88255274414894044026257412) (lf 963869282075697204) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 40136939708425) (lf 1135001672419639340) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241445) (lf 1130494775062216712) (lf 15638241445) (lf 15638241445)) (node (lf 14020088513050675347516) (lf 8707746005082144538672) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 3154485291) (lf 1144026468625399884) (lf 3154485291) (lf 3154485291)) (node (lf 8707854109071898132676) (lf 9372080992216517935150) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726091) (lf 1130500274633703462) (lf 15906726091) (lf 15906726091)) (lf 3326259))) (node (node (node (lf 92368171745412) (lf 3162487) (lf 92368171745412) (lf 92368171745412)) (node (lf 132503030849705) (lf 783718700582027304) (lf 132503030849705) (lf 132503030849705)) (node (lf 9076798001593970114710) (lf 1135023662652096576) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 132507192107185) (lf 6493893499862860808200) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 117110136283269) (lf 954857684640227372) (lf 117110136283269) (lf 117110136283269)) (node (lf 8389107757) (lf 783720899605282860) (lf 8389107757) (lf 8389107757)) (node (lf 8523604047) (lf 136347495694414) (lf 8523604047) (lf 8523604047)) (node (lf 13798732086666477748310) (lf 129751902421006) (lf 13798732086666477748310) (lf 13798732086666477748310))) (node (node (lf 1368103) (lf 109964249595968) (lf 1368103) (lf 1368103)) (node (lf 128107668906183) (lf 9297969756748374245422) (lf 128107668906183) (lf 128107668906183)) (node (lf 7986798663) (lf 1130485979237498892) (lf 7986798663) (lf 7986798663)) (node (lf 140204511707358) (lf 9076770958549554233392) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 90673421238059478307651620) (lf 963886874261880899) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 131955422757064) (lf 9298059832039456702516) (lf 131955422757064) (lf 131955422757064)) (node (lf 68726792429645) (lf 1130522265537675312) (lf 68726792429645) (lf 68726792429645)) (lf 3162439))))))
set_option maxRecDepth 524288 in
private def p32530 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x408e0379022a25b19cc2d5512b8f8e14843f2884e886710cc26b4473862a01b42398354a0bf13e482f485b9122216a442c03f0109219e4428866a25307e42a783bd2221449e1ac8080a24b00ec04250fb8aba43ea891c03f010143ee21e90fa8fc3228c3f082eaa24308f4179511f8d3e1c8288ec57b07de429288dc03b0101113e38882ca8897112c262844ea227016c88951198e2211ea19bc313066d445e01d807ea22b00e403f510d862601148865113a1ee43c4881c143220544462ed8604a0af08fc82b510f861a437c87e90f1a1e2200a886c3dd0669442e11280c6a2131c042a04847809e43da3fdc891108e1482105c20b0c551e263c487faa20f1bf443b887f911e21fa882c143009a440e2c08186a2030c2c0158320a1f70c4c87d50e7a1ce189a37fc1e905e51bee37f85190df543fe015908ea1f7012487d50fd8286160c0c350fb87160cda87cc80321e2061287bc30d0afe114c1a250f5801200642b3843b066d43ce80c8800a1e320d43e250ef899a0f7a876c5450b5943ae2d690a50ffe2142874c2290309439e29a86e2a11f0c2c2a98421064111f618a8377211d11ee23d84cb08f940be037902ea1cb103c23c50e38d3e159c2a050e188460c82848c56708764242422c3131089437e2bf845b0689437602f8084a1b7164c0318354a103050484050d98dc60a5c31850d38286434a86bc1430356061c84c85aea1ab1df433450d38aee015c0c3434f862a0d3a1a9c06906a543468678bf105fe2c22867c2f905ea0bdc58d50cd8e161dea865c2cf0dcd1bb60a3804302e91b9e16e82d917dd18c637685270dcd18b631885250c5943263a784e5014e41bc3018203218f226c3e6c8730f99431635986b518fd1f463f887d0a18715d42d650c18ad605f285fc43509ad42f634f86e4a1771a7c2b386e4a173148c29286609fcf08d43a88fe69e9715d42bb8f4a82b7050401781fb02b542de06e8100a16b03f415c50b3811e02da858c0c703c6023c11050af8bf23eda856c721058611da208c4110d4d3e0e4008879912221e27bfcf7f1f0542ae0a581e3004542a600b8540a14f160c852c30d0685428e186805b068942863dd887b90d221ea84fc29305e542760a485910a81119e07184670831426e0c290998cce214284bc6b1151d425621490939132208e44688229fbf1d3c7ef509186260e34847c03f066d1a8e2a087570d46135a846c5850ba122560a0901102bd222e44a878f8f1e20e428547918f22222a845c4df0eb94226185831ea10f1ed43ffc88f0ffd42160a0815a8ebf1d3c3af508380be02023dcc1d303b6062c04046a18eae1a823cec79d0f71082e10582f28d431a8426b5081854e152c019815ca0ff15241b385aca0fb1b7c3b4507b874a13741e050798a0a1dfa1e3c3c70a1541de273832507c141d63aa85010e3a1df2826c301209941ce36d86c90a8141c63a886f30ee141be17f86030ec541b617c84df09ea41ae28683c7860e20fc42087ec87870f0c25a83c6a0d31d4c27486d10ed9419e27285f91fbd1dae276876aa0cb18d47dc40898ea61da43b5869f0ac21502043c0890012021a199c0490665418e2f183b286af01b41ab50618eaa1c043be84cb0d4d417e286877720bb3f6c41b47b1911a1ec21abc31508e6164c1ab4f839ef21cb47c14f7f8e6a1cac7bf505b8ce215c42d7503d862a40f282cc43f0955415e0a4858b038e066282ac29b05e5414e36c8746a0a30a4c163504f80920402826c2f9060d412e44788508f031d543c04351862a0d42824c40f09ad411e82385ac90fb2144431c88f10c51e263c4887ca08f1edc42950458ad6012c19a5043906a1fea3dbc8910f6d0d46236837906a141061bd903f8b1240ca81ec46d06f20d5281dc0df05e540e606e87bf808e0acc080478d8f1a1efa81bc23905e53e262b885731f1140d618a8350a0670c541a9502f862a40ba818c63304a13f962b2862a8ebb1d3c3ae48199fca2062817c59706a540b60f0827b04a1205640a88a3106d40ae07d80f5004540a62738446a04f0c541ab5025a02a1432811c3150b2e0d5a810c5e90ce91fde05487f70f3b22143ce500d8a92403280fc8a310291ebe43487ae90bb221442e501d8d3e1b8a80dc7530ed5406644887f4904f228c41347938f26206280bc8390f97225c3e550159fba20e2415c8411055404e3c88828a0231fec41a87bca01f173c1d0500d8a9e19e23bdc7550ef5402e3fa889110a5402635982fd0ec1401e2ee862890db21b433a500583c2093a2ecc1e10c46059410e45d78bae148c2ec50038a5e14d432f48a18a46149432f486d9142228c43648718f2621c2800c75109fe18d43b84fff85da09527fec14b029a0bca7fdc1e1043d3f5e3a886351fad1e9e3a986250ed916962d286768f2b1e543d34ff982c2086a7fbc3170632135a7fac40708c13fce2fd82029fe30a4c7f7c1e105e53fb67ee87e89fd7101426b4fe982c20a1a422c567066d1fbe3da8667911e1f02332c6650a5a199a3cbc7970fdd1f6e3cb87da8f0b1e1442285209fcf1f5c3bb4fe590e622a27f1c2350faf22a443987d68fa7228c3e94fe1881e11227efc6750ec621bc7eec89711293f6e45188a09fb31484428888f10893f5e18184ff0eee3f561838fd39142228c3f34fd189ee1432288c3ad07bd143e28884b10a1d) (ReplayFast.packedGroup 6 0x453a3f2c7e5113947be2b48176a3db0ecc26b51eb9136203c1e251e9887e18c20bac04702e9479e0c4824ca3cb00f40bc41f5835e07d2804c383201103860708022a3c7160c0c251e1a13e1ba28a6c0692299477e34085d2a2db109c8b6431f863e44e23efc7930fbd47762b5838510d110e60338438a3b715dc39a907ea3b314d437451d78fc21f2410151d5808605e2234c56b08d1474e2369026a28b155c8a251d19fe206628e7c0470ad20acc0bd516b86ea45aa8e6c56b00960ce2831c09320c5472e29a85250dd111a6025833688c711a423184d6a39315741c38868908b01244224869808a21a2874c57d21d1471615491c4a38f155c84443538b120d4a8e2c55502b9470e1538a88a3831a341c385d286f70eb42f3435386f60d4a8d2c06b234946fe2cb8198a37b422480585aa83eb00bc0fa9084a377015c89c51b9904613028dbc56902f546d614982c8a367148c81951b1807a02128d7c52302f146b62af8178a3571ff43c6815ca353108c89d51a7807a451a8d2c58b0abe06640bd8ff102f1468e2b5817aa3430714043519f8726021a8cec03f0712020a8cdc56b02f146661098178a32f018c81f5195807a01fa8c9c1ef0511451601b913b02ba106c8a243e98aee06b40c243e387c6131c1f451918cce43f2885c58300b6199c8858184a0df18743494439849641ba219c439086544d602c9134a31f1b0c2a0518d80c2445a8c5c211231317848bc51878a161eac41c51858b2a06628c1c29b082146060f48540a2ff214c2d3517d88860ce2875c5750a9243aa8bdc5e522f302440f65177a016169a83ec58d20f945d636c8444a2e71114080513780ae44da8a5c549229545c62a48735030d03de07b80e4a2df151c39885aca2db154c89d516b887a0cda8b4c2270309459e0e78086a2cb0a540725163839245860308082a23f161c39c911ea2bf43cc1a2515d888e13441f045b1838a018483845af84da3f5a289c5b10a2616ba8adc8510b4d21162218844a06b018c81a48a38e56228a804c063201144b6282813ea2530ebc04d510f8e7e1132881d0f10a9200d44299019227543e602982270aee0612878c5490b55438e2c78354a1c31c942d450dfa14e435e87890fca193151c39885b0a15b0cd4226507da0061c82838c24120df16440cc50678b2e0d52804c58906a9082e2b0820a81c73fdc0714ff38b2a42b2451c57721ad225e3a790669123151489648058aee2012447c577220522362bd90f8910b0e2c442488785fe4322439c2ff1fe521a6189915a909f19bc894484d8626438a425c05b221d212618690de90831d3c837483f8ea641f241ac4fd20e11d963a7876482b305040ac415f8282057a0abc14102ad05760a0815c863b0c2c18e432386160c8a0c0c14303010d161868344830b050c0c241838286060a3b9c7510ee51de63a887788eeb1d443ba47718ea21dc22ecc27b0bb120ce3a790088ec31d3c3b04341861a0d021a3c30d068d1d8e3a787628eef1d443bb47f186ce43823d9c7f10f651ea63f887a89037210441f48119082206a3f2c84110210a463f282908f171f943c547dd8fca1f723c3c8350f0d200e41a88028f3f20d43cf480f90e6203a404c87310111e9643987a4900f223440347ab912e1eaa175c89705d51e0e44b8782901b225c40647ad91461eb206dc8a301b520c643488868f3722443cd4007911e001a290c84f0a4120be4268520905b212c29047e390921482260c83109811f7e41984c08f5b20b426047ab905e1302175c7e305d50a463ef829081b71eac06d47838f5a036a003c783000d1e1e3c380068f171e2c003511d80aa447287ec05b21f9211e1b1884686a70c541a950c1828e4302208c7570821056e2a8815a88cf0c6423350a780b6429a831c31720c51dae3a9876aa10306d4840433386260cca1a8c06d06a140f6036903c8d4f1d5c35341ed829607b23bec7550ef91dfe3aa877e833305240cc43b3862e0eca0bec14702f905ee0a3817a82ef051c0bb4179828e05e219cc3130671179e3ac85e68ed31d4c3b447678ea61d9a1aac31506a9106618c841882eb051c0ba476d8ea61db219ac31306690cc6189833088e7164c239505780ce415a83cc75520f1411618990448f4f13b43d3515b87ae0cd28acc2ed058d455e0118531033145560e28082a28719ac32f432186ce0c820c3c5770286450c0c3515380c205240e2823f0331454633685a6a29f018c81950e1806a43828a6c58f2065452e2b9914321a5436e1c0831508d6436a84cc5dd0c4d412e03090988f8315d43e0904b218544362b1910ca2930a1c7f78288a28f017c03f5145853e04023e3c7e50f8d44b60dc912ca26f06ac89b47c182861f040c3509b8076420a84cc1c500fd20160d3814320b608a484d47f58016031a212d0990b550d0e2808780864300d483f900b21c10c7e01a830d0f861f1c44887e50fea201418f8321068a0d0c212841f09f60e94414c4c110521182881c1ab0e56440c8a1d0990b594506214913f9072208644b8820a1c30c2c2a490e0a26b0c3489a40e38d42135c0718418a27b038426b50bf888242fa89dc30b064144e60a18186a26f050c2bb8186a1f3050c88e822d21f144d622a8344a1d3050c874513388ba1304414c829111a20c2898c5490ae219c42d5478f8f1e2082897c5df09ad)) (q (ReplayFast.packedGroup 6 0xb1a439cd3b148a2904439933116c217ec7c38e6905120a142e782930e860bcc15b870f0e0a07a40b48540a663324c16c8ae5265f0a4c906532d8d5a1fea439cd3b19260be435486d90dae4c6468c88991136227c27188230f9a1e5c826830717aa0b94149932d022634a493782d901ce2b9409b82b5013a05844398b60a65b0a4c69d8a4514824bfc16493290eb23fc48a48b610bf63e1a995c2230442078414353198d521b6498c8760a6531c143878540a64f09f497b5325814e080a991c75926430a4c2f282f2a6374c6c16c8ae4a63f08d43e987e6a63b04c415a531b8502058434b839303b549ae5228a410cae49aa98cc4e31a314c5e0a781daa62b05840ed526b8d221a3c13e83fb16c2336468180a70c060e949355313814e3362988c27d02de4c3e0f0821ca61b029c94146578ca6195c2a0505f8ea2417a8afc35d22bd45de1b69176a47b136c91e51a58386469273fc3671cfd43ae1ae90eaa5f71b6498043318ace0cc2911c30524454bbe27592faa57b13d49774eed8ae23bb28edc04f2579424e17e90929fcf13fc7f351c18356476a8d4c55d238145a601a91a88f07014c8b440db825a036a148c12d0f0505160a28290a2e3018c8b851c7806e471a95cc1c72571478e02d91e2a44f138c913530b86d243fa8b6c03522d948ee17f923aa2d701248b550f9834e43e2424c059109145462b39150a337012c8cd530989e21da2833c06f20cd430602590c0a60f04dc4229274a60b1374286530381f604da980c29321694bfe0c482c4a4ef1c1438792a086630cc42779276a5fb13e428552fb81fa1b6422452f7a5ee15043ab82971fdd4be614a9206a5ef063432b9004a5eb196483c52f39b12135a7f4c2931fe23fa415a52f18916143a82ec50b20ba1dd2977c4831fe94bb6181863704ca21b23bec5050ef94bae3698766a5d30bb40b0821ca40f093c128808f240d47de8fb82b6a5cf05848fb920ca5cb0be48fa52e3809242fc90e52e18c4a1daa884c4570f551c1e3839108a5bf141483c877d0caa442296ec2b522ab03cc85543db80c245521e6c3cd07b6135a957c561255d457e2ba802b0a924b74861849b0922457c89d52dd8056214c42890190ffe44ec96dc487256145f62ed864a87d301341f451778a9243fc3979176a2e30df495d5145a0321edc8a25151809245f2776c54522a13bae1c79196910b01840e488849d0b00dc2ab913a9cff06ac8b84e7d9cfa39fc0dd81ad1dd539fe77981a51dd939f673e8e7f034e3a1296cca8104c62aaa96bc5dd0b1e197a873c56121cd4b562528748884b00248194185884a0612969c65f0e1247fa968c3d50c4d223602d888ca59f00dc2ab9084a153006485452ad870e4ab2966c3b52597152484452c986e64ab2962c37325894b1e8128762a58b0f5482252c380864b0a95fc04b257d4ae6344858b25714b0e2b2821902f14b062c68662a57f085492547ef8fde421295ec35f21494aee01c8082a37f01bc8df52b98ab2174a95bc70908e94aa62b1803f07124aa2849c0ef21254ad636186a6a5671b0c3b4528f808e4a3a958c04f06894abe2ee909ca55b158c95452ab8ac60e14954c3d506694a9e1de836b211121ae401886aa54b11ac16452a380f6063c0ec483f89d220fa950c6090c2a150294fc5630ac2111294ec5030e22044c23c529b89e21da480d86c325114a663ac85e309ad4a5e0a58149049903fe07f86d9089549e60858111004514461fd861909da103c250832524f211142889072a52b11ec23f840f095d4a4e20784a1088d4a460c881d4a51f0acc932528d83ce0942945c4dd246d4a2630986070a814a1e36586dd0a814a1682e850aa50709a403a80d69fcf077c0608fe6a50313d427c8c8aa4ff14bc29186e89fcf096c18286471fcd49f628780d324f71ea4421407984d201e406b52798b6a0d241cc52778ace211419b8205816204da100c20505c20802938c27f24e149d620183e2a4e713ac3688768a4e30624129509389c61aec3b2909324df101c243842ca4db418c26b526b89ca47ac91d526989e2406a930c2f704b24982933c59b0e8d49962b4817ca4c71c24280877c908313744458840a4c3077c101525f813a0f8292ec4070f59496e0c482caa4b306248ac824ea4af191c11a52559fa61dd27f1c6471fc61de2929c14f03fd494626f8832a49f077c12d8886a49b105c072522fa45e2262925c56502f11f6e11a87db07e947662b091d90c5549262728762a06302e481852479e5a3e1c0bbc56502ed4916385877ca4871f4c11a524189b61254283523f8ad215943b6523d892a10b291dc60309ca1d9291cc4e5108148de1d283c4a46b1b4c3b45233860648c631a84ff10d948be411842ca45b064c162522b8c2e182c2a0520f89fa483a914c3030ee93c063238f00a42313fc908522785fa1aec3b05225867611d2911c6370eed488614982b8a43f3fb43b0521d8ac60cda90dc18f058948667f68762a42f1f941df52158ff62002909cfdb0eed484631a8776a41f1bcc3ba520d82c20ada905c40f08ed48261d283f4a40f019c01152058c6e21b2901c61b203548067ee908a90db21b43bb51ff8b260d3a8fec5e9043d47ee3238776a3f31ddc40c83f4a3ef0bb410e51f589c61ac43b051f3904610a2218c43109ad1f6e3ed881c905720ac45551f18b26) (ReplayFast.packedGroup 6 0x43349e6865520c215028adc78522b54fee3b084e319d14fe67b28acca7ef030411b53e585264f347f8875727c94fd60f0816103120874802867b03a54fce01d82b4a7e3063403b8cb4a7df0be43b053ed8e3a1e029f5c2db05b22b829f4c6d326114c7698e82f2a7cf186c97553e585263fc43ac93329d83107c760506fa0de07f29f1c1610502088a9f0c28102c24f1e30e8222a5bf41e432892dea4c3498417b87cb278d4f069e082b4a7bf3fdc044416782ce0ad28fdc6190ed53d9627f91fa891b0cf42468f64a7bb062416353db8b9e1d2a97cc2ed25f14f6623493d7898a13441f353d5829a4e729e9d2f515c94ba613d92e8a7a3040c16453cf8eb2079417953cd82de1b5c15b53cb8c661a4a974c16125d14f262fd81df03fd4e4e05a9392a78f1fa418353c585e60ad40b690aa8507172c14153ab867a0fca974c2b5057a4ba435493aaa787172c140816103a54f0614587e0a77f030463653bd852a3fba353c0c50d4d4d2638e82c88fcb48e43f291c6a68703e4102506f829e0ad2219c3fb20dd08f60c69349047a4d0c21953bb8d521d829b9c32525254c76106931ca63f185c0b78220a4db04d405a926ca54701ac0cc4433886641e27c2c6e3057110ce95193830a0a1954328863326260a4c3aa8ffd05e607748bd81ed003e025404c813f02264c7c219877d269a16fc7c282830d0a05a49b18567166d3e167c287351f0110ce255843326e54a8e319931305261d547fe82f303ba078c95182db263f2f4467f8301209a030498f52a38526095c1319367126a17340b092a3056a4ee607980f900454ede01193b581f205cc15a53af864a0f8a9d5c5e90ebd4d0e11e92f50319471e2728603268508f69a4818d047a4ebc8e39078a6b30bb4156821aa38f1df49d8875527564d6414293b5113e1e5c8268aff110e17ec8e38f86a76b4ec417c8873275a471e1ac862d200e150c2b283270ab2471a9acc29326b20bca9d9c2db17a14ec61318277179d4ebe989818ca7531aa436c876109c6345a11ec23d20f206329cdc2ed2301062e0c5807b03ad2cde17682b68d4f030c011423d831a4d249cb935b166e4e6c3be86a727520a4c11e8565056d08f69d5823d275b3e1c2fd8b5d85b62d729d5c2db1a6d4ea61938543076a4d6c1ac85690ab6471c11ec23d27471d5484f46a78cb6197431993970e2a4e8a14bc2970d4d4e6e0c6939b26914e9e15b82b9008e05e29d2c903120a15028e3cf2d1ec23e148e38037036a46aa9cdd0610cb6197431993972746170c385939aa7474d6c17c87550a0a4e847fe8541120a3fdc2fd84d91fbd4e865178a310a812cde31993970c5a10049ad82f919ae225c7db85fb166d335e9ad8cd7110e2d6a830c2970d8e41829cfc3e7070a0f921a1c70906854e7614a8022a7371b5c3a1539989ca138c66353978eaa3fc29cac2bd0262086a929c4e7064a494c222539389de04da9c8d2c305754d3638d934ca71f079c011538d84e209ac537538b85264e129c4c3ad075e07b29c3c1e704a94e163aa871b0e2a46067fe918105e54e0e131826b15fd4e0602191aca6ff01d49a5537d80ea03529bdc26b110d4de60b081d4a6ef19fc83c5375852e0bca9b9c4eb026d4dc61798ffd26df07942a0536d9fee42aa9b5c8510ffe44729b4c04506714d9e138826314fd4d961ec8400a6c70e841cc8063204d455607c9154a6c310047bb535f864a0f7a9aec09503d94d6e13b826b16b549262739248a6b316340f28662a6af18cc3bd535581fa04da9a9c65d0a814d46138827715bd4d3e131904ca68b4d145f5534d8e2a15029a4d34903194d2e06080d4a6932fac989934585b630d2857c401215d4d0e0539236a64b180c9925341814e034a99cc1e506f54cde09883e6a66b129c99a5331816a087a993c65b06f54c4e385877ca4d718cc83c418d992630e49a08d41031a13642648c9305f249ac2f487631136227c3e687972626172416c8ae5264e41341838bd505ca4d0c13f8b61031207fc0a781d2a62749ac6a0818d192634ec13b9337266213bc316526b9a8206346499339262649ac5b09345110f0be491c8887113e0b949a3c797060d49ae649926b26464c6e98d8ae4a627324c99c8d411a764d1c5b085fb026a13bc9898ee4a68f132417c9343060e1fa47ee8873268b13bc66c534386023fc45ea418d831a4c628ccc04323314d0616d8d3ea67f030411a53199a7e0b6c649525389a20f7a924c0fd016a04da439c5f9249106366a08c9305f221cc2e493190bd2063499f87631136227c3e6879705b22b94993904d060e2f54172827f0526062490681d324a62d82993ca451482098c1358bd516c2182c30b9326a67f13942718cd9267a34620c6ca4514821b1c99b825704e2098c1358ae517aa2d840b0922b031a074a99ec4a701fa4cd299dc1e723cd4c8e14092e6a6370b6464953199926172493587430e0a0a4c99c874b05b22b9498d8b61148a290415b816926524c645ea81df2646221c34783fb19b14c6613f86570d2149ae99c85c905f21aa436b86c72632227c3cb904d24d62f5299cc25704e2098c1358ae517aa2d840b0930ea66b0c9422548739a82324c69d827710e64cdc9988293056e159499a8628a66f0be45228a410dae1b1c98c889f0f2e41345ea829326664cd63ac85e105e54cce2a09329032a))) (q (q (ReplayFast.packedGroup 6 0x2bfc5c682f72706507c0fe814f166d50b62488aff171a0bdc9c18b510fd23f740ee941f013a07cca11d0610ec6138c5dd541fa83e04c4910541f9b22427a90fcbd509222bfc5c682f727062f4c5a887e91fba1f9c7ed83030d52487c3b086d909622f44149941ea7074e0ca118b8c99b335048638cd8a43f2e345e98aff17aa2eec9c182f716a2138c90f542b856e0bcc0a781dd03fd50a607e8fe0a84f0adc2b293a6a84b4e24179535589da4d52a11c26304b62c9a9aac6190ed94c1e0898d3c96a30c0c183477396b62d841828637260e1dcc9aa8b509fc3128c7f04b43a4222d0aa10c6ef0e86166c33b541fa41e1dd45e293558dde4d52a0ec503027d506e38582c88d1f3fb418342838d2a0a0c3475257860a030492b523b85264d52863c2ff2476431c99254198a06044c09f54179fce3402a0acfdb1eca2d0aa09c17f045d1f5e7ee875e8937134c2648446892312449848491198e124497084910dba1b2c36f86d30fae05843a9849b05260ad45cc80f3146e235485591e0946f0b6c51b49358a0a3fda24dd41309221b7c36986a90fae05844cf899b191e31e45c68c5f191a126c270826705260ad40738935192649a418286370bd219d4436886f09722084216493585264f3c49a541389224e5630d9268a6db0304069493585261b74943934d12694d9e2cd81d6a6a34d44553827519194c760269138a5d304ec087810926d94b7627f91f890ab217442a47d78fae1244974827d25b94ba624884f10fae480c14347d78fae1244663c7531fe11f5e9b384910ea613c49ca931d0c36331c3eb92e8a63b504c98e82af85da0abc10e541384460acc09b539589e21d4c3b6941505da4e541569412a82b0bcc10782b6a7bf1d4c3be90790a0a16349ef53eba7d62a9c16e8c8ea6cf4d9c55382611719504e10c8136a823074c0e885bb0101502e0b68a7ea7a714c429b865ea5bb4b843a984f1261249a4307821704160ac409b4fe98b2219823dcc58b0ba10a5e20a87030d8e0a5a248c7b927a6266c4cf8491052606540c48ff11fd22a9c0b7940b28113fe61ca80869fd33fc43ab87590a8134f614982c4892312443dc899f13364f4c3eb81610526063c15a80f91a791f5e1498b8d154e09840bf8fe900ce01ac89682c918da324c37783050fad3fa6149899b133e06642ca8fe9059134f60b08d3d1ff20bb496e540fa81a06e46b8540d9ac206f4700540b82de156c15b54099cc606d46ee54079cc606f46bd540585e6135404d54038b2a019c0cc4eb39d0e06ac0d48eb2a7ef0c1490753f58f2a1f629f9c64719f9455615682f29d0f3a440d98f248faf191c27f93f70fae1de2248c7b909222a9c5c6899b133e01d49e98293279e4fcc8aa82c90b2a0664033912d192631b4334864701823a1a8aac29322a94fce825816d27e54f4e3dc92e99336267c14982c522ab043c7f4c109173242ac01182f30156135409c809a973305b407c82b489232e643dc8281191a2e344cf81610922324c31b8293031e064415a93cf0cc239bc8aa82f2892307144cd899f05021d5414992e91fd24834647877d20ea0b0c641905909223c8c9e8c11d1d614e66149870b058d2e663dc899b133e058414992e9058a483446a82b5191e04240898c8320b2124472e8b9905e534f60578d3ca0e301dc6274ef180d641c2766c05d027d3a660ca824e9a7b04c4055939d0569227e7668e9901923bc23dcc7b9113e28f451c82db1a7a4ba6149920d279a1b1c90dd3cf0a824ca449ac191058d2356087921a913f50043dcc7b9060624d417c88d527a24ba444f8797060e09dc5178a3105b64f9469b52e984f605840f092e901fa4e629e8c93527d64ffc9f292f985b2234a3dcc29f047a24d40f088d527a2058413d821d1ff202d405787b90ab2189c3ac85370a72177497c8feea7a324d49f593ff1fe24f943aa8a40a78b0c6c21553b380ea2b32983c4fd244524d617c893511aa4ec418183070fd23f743f38fdb198e0584149920d056a1aa407e87610962138c3bb8d170c6e2eea663c2871c1e4fac9ff82931ffa0bcc9e681e526520b240878109278a2e6607c90aa926b235414f823d126a0584149920d056a039c07e82f9198e226444f87b10f2e4d3c5ea8b9917764ecc03b84990e164f440954cc78d521d843af84d909ca138c2f48cc7016a4c1a97bc4810e8d24d614f823d010e235414393b105b22ae403b84031d2d235649a81e104fa235451c8a3d26224f4c0b0821d0c164bda988c61726214f4ea0088d5926a09f49fa893527a609c446a88d327ca4faa9e9c2f9126a09f40f093eb25f64f4c18193ff060e4f943f481471fba4e629ffc2d911a94f4e16c93d2a733086c10e80b50bd24e643b14a7f815e086a49ac935147228f453f940302c20a042e593c303b601849ff4ff5890e3fd29fbc64727ed500e49a940185b22b8a9fcc71126ab044c1644a7f926a0b6c69e493585f229fc0b0828127f2172c9e181db029201849aa889f0f2e4d3c49a93ff8526064490682b50d8e03e4079922b215608729fec2ed05694fe653f82f926aa227c3cb934f27654d560b08293056a03f490686a90ec21d7c27284e30bd2331c05a93e299ff4184674ccff25ca33a2830c4eb26a929fe16c936705f229fc1809061060e1f9c7ed93f8a0c3234c46a829315ca1d5417981e527d6) (ReplayFast.packedGroup 6 0x1cec39c8a2f274a17ec7348fc91eae3f0477f8ffd00a639fc4268f9c99d333f467493ff133d33f697c899a99d3026414990b509221bfc68c93a702e60ae407981311f0d28c63aa912120f128be5188a2f266533660f380ad225132ce2478c8296bb02dc09b4ac580ea2b7a522c55f0ab60af2482d35b164e09bc646482b81ce04da24cc4a1081e12361929028847b02642489007047a28e451e8ce9217108f680380990526124414f904921721aa4522876f0eaa141411e82f303ba123448290c709311236149882b217241bc85a86ff1a3212b45ae8ac51fda41e49d690e319fa349c69b848d19652b1685c906f05261bfc68c90b50cb233643bd8ecb270a4ed456250b9a0de0a4c85a82b901f203cc09981311f0e14a49d392ff027204ec8f382f11fed3e1e01186a703ce5012522c293216a3e1c83782f90d5233a4522830316a21f9c3f48fdb1fba1d7c3b085fb0962138c5188777140a18cc66c8eca99d30a4c85a86ff1a32383c17993eb03ce4bfc0b38ce8a0df052494b81391a793e1e14986ff120a240c83781e716ba34647c3506f8526383c1795049a00e02642489049052642d44cd899f0dfe346415c82b701f203cc353802303ce41ba85ac10f245941be17991e7049a2a9c8d6819300fe5032824c99b133e0a4c70782f327d6079c97f816711aa33a2803c29301321244824826b271a24144819006a0930a4c593899f133609a45539007a5fe059c46a813902124cec0114fe39fc631b27f6c5610c5105ce07c817305793f8e3f28c5e9f0f4ee415c4eef829605241274ac59d2e01fc07981330262008c0f3928d012e2f4c17986e30ac2156c2b383e7158a09a4a064ac5959a1f945624ecba0c203f4205407b80f6076274bc2b5028a05e269fc5650c5134ee37f82b702d24e8268cc2930dae1b1c99946ff8eb21bfa680c40f0942139c192844499ff043c674c1090045336697f813924e132d60e08b3697a71d5c9ba4bd197a229bc1378ade97a309a413a8b5a9777139c8244ba780ea2a9a145c28b23ad2d8674b8eef01923b2a5afc4f124d24f7c2ee907895ff1aac3c24a3f807204da51bc4ef2685274e9fa934a910f445c88a81369057044c9a447e1905611723ecc41709ad059e07c81668f470bdc18347a18dbe42d23b9c2930e164e6417987810b22179486a47658b9e020225fc1450d421b8a25bc6a901ce49ba24ccff709de274a217c6d909d650a2205c14523aa0ad2141cb8d164e2e9c6494235863610ba071c4f124d241e47fe85dd27bd02660718099031b41e43be875526424b0204cc0e3092241e432a86510eaa3ff43be8505052641d438a82f322f607b4830801b003e026420c854109ae04cc0a2c2b50ad20ae2071c14526121b4c98c814526121b2c36992690ac220fc278875309220634071828527d628dc14988d523c23ff48c485e103da4a1c09b800b03224a3ca0840e3828a06349849269107e13c424886070d961b4c2b0875327d628dc8f08ffd03da4a2404a80990322506469e813b01c5063698486cb24d212449c1899f13362e340c68285191a18dc7c592af0bba4a1c2c69050831b12449c18b8d164e077c8fd8c5f0faa31b20a2c49127060a7c1418145046a324c5b0818d0602077c2058c931a820be43a78b61050a34ec7068e0f060e17ec3f387e90fc21f2c145942a88170b6c69f82d915ca172c97d87430e961c44254423585060c143a8814509224e0c11a82851c1a102c24c81df1fce0bdc18387e70fd21f843e5828b056e340417b814f279233f224ccb5f209a0a4c3f38fdb0ee5102e6488b27191a18dc3ec90b91f1508d6141814509224e0c11a840b0932505c17b8b511fce1fa47ee8293216a33a224cc491270608d417b830509224e0c5a88fe70fce3f6c16c8acd0b961d0c37787110eea13f4679440b850612449c18ba7046b0c14593888716bd051625b93190d5212449c1828315fe077c25b8cd909de0a7c0c68cb519260c046a082ff0e9e4fc45218a3f0db234642718499177604dc0738d0301824d2c3d087a30fa620847ee8235085e10b43b285db0c8a153c25f840908161f840a28520977712dc14f828309224e0c57f8d4105fe077c9f88d0326961e8c3e58293177512de25b828309224e0ca0b8afe8fab0c14060864709fe0e943ed44b789224e0c1418aff0faa1aa40ef82ff060a1d445d38b511fce1f9c3f487cb1fba1d8425b87e1051633fc5ddc09d026241ba5d3cfe718d91f56248938305062bfc17f86d70faa0a143ec8c8d27523fb45a847d98bf618dc7c390071f151f5636c86a903be431c17f8ba70faa2d447f387e91fba4fea3eac6d9060a1aa463c8c5f09c613bc9df813701ce31b427f92571fc61f543ec86ef10421e549378c83269601d48388aa70b9a4b525d3c2ff060a1d440ef86a9013a04c45d38b510fce1fa43e58fdd03fa1d840a784b727812e9e0ef82ff18da495c0ef87d50f9607f40a7829305692bfe5938b5f16c20c04443d04d282a1f9a141cbd317aa487c5c6849115fe0bdc9c18b510fd23f7444387cb285a0a0ca0f8bcf013a17eca11488797a24b949808bba85072e34248938315fe221c5d384ef05ee2d443f48fdd0f961f9c7ed8303285a507c04e9061026e2eec07c84e30ec617a40fd8bb309fe1dd43bb86ef0c661d0c14185cb0d1a46b4796541f8922)) (q (ReplayFast.packedGroup 6 0x1a8e17c90288ca70b4403d461581324d6a305c1432256060a304c2f90ec50a2e354874085071c0c386922a8473164c351407b80f60a2a059c6f31f8d01ee11c899b133e02645f58c930b9601ec984926924e64a6c8fd86cf0bd2186c63c870f0322317c84c8b2701661d2416580a704ae19fc17d8b8d0902040c2cc81df067611b41018c830f9213f4203882708bd01ee11c85cb1336267c04c807b04fe06240ec81d3007a02cc0f093b502ca093432980c3271d02ce2e5827f031207640e9803d1336267c932817d0e96159434b839321064bfc17682990d4e093203dc239050632442e58c93013202cc62f86091922172c4cd899f17d601ec2f4860b0c2e4ca43a187490c2a0a6c91586eb0322129c0ec81d305961dae01e90828c2b266c4cf93f92436320c362909318f101ee2e586910d2e18542e582ed0536087c10e80af015605949d0818f00f60ff230ad3cf0cd214bc9a44609971a2c9c9c181df0f2902ce2e5899b133e02645f580b324ee187430486150e8642642a0829b0f9d02ce27785cb1336267c34b876b016a4cc4059822305da0bc40f292e902ca4ca4164476b971a2c9c9c181df0ed51f3e4cf899b24ee17a49fc82c71906064484992a10d8a31e23cac09917d60bf40539325218e1f3c35486bb0f2a1d2c63c84a720e2035a141c23905020a0a3d9c0ef24dd1dae1fd8c6d20e2274c92b46c383be0bec17545dd8c3a4cc22ecc647241116e625383fc879b048c93742398bb208e404c8beb24d24c242b086a909e20a2c9708c5f0c1e266c4cf927325664ca463c854109c216e40c88749059612040818113190603bc93788250f6604ac03881d9042a075a11cc5d904720a2e04c930117d508e66468c93133649a498485610d8649cc04c828b18da18d463c899f17d603bc1e6876b047242621e6cb2718be18ac20080a70bba3c2c0988edc8473062498486c324e649a42788753252e1dac9168113021216e411c84190e9212a409d813909ae0f3412a8cd907960f4496b8cff026e00ec1ce428b97d62c9c17d890519261d44646899b133e17a43a98b8d050a077c8d6863721321dac2a08c5f0bba17840538e0505160bca84cc5b9032207640e9803d02f922960e4874885471f2c17582a303fd176604c8beb27fe22949808c91191a324c63686350bb2317c20085f91f723edc45090988bb309ec0f0899b133e17649988611265245ea452cc9117d60bf46468c93171a46b49b38637112e317c05a82fd191a18dc44b8c5f18da030427f8f65246247e445285e907463f749df922718f14ffe4828c91191a2c9c2fd809917d60bf46498c6d246218d4172867510de1f2c7ee81ff05521d7a9fdc63327694fd60b28222a77f139c1f393bf07c94fce2b28626a7e3025c1d953df8036005406353c980d242c29a9c70926a54f063858780a77f0c9420150bba17611221e7c4e709ae0f3c226534384ae09f49a153b785360b1a9dac27b031240129d8c0cd1d5d1d963b281d0a75f3ddc76f80cf1d5d4eb613b8fd6a7533abc9d3cf0d022e3c8214ec757053a0bca9d2c5330a72197a9d0c0230532486a9c7d32919fe496a9c6c3a309ad33ce27e84ff19e54e2e2e68690a70f0bf4439485590aa18129bad375186d4e160a3814903a54dd61688c90a6cf4ec41338c8ca6b74abc6194bcf823a0352059c1630166088a5d9d35b179e18d45d9535b8c6e4fca9a9c4a321c94d26291921aa6873f5c56f533f80e2053c9b35321879a111298cc4ed231d46260e9918903b14c0616882d7191d4b561688c92a55f0b44646502997d640a46195297a4b648b6387876aa31f187c367876c8ed713b43b587690c1a187c8c7521f83220b2a2c4c5890a81475e31c83f4a3ab002406351ad86020c1464951a3a3ce0bb497f5189807a4992118c17f046145ee0c4915924b604e48f351218c664cfa88ac6330dde1dc215fc2bf0499438e0f08ffb043a010c0bdc55f02f5104614d86c5082108e611c9158846f3b4c3768f2c846708dc1728232a1730fec9d7506f891a134483b50498daa1b1467e50378daa1d2a341c68320f140a67eb8c16a00f012c8d14fed8ab61b927e4c6d50a812d0e10f821d008646da360c31906261112020c04300820ad235ecb4316b5145636085150d793e1e18192109eaf0bdc0ff4cfd8cb64d4a11ec75309e214147fb82930dfe3ff436e9287271619743bd4099847a1d4c04c8ffd26122d7c3698f570526235497f8189022604240b3813919f93d5e11e93090da64faa77fc2f704053b6ea13876c9cff3be476d80c91d5933f667e82c69a770ae402382b69a6f04f47fb86a6881704c420540138026002405b4a3d8dbe13a43b64a3180720f6a426c07701a9124627383e709a2113211ec0990526124437f8a3d147208f485a884d0eaa40dc1798d3d058e079c08493b72699213604c8293216a124437f8a3d147221340c492ff02ce0b1c09c811302123e1c67e81311a320ae2426c49128023242248c099052642d4248823d109a062497f8167058e04e40898109146233f667e853d0a661c8267ecce90e4214ec9c78bd299d314c42c69387004521369f5849181320a4c11e849119d24bfc13f813902760a4c0c482c70e0a1c3c37f884d056e0ae469d814702d234fc0998541274a3fdc517c5fb1cd1213614982c70e0a1c3c37f8fed0dae) (q (ReplayFast.packedGroup 6 0x1c449a15415a6923ac29ffc7390abe4ffca08c293056d503e0309124a7ff16f42e293ff17da0b6454a540d89ce0f9a566c4f9159a48a29ffc2d527fd50161548f2ea80315742af8f351e5e4c941b490091d1d4ffe2e285bd05a22aa27a6cf4d06b63d229f5c4031f654ece1de81fb16194e869b0936908423ae40d98f3aa6d34da47535343a6864e760cf8e8ea6873a1c753906706b63aaa263c4d1098e11127e5d3431f954e3e2e293758b86021a794c1b703663ca29b5c4e70889225601b8421055222529b4c1b31e5d225644a8322a6cf1c4483353619e6a06cc758535b82523a9c1ad935182423aac2398e8ca6930d7c9a2c11d1f5211cc7915011a0220c8a9a1cfc108423e7299ed0a10a294c9e03b8eb0a64b3cc41ad8f2ea53f136c27a878f24dd44be94f86270eb244ba98dc26d0f454c0e27c82f90a1a20dc41c8fdb1fba48a4145c7610dde0a2a980d2fd1dba20e47ee872927dd4b5e24a86b109ca1d3c20384f5248220dc41c88211fba10a43b0875d05c60edc3d652d585f209b42fd92190f454b1e369876ca58318d47e892af8cea21c441e52978c3241a293bc49f0a1d499643687ec82ef05dc0a88f3286f718341bd52478c3e1b6c3b6448989ea1224285522fa44e1aec9174f5d860a3b727accf5d06d60d947ac515f809e457a918c6d9267933ce27c8cf2a45b07a49934f65860a3d923e0c05b0f81481e7779206a3f3137c9634c4b893a125c62551758e2211d207fc4f923f2142a070c6d90d8203fc8ba80e10895455e7ee8ebc9ecf127c2458b549d7b0bfc3b04e838292455a73cc43b057139de5b080cd019639da66bc5970a81227e44f8e791d06033c75e45e787ba335a0f5c1eb0bcd3d767ae835f1ecd486e9b58eec9d2b3a6c749835d1d290d5629183549cf3032c0668e78a42713442638448959b2b3445551f9a42620da8f7c25b165d479627c9228a3ab098c1358b06a35b13e4181906aa30b1b6422650e5828e4392895c30320bd442e885940ca053019c814511789be137456440f7882603da885c1b7281d4176a06905c916f230c13188b6a18f13e42864fa7a18e3e5c1af8fa6a1cb052c10e50c786ca0dac7c7509989ba136c62d509389ba136c5d1505d9bee3584700905d1be941c626f84db14212d4617c8b508c5f1594317505d809e43aa814d18523693f260998ff727713e8e2ad855f056d3e1626f84db18fd3c2e24b848b18ed3c1680a87609deb137426d89cc916322c413588be9dbb13e482e4e89a7aa0ae415b81472771383627783de91db098c13588ec9a73051c69c4795866a003c2a040f7852a03da21bc56523c910c621b84308ebf1e543af4e05a5ca2e8a69cc14903a1345e7d18faf06ca3ab266bc56326d1323638a93b696630ef45984c3380c646c23c0d34d0f012f4609c80e49767127c24e8abc974f01940338d3c96b70bdc17c890e958b096c5c547f78fee2b12571c4df09ba319256fcffd273a0bca566c81b0a192b16562826104b629a2562caf504d229e2347c2f90d1e4fba53fc1a723c529be24f849718f9274e053927c920b137c26e84db19951a7e15c869f10df05147c2486d9036143a412c48b093e125c68847f784d6098c1388a6486df127403b836e8faf13d422e47cf8916127c64347c995ea0bfc5c94795955a0bfc534475f95562a8c8fa8aac8d8b1b147e44177a33605dc37683e28d9f13a483987688d7b18e477a46a38ad21b92329c18922b2479a2ecc16314fd132e275844681c71d5407142c185e60b0409f407b813201ec980934480f74c4c03d42eb80164752152c6210d9e1d9a151c6a72581091627f80c10bb108de12282cc842f13a42224175a2161ed203dc17500f64c6a0bac09902ea30cc03d8a9304ea085c93485e917d648cc60b4217813205d4619807b152609d461b86a317d505d60ba807b26a20264151875325c213c4934823703c20bcc2008f77042e04dc1758eaf174e0a94562431d85ea3f5a175c0df0076040493993ea854701ec9a88175046e0a8c9b0809926ea0b5417e8aa726862b32151d2af00f64d441518ba7054b0bd47eb93b28547026403d8175046e13bc9c980b503c24abc9a882a31af60bcc14c829b054a040402382211d1e188c37582a91d710a966bd8ffd016a39ec27783b503de106c0f98d371d120234757840306b20c9475380310fee0c72151c087222e00ec00a810f018a0184080813f04aa0c9426584cd09e618cc1f383e10bd20e4c4368675088a0b7c181886f0d521f5c648423780f64d44143865283e713ac057930283e3140c872417580f602645e887c902ea2c5417b902882eb1f2417a807b17a20a2404c81750f2a3cb40f88fd703e60b3c53741f382a22b320f8cadf02a22d6a0bac2f517a20c0c18387e91fba1f9c7ed82890ea202643e786bd1c1a07c457181511e5a491c11b91ef02ea07cc7c68f05054a0baa0f8cfdd1c1a17ec923875f05560a8c78281f102623b4a3e7c28917a2026456f8b5b1a72054466b92271e5a345c248d1ef02ee1bb4860817509211f2604c8beb00f62f4404c8aa7051232345938151248e17a42fd926919211e568f781770ecd194e3328bb31f1501ee04c807b25aa30e230ac047043501ee03d86150ca51c3e14c92fe8c2b0c0c30a827724d217a4918809905a2305a329c07b0132185413b8653186e) (ReplayFast.packedGroup 6 0x3c7484d8f0682831cf439c81f50b96056419b819b06b20da41ad834708e605047558fad039a154c2108515006e47143de904306460ed41ff43478e7a1ce40fa8159066e0d641a78347039a4d6a1a7c73d0e7207d40ac833706b60da47d68fbb17f23ae21a3c73d0e7207d40ac833706b60d1c0908f1e868f1c8c39e873903ea056419b84210aa60da40cd8347006e0aa48e281210f6a1eec7908e8d0cce21ec1a981cf0d7e3ba478d85190f050d1e1ac8587229e3a3a19bc3591f363f147d99415033607340e78f351f0200dc8e287b50cce0cdc2398fa90b061e0c09c8efc866f47143da86671e4643f402b8fa903020d4c113848e82b305641ac873d066e1e2401f8fb30242420c79043378e7a05641ac84731e423bac09093d082b30c4c0fa85cb06b201442c391c902b20d4c1a383370eae0bc43ac8da325a615043ca8e6f028e05241ea82211bba37cc12a8e6903f608b4475433786b2056419b815906b2161c2124347a3921cf4771835902b211cc0908ec2866f0d3c02887390b0e0cdc19a83d3079242fc1a3434f88e247fa0acd1c903ea066c39c873d069e10d40e681cf255211047738ed91d8a3b4c7728ec7055215540fb815923221ed2220c43503ea073c01f83590e7a1fe47c0812108811fe6841808100ba032c247cefd02423ba2220d0831e3510d639e805106b2123c0248337066a10d422083c90ff23ac46bd812109ae04ec74647f98252047472e8f230276135a1a7c1c9069e3ac409082c31d190d3e094811d05863c8a0fac73d03ea0d3c024803f091d1e267578fb306c63e92247c48f1d62049c745448f8252048c787444b9d0e06a49ce434f83ea00242c383590e7a0d3c819814182823e921a7c1f500a2161c1ac85d30e721cf4343868d069e00ec01c803d08960af4111848f26ce14543fc81af10bd123e0fa834f007201442c383590ba61a34343803d04461ce401d82bd0e7a112c00487890a2a123c3fc885f90be0a9c1548f1490bf2a3c53381f71f951fe67c08f6d06b63d823c4c58720650d3e2c3835903ea002439e85c3069e40cc2f5cf9306d23ea21a7ceab0e2247fa0fac7230e7a161c39c8051069e07d41ac85eb268a3ac22f5c35900a21c8c39e85870e720d3c0fa812926a107d61ac85d30cd6170c1898337066a106c1da85eb06c63ae475791c9255a46a43408e7b1d6a3a8475b81f90a9a176c302885f10c221ec3c681f51d1e051c0bd8179053e1afc10f869926dd17ae2e18eb11f6647248d48ee3019e3e022e1c5c31d620d7c7cd45c386b60d8c75341419f660cec0a04515a64a3cd2247c19f035e3d347a14485833e3d1a22ac02f0552057a1a7c359010d0d1e7f0834e859f084c8cd427384264e020a9c583214505067ca835b1f4901462e293750aba1cf40288f9b0e7a0144758873d0b8609b49a4805180a209b49ff855d0ab2157c2a187390e46050409481531d723a3c01b842105524cf48e241538aba04a4753414182823ad41b48f9c828304a42fd85f91d1e3ae47538421259e00dc808405184da15742af85c30e7a01449b4936106d24d0a028c73d0e7215642ae815300a23e6c18593ff0abe150c79a8fc51f8205040d7819f006e0aa42fc85eb0bf63e047a9815f0b621ed43de8fc30e22410c80483231f521ab42bd878480a3054c9ff855d0abe170c2a1873904e617ec1678fa11e5e50140d7819f1ec23d2482b8a310b620b0c77b8ed71f3e3c743888051005e40240af8f930f6a11541f7857b0ffe0d1a167c15327fe09cc2fd85f904da1ce439e871106b6150c8049401112a3eb2139c26d0aba15647ce835b0f123eaa0a9d38f02a62ac4136855f0e7a4d8424787111911054e39e87390b86157c2ae826d1562054c9d087f917ee0b3c0cf82730076458c7a68f5284e709b42ae87390e7a29143888c2f090a3e6c7e284271e1d054e39e87390abe157413681530a861c8c28a873d0e72170c1368ab102a61c8c3fc855d0abe150c139932517ea00ec8b1819f1e992fd62ae8a4508960b3c61247f98b86465a2dec03702bd09ce79a8f9b1f8a00dc15482728a2b4da49b083691d1e3ae401b82cf04e71454850815e82a74ffc13985c50b7a157c0f78bf51e720a2413693ff0b8a15742ac855f0b86150c39c873d0e46054c7bd8f5f1e520d6c74e8f690f131c44804415382a605442fe81fb1d261fe47ba87891eb53a4e0d98e931d3e1e2619187890a291fe676483231da21fe47be887b0a293b26764819f0072458c79f4ed186b60c8c3fc887b0a2a3dac8b88ed09e7309cc1448f2c97f3018c8204bf79e5e3cec2108f3497eb4ffc13985c50aba16f439c873d23263e047c684211ec12ac62ac926884db15642e1826d156249a462a4ab184da4ffc2e2855d0ab2170c39c873d17ea2afc83482a526322ad45358bf915612fd639e87390b8615642ae85c527fe09b41678bf525d60b6455f4bf597fe41a4152931917ee2c2c5fa8bf98bfa3f2a136d3ff0e72170c2af85bd0b8a504479c86ef0e221c2c5fc826d059e2b02136c6ef0e72170c2af85c527fe16f4a088f390e221c2c5fc826d059e2ada136c7390b86157c2de85590b8a4ffca088f390dde09b25fccc0115122fe4139925484db495412b826504da09cc53d90e314d53ce65f0870b18ae312445086351e720aa47e75255860613f492a8b50a687))))) (q (q (q (ReplayFast.packedGroup 6 0xdac2a48e3a9bc715241b591010836066c19a831f1bd6378c71dc04d030d378e06e80470eb2135426784c9028e378c6f88315047205a40804deb85de1bbc1634dbb86d615240cd87570ea615a46f585730b5a214c42890190cce4404882841b0dd60acc6dd4deb8ad20dac2a4875909aa1d5c26784c90ea6051c6f583150a8208e42b785ad10a640648808e6108360acc3754deb86d615243ab87531bc638ec1e9885320324404094841b1bd638c218fc1cb066a066c3ab87530eaa051c391872b0e6239cc2b486e30d46106c159849b08860c7c6d7836b22021fcc3338e6108de1c842b78593263a378a730c1231b7936be3ac84d5099e13247128e13062a08e2221c5491c550c7e19a81cb0e461cc473987570ea61a8c1598dbb06ca013c3958735033615d4081874d1c56370c6ab831e839736746d78443039638e639a87311cb1072e0e58d9d1b5e110c0cd8d931c6e151c0948e589c6f0d943e044439c6a110c2b587570ea61bac1598e358252048c6da4daf9b5e37ca6ddc1231b4d36be6ce81cb0ad61d5c3a98daf1b7610ec6f5c73b0dc536ee2e9856f033637ac1b28dbb22de46444284dbb824636ea6f5c365087a11a41c28e490a8e1cc43e04daf8396367419d85d30002166c0ec85991cea0d940278755111e228c2a285470cd608543328e6704f64a3c5cf4d9d800235ea0e5c56b062600043ac84d5099e13241778147039635a411c82c69b2f049c6ad41cb9c7a00042cd81d9039615ac189875909aa133c2648147047237cc73a804d00ee228a6c9c1291bcd23ae0948e308397174c18d866b042a072c6f18e35009a15143368e370b1a38ec447835906da11a4475843d024636ba0e5c5d30ad60c4c3ac84d5099e13240a382390b1e072c736866d1f99072e2e9858f0636364c7328ded0a8a0134447836d11d6072c0918db89b2719b40948e5503962e7e0918db697372e7c31a8b9a97f3009c2a292a697ef0ef48444bf588761b8a558cde51bc2378c9628dea951f04746e84a45809a223a10ac7590ea60852475ce311c36395c2c785d290f71d643a9866b0cda35cc10ac2151a7d218608e8dce90bf151433685a88ff3394c1b28d6e8f1338f43b5ce2b06be35ea2bec57d1ade38c41af8e1a8afb15f46b283631c2515f61ad83691ad1145621f86e2800300040e0833585de0b120e5c56b22d506063958e7480ab1d643aa885e800300041ac876a800300040e6819b0f12199c0e08de90396380402a8d9d044e014c0c04055839a07040e580011c02066c3c486671bd2015409c8dce80ab1d643aa8057237643a42b781810afa3982000c1c105de0b140e080010aee01542e1400183361e243338001227200040cd81c103961e243fc80550a2a0cd43cac75905e21d542c687950cd1145628a8a44866b07046f187890ffe37c487b8de70ed60e4c6f2405585de0704163886108e500060cd81c103961e243fc833510a64064333875909aa133c2648147000221ec02a83150b26436c11c85d30ad223ac6f38de1211e37ba475d0f90272366c6ca908f1b4101560cd81c103961e243fc866700aa04e447540558382378c02a8a458272364a475d0f900b6365a44acde500b638b243dc2ef03820b1a430c37d1bc9217e2c786688ff30bbc6ef82c70cce44dc6e390fd1bee11cc1be8df88f13072c0e081cd03361d4c3f988510f1238046ef857722de38242b4885f1c161fe46ff90910e7637d480e8549083644ec21f80351b511fe62bb91c10e6a37d487687f91c05217e2bb872b0b5a43b42a48e031bea1fe69548df88f2b04e41264789839a066c0e08851066a398a2f5c58d0cd1174e3ac8757028e0c4c2b585408afb08943344335807a1d6426a8757099e13240a38335062a14642b582390a8215bc2c7889122de15f439a872b1cb64244738457da0b639949648e468a330c543ac84d50eae133c26481470a3208e42a0856f0b1e15f47108e250e56416a2bec549226216b43958e6c8aa739948988e1e8a3315942b485190aee37ac6f7867321911466448916f1ccd0cd63ac87550a320cd42e1857d044a174c6f0855321e216348a145d39c7a29fc3e2880302a61144715805b0eaa15248788425111e19ac391907d1ce915f62be85c38aea15dc6f1457d8eb21d542be858d0cc219ac8788e2a8afb39d43aa872b0a2619ac33245539bc637846f8872b08490cd601e87590eae051c189856b0a8215bc2c68335112237ac9548de4866b0cd44488553222638d49548e2c8aa73f349548e4a866b22448b78553071a424419a8e6707aa392228cc5191bc638dc2be905b226245bc39a8e131c72424471845199cde15d482d8671226216ac2a285471c561c8c28c805b21d21f14401815308a21cd42a9838d0959154e72a92a91c8114666f787352122379a28ac7ff0cce43e46f6911d1bc5123e7198e1d06be35c2238c5490a8e388a220c1a700b60612041c061007a070404144358bf247e2212c54906ba430a1e9c5770b5906162bb8184857f0bb415f43538606137c980434f8c6e417a1a3c2ff0bf647e2136c5d704da161c2e943378056153c89d41f587264aea0accfef279e198a0a0c73d06b207d40ac8141066e07247a98f4d08e6048478b433782b20d6439e935b282a3e6a191c5c30bd63aaa0a0c73d0e7207d40ac833702820d649ad8121024e) (ReplayFast.packedGroup 6 0x141ac800105de123c6b88e33200e11a41b186a30ff10c7e002806d06b20004177859d1ad20d841ae8d6f063e35922cec00506b20004177836b06ca0db47098e31063f202c803406d86b20004043400586b201b4002800118650b3e00084d509924afc16783e480db06fc036835906da0c7c23581bd07dd11ae235872b099e0c540a384c90eb213542b582391ce911ae39187570eaa386c395846b1c490fbe18a833b00021d6426a84cf0992051c715919b0ad6401c2e9904508d207bc66b8239053e15bc2c783b5083616741f78e471cae39b421d8e6b0d361afc43b866721a60d446e943ef8ba615bc2b580010b3e16a442f866b0ce20fbc95f8e688b3f013482283b50002466c0f7885310a2216c333859f0b43176c33686048b3f0cec000859f1c8a4afc451459fa58a395486983511ba116765588ded0bb619b442a885e863f0c543ac84d5099e13240a3854319ae08e4159c2ef058d0016036816b06b200046b88d652336401c8228469000a16842a285470b3a167c6b98d770c3a1b6457340059ad60c7c0368d650ba6051c2b58cd71abe0d642b7816b1ae20acc42c86670356001489c431f828e01b46b2856b19ae357c0a185d30b1e35d4267831509921d6426a82391af215bc000835908d235ac96282b31ae621742ed87e30d3635dc8e7843b1ab6049c6b742b38ba6163c6ba9045076a00048cd81ef0ad605ac6b882f1258a21a410f8d7310f64442036c3150eb2135426784c905de051c1598cd704720c7c03682cc863f06fc1b583591af600048d842b386b2072e17791b300da01bc16241c3800202120dfce6302d7051c2af831e82d31d643aa858f1b260376342865e80974a948334001839603741ac902f01ba0acc0e581c3000235a4719836d06d638b4718804b1c2503761598e3d028e072c66b816902d615a42b285971a9623ac6ce81bf0386066c26484d301ba38047048e031bf221846a88bf890c31d643aa866b0cda197c70340dd828e072c66b816902d615a42b2806f0b2e352c4758d9d0386066c3ac875501ba21846f18a8e90c3066c0e581c31b3a051c66b85650ad223ac6a5859700de05ac0b480dd10c12a3e5478bf9023a37525fcc7310a26214c80c916d17f204746d281311afd037670a8e431c92391406e87310ce636c4289900b22d9385626484d31aa340f42228d509bc719ac33986711b7b197c7324d51a16e38d26a5c8eb1b3a0acc0e58e131c2a35262cb811d0252372c81e8e1a91d7367415981cb028e15ac66b8e2d009623aa06ec4c909a603748e9917299af1d643ab831519ad34fe26f930284331d643a98d3f0c4e08641da8d5900624b2a40bc4a512fd0ace00082b31af5012e0e581bf05de0e14025480b8d4611a2025c04b08d11a8e21e8e78809710ec21e82b900950ace15981cb0386398a1f7c7590ea6380c9688df88567072c15981910ba50ace1f783650aea013c0e5819b0e9a202c015915f0566355472c8123023a375440b87230e5639c42378de28567072c0cd86a3056628ce8af802b06ca15d4027874d024604746a58da5058636f43958817884a43ac429885120321ffc6cc92cb25621384203842d074a13ec8dc46a38ad21d5c3a986a30dd61c8c20d842520163662405c3ef1c4604a4091811d1c3636b46e5843f20710fbe1b28575009e072c0df819b101645bc42887ff214a1d643aa811d1b960b0c09c917b0322365433483ef1c41202e0cd81cb1c760d942ba804f037e00ac8af8d99259645b420e8e6110a21ffc95890a510160e9427d84e10836072c0df81c30e9a047440b8d511b52371c3d6804701ba20dc08085090131205e08e80cf102e352c0988d48902f0e9427d84e10d521d3426090131fea1bbc3a1480b86ca15d402787ff214a0e9495884fb08a2138420d8547061a1d34398811d102e13048098a331fea1a6c4054a33895637fa405c0cf019a202a40bc4ab1aa5202e1d287ad0f56202c41b8817078a142490485db14661e126f1c7570eaa378a730c57522dd38ee1b285752032214c8b74de38b2a1c826d3c35d22d911ae2c9846b0e411cbe711872f1c3536662a4836b2201228e6fc90f921d2228a025c04b2181228e7238e2d229a3662025c04b05e2228a6c9c75905e21d542c7914d049a19a2451d1dd2556087a19ac7570eaa1c8422885c28397072c73182ef066a161c16347398de639d219ac1470abe0c7c6ce83350eb21d5c2e985411c7a0bbc1638e2b06be132426988a30e721cf42e78445137639742108e72914738ac1af819b0eae1d54390845108de364c2e1d0d702a516262378720863f1d643ab83150b11072e6ce81cb0002166c0ec83350206066c3a6831f0b860c342ba804f06ca228c015854922be1094875885310a2215c09190190cce1ffc8809089068a106c2708407074a13ec6dd84c10f56404c41c84610a1244146d3804701ba02640804dbb825a04bc6a781430f0d228e1b285751bc2228c6f185129147013c2ba88510cce44e22e1c31f039600042cd81d9066a066c0a385c31bc2384c0268dbb220a199c42888a306da38541a88e1a842b1a2c10a48a38aee228c6f1d0ed0cd6085470f4dbb9c2638946d784730a860d640c345c3863e0cd40cd854906d637ac6dd901910a616b41e985c306ae37c26ddc19b063e36ec1b58de31c7637bc8b68da69c77)) (q (ReplayFast.packedGroup 6 0x50e01e839321b9000e001806d000a1d643aa8e631cde38ac2a4817b1cd2050c0fa8e0f0ce6199432f82250b2211046f941f582f639a43aa88a10a92001400081f5233236441de92cb0fe640643ff88531092430c6eb8273063e3bc46f9431f835a451c6bd42738eb21d5c008803d213a35ec0d68df283eb0004012803102f206de1098d9082f7152400280010eb21d4c3aa92c30aca08543138d911c1e0ed401890890fe6199c0658da3087219946f9822514fd000e03280030ce219b40d28e0e800701b40328e5d000a00040018143196e2b9c1c99406800701b437780030e8503867398e2b1b4e370a001c723067601b4001852300ca397437786330b3215fc00280010eb21d4c35491cf1c56370c2a480350b4e214c42890190ffe422442483b51bae189c0358e69077a36440fa9407146635ea042c03d07264582032c06d1cc5000e03687590eae051c0bd80030a8242a40328e630afe0c340028755028602142a280e082871bbc0c040858002473c036833b010a050c0db8215173d02160088084836f000413940658002051c3ab87590a820044854857f00da0cec18680050eaa0194731847101c206dc04282739ae608540a141b78eaa0014186857f00da019423881b701c319b40708a49094a27020dbc001067601b403280710286069610a8e6882871d5488588d911ce19c431a905c810b0e4c042400380da15940018e690cda398a001c06d0ad201942b285430afe00140018e5f0b4e21443ff8849223a374409c8d9e800701b40bd856900ca150c2bf830d000a00042ed80031c3a388c2d3869b10a621443fd87ff028626fc46b8849223a37841c98dcb1b2a4a8c11f910a8007176c036817b0ad201942a1857f061a001400186ef0e861d4c65b8a471a86128468d8e631ce61ab48ad40659cc61c9473940038ad2150c0bd806d000a000473185db0afe0c343aa85a710a21ffc4318849223a000c3c2869b1baa368403281a50dea32e48be8aeb072608946bb8199035a37ba0d2ccad25620e4c6bb40038afe169c429901900064b2c1da840082f715fc377806d06760c3400284cf09a6394c70d84750a9205ec2b285691caa396433685db0d361c942d388530ff61d1c523417b8a920014000875909aa1d5c26784c90ea61d5426981470a82038472a92c3042a189c9798dff076a00c4338908914a6287c80c86f322fd038633685db115e294c50f86f30dea456a036c31f07220f7c2af80010eb21d5c177814704e6069437780e10d2a01b40bd8e590e5206dc46e854107ff162c163417b863e0e4413981a507be03842af869500da133c19d84d30dde11d400084530e5a06dc56d406d89a6132422284cf06761bbc23a8df51bfe01b470440e1899e0cec26986ef08ea157c00087590eae13240a385c90b6e1504854801f002205ec07083ff1bea37fc2298a01084610846d491cf1c110696139831f07220f7c2af80010eb21d5c0a381a50b9216dc2a083ff0baf04a46ff43ff836e0cd646c827711850696139831f07220f7c002833506761d5c267875509a637d471285871fe606946f04335863e0e4426984c90abe1a54222827307be0cec00280010eb20bc43ab84cf0eaa051c73a85871fe615042e88681049e175c1ff8def1c1206960d283348baf37fc6f381a5116d0ffe2108733141909ce18f839107be157c186800109921d4c26982150d1a0ffc84685d10f7215bc2c385d70d2a111435185db04e61e243788e251ce2396c6f884212616050c68d8d1d15fe1fca3c4c54f0a9a388a378c5db099e0cec269858708ea15bc3aa8e5d061a114c4238d2b1a5e286c40186f1105d1a8e26984c9088a133c19d84751cce387c72a806d1f9909ce18f839109a613242af8695088a0f7c10a80010d1a42342e885870bae15bc3dc8273061a176c3518e231c363784712854d0286211c34d92148d4739742af868d000217442b786a31ce51c9e0d491048d471d4c3aa842126161fcc3ff91db0c6a33342fc8d248d2b00043ab8753239e126c37145d7800a00047108e571cca39b4015854f108e200480c908f22d2167e73591cf1b710ffe139868d042a0c7c1c883df0abe00043ac87570992051c2db85412152007c008817b01c2167c2eb83ff0d2a1a8c03a88cc8d471d4c2fc807511c11a563ac87551b79175e00087530eaa277c5318a170bf2387c72a8423084217566db91cf1ccd167e03a88d88b3b0ef497943ff8c6a0ffa247ce2b1cba43fc73943ff80ea233a18fc3df0b3a0c7c346827307fd0c7e000855f063e00143ac82f10eae051c03a88c90a82383c2c5824f091e37ca2cec0010abe0c7c737457d8afa18e43238cb88afb32a431b8ca6891f08a453d43df80023fe46bd406d88421c9c2298d10800b0d640368005208a167218fc58523bd09ce1ef800109aa132410a827307cd0016036800506b20c7c234878887bf000426a84c907c24b0c1ef431f80da00143c4857d063e00048e7806d000a0d642e990fb0b0e167c1eb848f0e8a175a2cfc6a31c5915f618f855f06b200042be85d70baa161424792c32702084c2cf91c90d291a8e6b583631c81167e036859d800a1e22247c00109aa1324247919b07c21a1c1f3457d863e01b400280010992134c2ce9007221e15f22cec2ef0db20ae2247c2f109aa132430e83e50d1a087a18fc31f00da) (ReplayFast.packedGroup 6 0x5ac01280031c2637dc6b485710cda1514002800105de06f48788853203200d46c2821308161bb20b5c003024a38f2042ce5100ca0214092c03d00c60df40e140859ca201942b880250cda151400280851aca06ec2d588510cce04946a48de0824b08a41f44085824a001412b859b221644c4428886310a6406472880650ae2009433685db0c66000417884c909a60cdc881816b1ab619348e7817122fa02141bc844482e3095c2f4869115a5049600282570b36442c898885110c6214c80c8e5100ca15c4012866d0bb60004178812502d645f4326808506f235bc3f884211ab6473c6bb416b844a08a48df8d5e824b0014898885110c6214c80c830b1ca201942b880250cda176c2a2800300021d343aa802b25960edc1dd80cd024a238c8be86490f0a2b94112822909ee0fcc20491bf1a9e1f7a092c001000a3944032812506f205a60948e5c824b095c1788ab3010b18cc323902f049e29ea032c0031c7900960018e3d000205ac0128e5f258608546c58e01019e01946b84025862a1d643ab8147004a163c2a085651cd101be8178168804b06940a3802500de335c2b2902f06fa0212037c00100de377c0d6806502f501be00081a70376357c032c37d1865009603780651c1e00040128e65258610dc6c780cf1ae9009600280012262214c80c8025024a00ac0188d7322e23632092c025000a000409281790ad2399c8478e5506f2072a092c4c9008e010c09b4025800a00049258125004a4b32037c003000a000417881471c3e38846fa856519ae36bc6f0824f0e5608a44028a7b009a0df46b24065800a051c0328e0f0aa6159466b851880cb383c428866710a640640028001028e019473292c30aca363c66b80311bda434c6e983511cae1fc4847859e80cb214c80c8549000a00042b8867100de2aec1bc837d02e215940328219076a00ac8444171800239546b987f122ee1752037c6710ae2214c80c8549062a0014000875905e213543ab84cf09921d4c0a3806f0b2608e4915856902de087c73391711ae645dc8808e5508360de40a1406f90a2199c0fa831500020bc43ab84cf09a6051c8df859700de335c9158171205e409c10f920706f20c7e086847883eb0bc41278005000237cc11483e914f60df46bd41258eb21d4c317406d8be21e12032c7590ea64fca027c5f11fb1000e0018e50806b00c45fb4003800a00040018481006a01942ba804f239e07d4391806d22be41fc19088511ab61ffc01e8575072501b602780030002473c6d6806d0236372a036c04f000600048e78dad234e04946b2404f80ca15d401a8003090201b419d800508e20c7c39785ad10a21ffc89a8dcb07be013c96d8d6487bf120426984c9088a001400083df15690e4e89a91471b490c7e03280350006457c2ba8005063e10846bb8735009e41fc6ea88510ffe44d218fc0650006120426984c9088a00d4036800109021cd43a58ad4806b01b401a8e6283eb15a434a40859ae606ec701403580da000c240833b006a0e7c002800109aa13240de81ab03721cd48858d651abe05ec10a80850ad2473c8cc849b1ab60f9c6ac8423077a3282042cd6509020cec1cf84c909a611146bb8421024232ac6ae82c30e8d00d6001806d006a04840278dce806b00d40908002806b00d401e8001228e06ac6e2404f807a00048a3403580c200f4000807e800700140008003006a01940278e1b1cb61cc404281bd035606e46b78de71bfe165410a85b122a6395472b921b1b3502163988d530a8e15d43a6916f10a6214480c87ff1b4e07d46da8d6f0f8246346f3404f80ca00d40018005010a0e4c18f8d7b0a8e15d48b7885310a2215c80c87ff009e39d218fc085072601b4a0340e187d61eb2027ce2b009e0c343a6811d03ea00ac6a682c31b750216032806d010a06aca03859d1be5021603280350e62355c71585470aea1aa4001800500021d343a9875505de16b455f8ac11572214c42884df1eba40643ff8a7b01c207d40238d7b216a020201ac0650886000c00280010e9a16dc42988512032199c3ff8e5d006a3554711831f03ea35dc87e80851bdd07d62ba802b2202047495891db2112101c27d83a509c220a201ac003000a00040a38569239e157c01a8e251b5a07d41c981231ac907d63ff86670eb21d5c3aa88c9158215042ca858d1bc23884853864723c500d600091cf0ad200143ab87530cbe1b8c20d913b1b3200d40fa465f8e7639d2041c00109aa133c26484d3042a020a2dbce5d0aea001400087570ea639cc2b491cf0abe16b439186e3083638ac6e1803522761fcc33381231af643f40428df28abf000c00081bd0356157c00091cf0b3a35e46ad82c3023235722cec00101090c7e0de81ab1aee0c7c6f7455fa33e357a0fad19f1ab5050e55f8ab50d762a22041ce5523321672001c0030cd615fc036833b000a000471581431ca61cac2a481f50b4e379c42887ff109237342af85b7037a020c6b745b79ca61cac37787491579157e00083dfa34e0e7a0a1c0651c56000c1ef85490cd615fc002872b03ea06f42d388510ffe21240a18d7a87bf00142bf866b21e221443ff88490a9207d41ef911d1bae09ce09c8da2828700040a1827287bf00047378dd71be61a140a184391c1e35ec0668da2863f0e4c0414273810a37120fac05b111d05ee6b982151ac1))) (q (q (ReplayFast.packedGroup 6 0xeee3aa897912de14c429d87210e7225821c4c001055237721c2c0011bba0e14253838907260aa44a84393862a38f41898019002202043b5438980020bbc15b438580020bbc155c2ab056e2572155c0011bba0084008829f055604046e1437d862638ac18c84451cba1084502849f0916283410c8a0086db0c5c18c8e7309ad0da63429078861313bc05a83e6834b069424b8a10834b0c6424f92ef14ad013e02784f1135d013e4cf84ef009e06942458998834b130c277804f034a08644d441a5893e267a027c04f134a1d6c29b8529130e189c2fc8fc0809f013c09a81a4809f267c2758993092e07d44bf84eb09e213bc4c3899f135e263c27b83690b921c8c1d289930cd622b426c8509107220344108fdd009e0c241de908a861307d418a830906263e5c1df84291f1e15d42ff85f10812456a027c4d9133e07d44bf84f1135e263c27b85091072203441b85c90e4613bc4c383a50e9e13ac4c9866b115a0c5418483130d6e1aec356894d06da3e5c1df8f8f0aea013c2d3436d89b21324261853f0032007c20e84270f5a3f246d94369935e264c4cf85290a760c4c4d486e3092a1ac49208f9910720ef490041a589e213ac0d289af1326267c294853b13521b8c24a86b11dc1069618984eb132606946c18d87084604cc6be41a589de261c4c783a5133e13dc27889af0e9e13ac4c981f512fe136426183130266069424b88371daa3b043d6436393be48e448c4229845227543018908845317e42fd88fa83eb07d4114435190da227211cc02100220c4c18c823902010c8e89f842a86433e9c1b1836d06d23e42167c35b06c23a9210bc6d1042d08e62758444842f0c4c18c821684530c4c18a832284330c5418c9174842b0d6c75441f586b2072e00c80110101070e41c850e837f0c547b6835f1d4106f613e8ffa83774d3c4db41b784ca41320bdc4f302f50696286817b862a0c6427a84f709f2279c4fe84a5256d05c613385a482d7173c03f41698132259a093c49f0916289206ec497093e2832042c497142d020e24b89ba80df148c296862a80db08a40c140659eb23a5201ac2ff0bf6137c3b140058a9e00d2001c0372275000626984cf0eae1d64000800500060c4c8cd856b0ba603740368e41010601bc20d8469239a0b3c6fc81711c8606e40428597213a16547168e470866392c23a867100c90216042847d025235aa042cde5037238b444a9113100a392c2c68e4680df01b400185d305de01bc0b58e4280df01b406e8e41000201bc8e781271b6101be036808301ba390400185d30ade0004803829f000a39242a3806f1c8e05a48b78eed03720214722416980da001400185d30002401c14f80831c92151c42988790d7e1a6c72585930b2a379444a81258356061a037c58f0b221634716889500de392a041c0dd00da390400185d30e5a1cd472585871c8501b60928083000201b48e780dd1c6a365a092c00100060e24043408381ba3972036c0dd000601b42348389070e04940008003233601b48e683d705e20f5410f825708d20fec1da8373070e0e2406e81ef0ba615ac18980050eb21d5c26784d302d235dc6b78d6902f61cc404181ab1abe42742ca8d750e8e11d46bc887b08a634aa041cd770a8e1cc46b7856f099e134c8b7808310a6163442d85a11ae905a6001806d239a0f5c06e81291b1204740648dcd0272366a041c74708ea2b5456d848315c101b600181a506e60e1c1c480dd0ba600140368595010638e40b48d771ad2357c2a381ab0f8105a60de8595025239647188de70a8e38da041c0dd024901b600181a506e60e1c1c48001200e037426784d320a611d4092808300da442c56d81691af235bc2298d6880db095c06e80010006401c0d2838720a60c941b983890836020c0b484cf01ba134c23a80030ba615bc0009007053e1d4c0bd8d771af235bc6b485450d360c3422986bf19a22884698806d10ed069600080dd010e05c40928001010e03740028d7b025239640de87310e962af20b8c0030ba60bbc0b5c58707fd049672981291ae103760008003200e0bbc72883851015021695f8df881071cac39a8e5a80df1a6c87b8f830d7d01962298ad88097127c1a94025844a0152001c065037e394401280031c7a04946bd402580ca020c72880250a8a02141bc806f06f20014177816b207a012c16240858106394404280dd0252395a0b5c5970b2637b45228e6c81bb1d643aa858f01b902160418e51010a15dc2b981291bce396c08e82c31b9902162cd8071221600942a28005010a406442985ab21da19cc43085931efd021618a80050eb21d5c0a381291cae163c2a08569091d020e72880250a8a166c00280010bb615c4042816b02e2020c6fa8d6122160c2c0d2811d1b8e175c3aa837908da2b044628473156e1fec37a8e0a81073944042817102d615c4012866d0a8a001400087531af6069480c81bb010612041bc81bd157e070c01580352596180c0db8a6a838711ac1f74083804a15140018005028e06f42d588510cce020c711856919ae36bc3938de08107001401592cb025239642b4808283773944012816b1af6069400281bb0d52406424741bb9ca2009404281710ae205ac6bd81a52032176c2a2800500021d4c24083790e6206f41f78abf118a231c9968336834b15c43368545000a214c0de85aa82e3) (ReplayFast.packedGroup 6 0x17569118f6513d9174e13383052409169e13a937c8b4b00ac83c45a189f2488a1a7c305069d14fe93d8508810712040fa80828a2b1ac475e449b89d60c5c189831909be0bfc75e87630d5217a499b844c888b137c75e444189f213d45164421911600d21dbc0b924f9068e27c81a28727137c286436d9dbe3abc0648efa86c70e9418ac3050c8e030496e41ad9d7a1aa40d642ab91161d8a145c2f10b4d084e31b863512590736271840701de48ba0d6c2ab06d901e67fb82f10002086a015c169005601e426e846b035a261a03cc02b0c6601e427c912b0a1a261c41b83b72832407c05c9209131d072e0108011003e13c49f4939524e604045ae41ad835a01e401583930c66072c77a912a839713e418187771156206c2878481093e085c0e5417b8a2a0ad203cc1ad072626dc14581ad072600ac4ef84dd02f618cc28688371072407c40682131eee27f41d283f500f21a5c2f480cb251501e631981ad072600ac4ef807913fa0e9414584dd0a1a20dc80f83f502f6084c7bb88391fba19ec1b181e1276209c410e81cd11cd084e14581ad072600ac4ef84dd0a1a20e47ee817b004200640088313003e19fc7db8363077609f4140821311ce3a0c03f844a851706b41c981a282f706b41c9828b02f6068e27b89fc82f706b41c9802b051626dc0bd867d062a1a1434086330a1a20e47ee836303460c044a381b983c2169c7f841a3936e14c400c92690b420be43b0906b0d5247dc000816111ce47440dc81a31ea90d8e1b1926914c50ede3a88633106e20e47ed901f0eee1dc41738303130e26644c783a522120fc2145c4f90ea200ac0d6867d062a18cc895905f0a1a261c173883710723f6c80f8771131e0e941fa83f10f5602e422b9419133105ee0bd802b035a0e4c319828b03950c56934846a8397275c4d481cb14b90a2e0d6867d0056127c28788391fba0a2c4c3894d09ba20cc93489ae82f706b433e817b051749a40d6802b072618cc235912b05a225e20e5c4dd225505ee0e5817b090226bc015846b035a1a041c98633136e13e482f850d05be20dc41c8fdb1fba0a2c3b8417b929a00ac0e5846b035a1a041c9863302f626bc4db82fd09f2141c41b88391fb63f743b887610dde1aa42dc874082f700ac0e581ad0cfa1a042948021002214ec3758101132611ac18a831301de36fc7838f091e223c4c6e08f1506ba1aec20e89c513b205ec1db41cb835a06fe33e926880f306b41c985370a6219a2015c3b5035a0e4c33585370a620c5418b8313093613bc03c8e0d07c219fc7ca8fa51eee3ed42d285750a92108479992c3033646f40158eaf038219a47a88225088101e627781ad09360c2418b831307f619f41f381ad0a6214dc1c98669035a19f49348685072618cc18a8313037e01e448c89b7138e09ac0e5806480f3137c04e853f0042004427c905f0a1a0c0c41b883d11f225fc7ed87a50ee201e41c48d370dde194c46141bf862624444e289af04d6072c0df8f608843152401b81b1237908a626f876305f20bfc47c41ad884206b49e987550a0a11141ef82290b2f10047db4421a7a606b421085370a52165c31545d189ee14222cfc26f0b6108a61148a4d122217f44ec459d862e0c4ca064241822612aa0d6c1ad27a61d542cf41ad8b3a4f4c98985370a6214a418a801900220c4c331824104f63d442e8807f0b4a3ed41ce8eaf035a23222ced3d30b3a14fc29b85310a522d7c313866327a614143aa831924da3fea2dbc301060d16c6957850e8b4f000410e45a5862a0c4c7ca8fa506ba3ed22d0c9af2256298a2cfc4010a0a11122cec317062613bc05a83e08b2f13b4314439b89d61b020b5c531062a0064008831326c605ac1cd456b85f20f1a2afc4971411153e2008fb2876f0edc8c3449b862e0c4c340867b1c190e4e9898392886f4a2c1ebc509101e20f21c9c53f16be10dc24d846b07ae275c4ec842109d6273424a92e5113a206c1c943d788d6126c21092f520f213ac319855f09ee0e9428688371072210c80f8fdd0f2e0fd42a7849f07ae4b94060894087af0f5c508455f93e227dc4f1849506a24b922a9c0fd0899153e294853b0dc61d5452b8a0d2472489c486896f05263fc449e904d04be483446e440b81fa102a2a2c793107a142228cc0ef253d126e24d85310032004400f84210a32263c461804f09de4bd40638929033244b413080c1026a451c5b08e7d07220ff228cc421009e12044c784f70936230c26c8509107220f440687a5131e095c27784f1130e26bc8e388f904fa4dfc49444cb906e143a24dd3131352263c27b849f0842136409a84ef09e213ac2848987135e264c41c86b11fba1f94845883311f217a49f1894c891f04f412844718b9a0202235c4df09ba2762234c0c1241111162778ff68887139c226443789de10863aa893482d310840b44309862e0c4c30e830888671bbc8da442782024e4a211c61b261d1086168899e88170c4c18c84eb23091026189831909950ffe276923487df0a4ca0d43e986260c6436f84e908990f7e3a984f11fed0f5e497899324ca4d3a1ddcf95077a3b7a1c9c50b09ee27221c2c5cb0e850aae7fb83131c560004177802100220aac20d84271b860adc080437d86063b72155c37d00020bbc1c282aa87130d641c94385870a000417782b707120eec250839312a1)) (q (ReplayFast.packedGroup 6 0xd841ad8e511cc638ac8e492a91b22056c734408382fe0aca036c17f0f2900960008ddd035e009471e85830f0609ca012c0011bba06bc2398e750b0201b40c180251cdd01e603c8087039e398c04180851cba0d9c8918e2a810b020c04381cf1cc646846f9807900023774177911b1b8642043da8667226e375c841803f1c560d7471e90db058d020e04381cf1cc646846f9808300f200046ee82ef002a00240318e3d06ba0d8487e8e2b1cba1f0c87a87b7056e42046e1843d0201020e72880011bba0bc426a84c905de066c0419409033e370c15a8df3054e28c403092b91b224674734822107ce4ecc71540799ca200046ee8085033650240cf8df31462018495c919d00f102160008ddd05de02146f981c507b600ec6e182b523850216728817f010a398c0e7868d1bd609b473a4085800237742a58577010a397439a85ad10a621443db8667210244dc6e1909b1bad02162bb80011bba152c3ab87530eaa0bbc0428dc3056a42043da87b70cce214c89b916f07a6375c7398723030211bc85e85230e410216267803b2236420c7664083833600046ee81b3033e35eca078df280f338ac73480011bba0bc426a84c91b2208841f381fb1661013e13b906a805700ac16b82d1155500ae54382db152d007e13587a2803313f43a8840709b6141c41b8fdb104e1dd43b8845d05ce0382008c1690032013c0088481003e0e6c06e8083047200ac03c90712626021418184f90a1a20dc7ed922920d61bbc13b855f024f17243a3407985f20bd44b9404f8022120400f839b01ba4c4c04284f90032013c27881cb0eda17a42af8277246601e428684db13c501e627c8837107a3f6c438922900f21bbc933407984ee19e2027c019002203749898085060613e40418481034a41c417c804f2606173c83582710669013e00880dd26260214041801909021724981402b89e20f7c0e5876d026e140c9b2816a803f0044240801f0056037407e840880571aa400c801109024c4c36986d9034a021483884f9204a4fba00fc02b002212042458497003e0f7c10b85031401007e01586a9003d00ae00885290a76049c372850307bd007e00c801f05a225ca00fd3130032004424084df27de227440d850d09e6086422040198022120433e848b092e4c4c4cc8993136e10bc10b839b09f225344d786a905fa137c8128760802314dc00f80110e4600642eb82dd0c5e0a4c03c802b056e4834000909f027607b47fb92ff0482013a03cc0110e46175c00c829300f226bc1ef813b8e4614c429d85a50a061c8409d82c880f31aa400887230bae006414982dd0c5e14a429d875b09be1b8c07e85a5056a068c0b0883922ae23e2015c313063213ac2a94021814e4a2a00cc2db002300844d49313136e13e40dd89af09be068c41b88391fb63f7400884c909d613bc4c98987244e21044a688f9136e3fc43294011804226a498981bb135e137c0d188391fba20dc7ed89b7062e0c4c00889a5003201e47fb898f1eca24a401588f9045248e42f489871c1a0fec4bf81f5093612a2015c02b03c209f42474079804226a400889a5262606ec4d784df034620e47ee880d106e26dc2678079099e137c0d688f880f33fdc7ed8309130e194c13e8079051602742f4928b131d004698981bb135e137c0d188371fb626dc27c8347244623e40088928803300642818ff6803339741c48816802319ac015801900224ed403f88c300ea192475b41bb89e20f7c0e589a5262626dc27c850f106e3f6c91189290056140c4cc8649037617a42d8827504de230c9da88f883771db483492c70d52264c28c894c804300840dd875304264c4c27881cb14a609dc28788390f960b4416c897911ce1b4c96382930bd2483448c82f7285506ee01081bb0427169452e41bba626298c26f81a3106e210c41387970376251c16882d912f2239c20582930312285c97f93f920a2040c51686ef2579068e0d1850a80430fa41818021042611ae13592650f45084e2358911084e084c476446b8396132c7ed866c839747ec0e542138606137c2138edd04e21bbc45982d10312414447840218042095c13b826304e2084c28788391fba11ac45b89411272137c17c93ef0ec61aa42f482d126462482235c8391fba15ac47084df05f21d8c2f482d105161672109c303042600ac9ca93b511b100861f48303004211ac109850f10861e5c18382f50ea60b642b5859d9fe222ea2b5c02b276911ae213894100560b649da88e0884f0c0c27c84df0ad5084e27c93951272143c41b8fdb04261dda010c30309f21754235802101fe0f1c31b82f5272a25aa010c021002213742ce84271de9167627c90690bd2186c31285d313a911ae18184f90d02137c2359071061202d42ce8a4d0bd248122eac5d50d0211ac92490708d030c0c27c80ff078e191c17c89f68bab13e49f3850f106e3f6c2ea43e98d02295c3a983e9141a136c97e88371fb61a5417a82f712de24347f8893d1eca27c234ac68114ae0fa450684db0ea60c0c27c83c704c609ac2eb893d1fe22432340c30309f200ac26f82f9078e098c138826b127a23749da890c87d30fa42eb467d893e26a21f4c0fd07d119c62f492688cdb24247c388fc8cbf1c4492d4653931e3d944944649934a26dc31a898e8c5f230c16d88dc8baf175c4d482d112dd175e16d82d71299) (q (ReplayFast.packedGroup 6 0xfd440e8797155a0c04131830705c21f6a02ac58b04ae43940418055044e095c0a38149001e005c1318271116a15040e8422784c6167449b41758ea60bca02ac2570106162c29c852b001e005c492862f0b5602d43138261117e175c04085cd1ffa1d544d9813100aa191c4c54055829237cc4928261002e051c00e82271bba368c7318dc31cde01542a580331c7a05d4842462f8b16052c0a382570435175e0a4814703aa1734343897b00ee3aba041c58b044a14e4299852b0292052c29e814d028e095c2d590e5043602d4313866b049e0934109867b000637740418e631be60d642a58139030a015c6eb45d589ee41aa2d5c7531ff9169627c85d28b3b09dc13389248b17095c1c185828b1320f47e84583916209c413488f48b030c0c18089428afb137c1ed45778d721abc290457584421a2c10d457380ee0dc22b5c77b048644b22b3c14d028e0aea2afd0150911157626f93ee8ab73f74928455389be142a29bcfdb09f21dda298c4df0fda206c7e889f88a53125c19a439789be1a3a1cac7551ff90e0e9c28149029605342a9838312f6173429891e7071f04e416243838aa614a469c9385033605240a382db138617341cb838f07060e5429b8f631e8243f42e187c31e663dbc7ad9019090e3a122a9cd39001e005c893454789e204da29bc537134209bc47a44858292051c2428f2c81bb0fec9af40838292051c06e80831bb5150623893848a77189c110453784d609dc48345319342249413385390a66005c00e80c70cc6262c06086bc8a5305240078017028e1d949c245198b9e1d1a288c6d11fc113ce2809352884709f421144cf8c0e1dfc261901a8997062482840cf96c239dc74080cf1d750c8603a827501ad0b3e06a927b0a1908561908d17042a0b3c751449b84a23bbc10b448f8c4a4cc2239c74f09c61eaa237c4fb067a0fda1bdc1e906f5114e1d287a5101e1e4c06883c107e601c418d833b073d110680a9240884b49ec06a440b8916142a204c4f506690c7e20b831e87d3006c00a831287bf1c64389816887b70be490c830687a713c4102c0fb04090e6e26d888b244d0e26180836784c641aa1b2c5e920d101362f4811a805300a40d0804d0fde44e21b0c20f05e50d6e018913a837714b4149852f0a4606ea152d2b3054a406c3078168866b136c2854319880e13d422f42ef85de1d4c00082b50dd50c5e9d18720808b01142f383390ace1db2049c5df01260eca008c0110f010c4e0088e88861300449b842c380224f52151c01105450ace0088ade85570044367428380224ee2139c0110d8909b60088cfe84830044141423980223462114c01119f908660089048842f00443534213802246020fbc011273507d600892de839f00449f241cb80224d320e4c011240d071e0088706838b004491541bb80224cca0d9c0110cad06c60089328835f004493c41ad80224a6a0d3c01125110696008851083470044950419d80224a1a0c0c011205505ee00890aa82d700448394089802202220b4c0110a81008e008802282b715dc02681b3227215dc2a581b300521f0c33387b710a2057416b85ac827715cc2a390e0825324ec16d8924824710f4827412189be13e476e850b05be3c1208dc4df09f20aaa070c4e3245d037600081b1034e3762042c7570ea6159c5fa4083836206746f4407980f2020c5e386351799020e32386391a5d01e667d8bb10c6e33d2036c57d17362e5a012c11b1bad000e0368085002201b40a48003000237743ac82f10eae0bbc0128e630b16150403c855b0aba15647d181c71ce61dac7348e0f043a0aa40fb8b0a804b000c6bd80250aea00046ee854b000635ec1b2806d036600a41618181218604a4091885310a239746e187b70ffe47149588e7308a210fc254406d800237740018d7b036600a43aa82ef1be60b1c16284731c7a43f43e187b7238a04a47398e5d00da11bc0ae911f0a96398a03cc0011bba000c6bd81b305de156c2ae8fa31ce61dac1548a88804b04746eb400385de000c030805f0589000e26482ef004a000c03c873d058e0b240e490dd224a28fa03cc025000603740008ddd00f2383c0d784c90ea60bbc26980831ce60adc07088850392449454c8a97089a425a070c7570eaa0bbc16382c50b0e1622041c0010eae1d4c177808281bb00046ee87570ea60a7c1548e730e7e3fb2041c55b02f63fb2001c0250106000c036c0011bba1d4c14f82a9054e39cc6e1873b23d1000e73180250106436c71e8575000237742a580791c1e06bc3a980dd00da4244715803706ba05743de87b72086214c00190890b56224420d83b50cd6439c734406d9cc6009404190db1c7a15d403c8e0f1ce61cc403640dd9cc6009404190db1c7a15d403c8e0f0e4601b2042d02f1c79020e17782c71cc639d42b9818100f2383c8178e3d00db39440008ddd0a9606bc03687b710a616a421286731c564aa4734406d80023774840911b1b8500960128df3205e133c269808300da0b0c23a406d9cba38f403680830002377403c8e0f035e0b0c73a872d08a632bc4528ab6810739740908dd680db00440a487590eae0d841ad8e631c56162c2ae8540804b0094177817f058900960bf82ef004a11cc163402580f2383c72e80250f8a200c3e187b7000237740d78e3d010601b47378085223a09ca042c0011bba) (ReplayFast.packedGroup 6 0x89c8358fd105c2490c41b408387ea12d428440418132020c53c8aa107262aba019c1cb027d0096299809909be159c14980fd25f6106c14f85812746427c00080030c5e370c15d835900661aa40128e5d010a128471592810aae3a1428587fd10721e347ee8ebd02bd009607e8581213e370c02080248b0314f414985808b07127c6384581a0c203f4765820d0569159e299853d05b2026407e92fb05b64884354855d113a206c3458ace8a67159c16c853d052603f483085330ace4bec16d8aec808314f483082931d96010405582288acf0a4c07e90610a7a14cc97d8c9b05ba2ab229ed06101fa0a4c0b382b50002427c0488531045203da29cc50f24f64a0a299ca3d0dbe4e42298c29302ce2354011421d83c20a6410e81bd0086008a295d0cb005512e61e4913d209d0c561c984b5062912ce130934a89630c3c18887aa890b12cc25886f308b90f7e2e483fb0741038624b922701c2227425c881b0a510e5613d91e6829300dc0a44393860a191c82f438f89ba431a1c1c2f723590dae0ef825b0fa90aae3f6881b054b13e41c9400f801e19f2151c00f0cd90a0e00783de84e7003c15241bb801e06ea008c00f002109b600782a28483003c1554239801e0a0a116c00f04e508a6007826c8433003c1204217801e1652109c00f047107d60078228839f003c10c41cb801e085a0e3c00f03e9071600781ce8367003c0e541b1801e071a0d7c00f038906b600781b2834f003c0d841a5801e06ba0d1c00f0359068600781a6833f003c0d2419d801e068a0c0c00f033905e6007818082d7003c0b54089801e02220b4c00f02d1008e0078022829b0d840bc41499d0a155c8d54055874a1672029c5e92795003e007805304d20152007c053001e12120a3c4dd05ea46b2029c00f00a6383c7fe4053801e014c1c181ef00a9014e029839511c9014e2d588bf11a6020c46f82f90606014c2c191ac80a7003c0f7805507b617a4872401d9f2a3ed41b58eae802f067c7aa400f801e0e540a48053003a09fc12b8017028e0b64472414780a6007413f814904ae2d443f6881b0d164be200bc2f913f21a5c4f4400f93360524029801d04fa23d417f898b04fe22fc0078017028e137c3458839107a3f743d2876300fe01d40a5d28303f63a3a0a4c053003a16ac4d5827f0d45007602985ab003a0e5452f8a4b0a6614ac29e814d274a27cc31a8e6f0425007600e89a100f60e5400e814b003a052445f8ffd0c5e067c6f9414b80a609ec47a89b309f20d1a00ec2f900f6137c02985ab04ae05240078017072a007413d8ffd00fe18bc6f98d7b034246b4472401d8a7214ac007814b002e0074314838f16a208b45278915145e0aca1c7c2f909be1fa47ee8609071e17ec8d68914871f1fb440d868b13d508b65a882d112e9061e17c812989be17ec7ef40539ffa14e42998531072a19840a4814d050e37cc7378053071e1a14116812880a7000c1ac862f029237cc0cd814d0e46173c16281391cc61a142a58053030d14c61ca85310b56095c34389b31286297c2c0934f0fd23f7434a89db09ca1a3c1ed86a90bd21a0409881350ace25d49138833142629647f08a2920da2902343c5ab0a620a0412b8149001e005c34389ab124a22fc1828695130613944cd807f218e01d482f883d0f4a03541168e908d0f16ac29882810d0e1a8e16c88de8d0f14c43438695816a187434046878a620a0434382d911951a1e140825716a21fb440d84e5218e4be2342cda31ff914c629889250a62005c00e8285018e262c34380c120f21a1477d45318d4614c42d58695127d1a8e29885ab0d461a5448746a38b562d6c12b8301060e1f9c3e9853103be1a8c35386950a611a9e52f9079224227ca351c301060e1f9c7ed8f6513e61a5e26f91ac8a6316ac51c8933120627a47f385308d2b137c2d58b5b04ae46b4298c5ab16b6095c007814b002e0074298875505664c4c34a82d112c51a5626f86950d1613dc41c906b1fba0c042ae891d0d6624ea34ac92b12ae27bc18086b30d1d14c64a18a410a624132345c4df1fa11a1e4d9898b0a7214cc00b801d124a19a406380c11e011a060a58147044119f627581811fc119ee276876c8ce74cc42f491f88cdb0314061802304da1c3a01ec5cb04fe076401e81d28333051c01181e702f646bc0cc4667853249322aac8530aa90506382829b059101460289036824b1d140a0874a80af015c09245d784b2175a06ec4e701b90bbe3ab82ee8633120c18c436180020d822aac57110bd11562aa84548caf00048d2451189d2144218fc503063d0fa600683e88ca713b492345bd8aae16f2049c3d10125192630893388c5f00046ee45958b2a33a22ebc30124c1167627d93aa83ef0bc40fb458b8f4e189405a9393239e4caa041c4df155a137c88b84db15ae020c57482770b162bc416d931315d9162e574859d14e6492454c82f50b15167657482f70b173f5c568408389be2ab426f808315e2136c56b91170b160c0c2ce83070f460bd453992491531167626f91170b16136c56b88df0fd61fb43d2881b24ee2bb428784810b3a127455f459d87f6172419283a1073201c403180d7013a41bc83b83af0301162e12b826304d62a0c539854183c21772113c301096212d41fa87db103a0b849a3408389be12c425a907925ea18cc5688a830182)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10a423e8a0687bb0c2c18683dd07a2385c2318e1088db003c1fc84f90ea20c2c188830d061e13042b18045230e385c7088dab08da04646e444c18a2214f21bfc00f07f2179c26091fb0a7a0c0c2a384f10ea613e43a8830b06220c341878563008a461c07f8e171c220b8c31984af08c60f1c1bc837f0126095c349433589b60cd2260c5e70a8e027427884f906160c341eb898526aa1aa426084db13224dcc351897c8983269c18583110a16130441c845f104210a44c845e789f249cc8fd8563008a1bb219ac4e1272623fc17b830304d64994183432386160c4426d8323066913960c8816888bf103c275845f0dbe28f407e9061221a11321dfc5e70ecd003e1aa800f077e139452a80e314b51a1e34386968b2b0ebc141c3ad0506140420781a50ef604fc279c1f108fe12848a644e586aa003c1df84e505b626b2272c2db01c626d2260c2d71295117e278840f0dbe03f42508448877f0efc51189970b2a27fc169802512bd0efe1df8a5b136a16541698a15004a25da1dfc3bf08be269c26f84c11066227440d868b13191306260874f09be14043aa8311061e252c4c8840f01fa41844c6809d09ee3f448c383d710720b8c4c28fdd27760f3a260c567104622648fa82e3098213dc4c6445f85b61a541e0c71d24750efe51a899d01320b4c4b2400f86aa1af41df800f24c6265a007c00f24c6289a007c3c1001e498c22f8a1d25ea41e449889e50c6611d6131808488bf137c17c874f06220c3c287827710861e5c18382e7230e13dc4f2400f93a2286404c89650e12140427787550ef6117c501840f09e6128c23a929909ae04442c7822d075e003a1e0c4e524c6286450e850f10864bd43cb934f12610efe35e830b061e298452184df0e2627744da84e50a1e4dec52888391086245c4068797077e0f049a785e9013a06f44a2471386aa28ac35e8a610e261c9e2518725881e4a72389ca150e261aec4bb89b5146e1c94085c417021603cc8b2472594861c943f6881b0d1627ea392d34f128a072ca0c4713942a290c26f830b062210a441188990aba26d2371c753081e1b4483484a326411af61858311261249cc35480e31486285426d8429104220e42878a42838713741858311061e070c1df85e90ece1aa4214913f0a1d070e40681c28d470dbc287880710751a5e186830f07e11a1e40a850e8d0313dc1f9466189ba0c2c18786970a8d13862b18a0309c227422b1c4db09ba272a242c4df0e9e0c44187826b230e0b9c1e3445f89c61a1a219c30b06220c3c26d866086ab0d541fc845f020613d4371843313222614012894b090a26b43a784df0abe269c1858311061a0c3c2859187107a20241b7897d064a129c70b455f89be157c419448593221d6c93984850d7a26d2242c9a7061a1a0435184848867040c371843309be158c4e58a0f05b6282c9898a150cda1c1e8fd8a068cdb19b44f045638ac60094378c2d112e110ce27a843306160c34285883d10120dbc01282d106160c441878955129e0c9438391870de2385a383c30b1c321bc6253853c8ddb0c2c188830f1c52389c8c3443385a2256c27a8311061a142c41b882708661f5a371c4f506220c3426e850b106e209c3eb86ef0dc6264416891b512b51b8e26e850b106e407c1eb86e309ba0b4404e90610a1620dc80f830d061e029c47789590b821a9c1f880b9123e18cc81682d911711b8e04e906109ba0c34187894b014e23dc16a88c1131a170435383f10172249c319902c8d9f1aa43d346c585920b2c14c818f00450f5e185830f09ba0f5a360c94b24e60b5c4d346bd81c626b222fc3f9061a0c4427a845f0d47404c41d850e8ac749cc29e447da63623fa1aac35507f302644ce82d112c90dde3549308808b13c402285470092454419c85630ecd0d561fc84fd08361144185830d09b61a8c1aa8e171c2212a41c0847d1ac50d561fc86a309b613f420d8451061a0ddc2548e2f06aa11f46b6437787f21a8c26d84fd061a0ddc23ec50b06160c4418688371072209c410845f022e10aa1bbc3771c5e0e346b3437786ea0ddc6b6435580c60d5423e46a389b613f43a88311061e461a34bc09d07af0f5c1e043f98d461a5c1fc46a7861a0c3c0608509102a0fca34bc4e30d0e0c2c18886970856208441c84090132259234bc4e30d0e0c44186869712ca13d43534697813213d419a8311061a1a5a1fcc311061a0c3c51d8a6109ea0cd441b901f104e117c22e81030dde44b43bd80b90c660fe44fa46a386160c4418686a309ea136c3c7842b0d4f0cd434bc837104e1a5a351c0e314851a0635182e70d011a8e3a88311061a0c3c27e86f32265159e18583110acd1a5e08c845e8d2b0b444b6468786160c4491386bb21291a16377845c8c2b18549344661a37210aa30ac5e90c29139617c84e50cc119b6181866c86570cac949468186220c3427e86f30fc2483a33ec29327f119b6908881909fd1986185830f0bf2485c439453d85b20b6c16888db0a7a25b2317c6a90ec617a492944ff89fe18a6186830f0c6a0fc230ac80d077d1706186830f07e516ae50380fd12d1165618583110d62138c84a92e48b0328544c888d104e22d42260c4e30981159e35884e3085113061858311061e1d3c35891f3098114ce281920a844f04c430a810083b70a040b285c103b50216060830109ee) (ReplayFast.packedGroup 6 0x9fc19343ab89be0bfc34588391fba1d843f28c5d0d520e6e51b8293244242d41f4823903963362193c189007a0a8c66c82292345054e63584f709be2e2c060868b062a20dc41c883d1916407c7ee87a5064e2c941cd936d01aa0274013807100ee01d46268aa509fe321431c848f24120fd41fb8153075620043cd80a889ff1734140931517d20bf44198763190e17a49fa81c6873731ac1938b2517160c54645868b10723f7441b901f018213dc26f825704ce09846428aa5073613fc1d0924902ca2fa40e38833190d0e6e5c58261154a099c642825718d60c9c592831519161a2c41b901f018213dc63b8f0b07362fa40b083a109ff31749359208874302d49e343278d1620f43d288391fba2e2c18a8c8b018213dc26f82ff068e11049278ebd0ec632149b680d518ba17a404e8077189a0fec85c83e318ee0c9c35881c7190d0b0e64482c31a5a0e8469a8cf9010a2f2c16d8d310e160b641688add099630ba042c2770c7202121d0c27719f20d5c7eb84db09ba0bd417b8d1319a630bc9248b568587322467c82c31a6a0e8497a8bca8743098c9358084869709ac1c142c389fe2f2c1a58b5704fa07842a08cd309ba44ac319900504a20b4403380c3185e08e4a0582b30586134c5e881ca869733e418184f904d61e8c1c182db0fce1fac3f684b509b2136c26e8d31203e1e9440d8d1319a6143c240849d19620fec2e4832526c60e641d0833b069601c41f980d70172027466c817922b913fe18a8cf889e70b4460a412985fe04a2270ccfb16b234bc267c4f7068d130680a927689630c942569212862f2f4c18b448f8d16030441b87d30465123617e8434890b143427c8cfa88fb2d6457e834f16a508ae06b822b01a111b61688b1288c718bc3b0445fa5ce2dda220c26b158910ce5e4883316ed10a60d7821c87f30c0c1328fd524450f760f093b523ce18cc05c920887af0c0c17b8f6504b23f521dfc88b10650dfe22091f486e7191c89543578c6a44aa1aac1e10b1609ec247433581ea1232155c2ab16a10c8e2c9902706ae01a4896431185364ad2186c70d0e0605a2185c1e704510b8e32884ce83871dec207850509e644b20cfc09d01ce151a007c00f07f1049e28181a5027d003e00781270622067c1918497038613848fd8a070cda0dca0e1c49d092e0d540e18373137213e43a883030616281c027850d05c60cd2185c30b061a47ec0d1804506923e4a1b9c4971321067e188800f033e125c50a4355892e122c4ff4335896220e2024c04906620efc2a3432b815a02c40114323892e283a188c311024e003c93989ad0916289c21786f08623049c0078311093e2952188c00f06220cac22f83228657127c0074311893e122c511430f89d604440d281790655070e24b849f1415049e00781270916127c24b8481033e296c50a87251455067e007849f092e4c4c505853d134d049e09384f909be003c240848b132e0c0c17c804f093a127c50e89bd1446172469f4127801e120424e8497093e13e426f874f06220c3c286883710721eb47ee82e30ec21aa40cf84eb081e112407e81c31a020c8c27c84df0a1a20dc18783110e9e1eb409384011c990c8e4b682d1134d049e27c84df0a1a20dc7ed830f06221d3c3d682e70eea1bbc17188391fba1d8435481268387253c168897c833f137c18783110e9e13e428688370f5a0b8c17388430f2e1dbc5058991009e34fc2c085cb140d003e1aa800f07f2067c191875109be070c27c830b06220c3418791870a1620e441e88211012159c19a89a706de25f42528e171c5e0dcc71f433589be0c4427c850b107220842b3830f0ea2461c171811b05ce3b7407f851f0a36109c37e88811106216c433866f09be142c42187971072203441b901f0616146c28b851d269e121432686050b82032c83d4323866a0c8c4c843358ea2137c0e184f906160c44186830f230e142c1718839107a046c7ee88090ec21aa41918335130a34041b7897c866b17a426f84350c06268c47b83d7013a06f449386a713190c8e26f8311061e1d4427c918705c6142c41c8fdd0ec20b9c76e851f0a36145c1688353220e1afa0e1c1c312be0b444cb41c38ea213e40e189cf09be0c4418791870a160b8c41c8fdd0ec21aa419189ff20c202741eb43238646039c91041c389be0c2c188830d061e461c28582e3107a20241b789bd038627fc19180e7132e4e4c242890083870c94376419f86aa067c51383f9001e070c4e7833523f6287219ac4f90a1e20dc80f862913c9070e0e18a23076a13e43a8830b24e64fa44ff804512be03bc7138432838713e433081c313fe03f416b895e833f067c4d682d112e20b6c33e8a54833f003c1fc833506fe0f74185830d0852106c22f850f106e20f47ed880905a225647c385ab06de067c4a744298a1e039c41c8821085220dc7ed89e11f0e1c1a214c30b0622136c21540498092211490e876687bb039c27c830b061e10a426e83dc88530c8c4e5845f05a225521bfc3f906fe26140e1899108be1b021eec5070c2a20e21bfc00f07f213e48fd89a3131a18d43434335801e0fe41bf83351346143c41b901f09fe263219ac37f0a8e13c43a983f9001e11b42818335081e135c0499268866b4e4c181854709e21d4c27c875106160c4418783350a16461c41c884310421e5c1ee87670d52)) (q (ReplayFast.packedGroup 6 0x11f42be862905ee01e4939851b09b646b42fa86d3064d01e6028857d0c520bdc1d587a30fd61fb4438881b0a1e125c03c851b06ca19d2314cb5916820d5c91984db06ca2d3223ec57d08fa2d4c6978ccf09ba0e0a23ec57d08fa0bdc1728cd51fae32f223ecb3516b213741c7847d235a20dc17a8fdb1626479437782d9099629b2209c70103e90cd620983348c1744b42f6ccd904510b9617b84dd014e17f42f6930509760f1440987970fa20b922f6c2f71072210c3e5879705cb0f74172931a8bcf01442c0831d190a322c2be85e70f9e49a42f485b10c6a31aa2f3c0510b020c746428c8b0afa179c28792731e15179e41e887118d618d433886748bab1d4c84f823d052615de0f390b5062514f635a80ef24790f7605385fd04050c7618e83dd190609dc69343dd863a15dc0f080510ea60f7413b82d1213e30aa1eec58119164a0418e85770a7a095c028835518ba0e3c41b901f18ba0f74635431d80f601442f383550b0217b418e8cc70baa0bd416d8d3319a213748d6431d863a34bc66784f90606137483582f5038a30aa18ec1c5063a17d61688c1506ae30c218ec4dd19aa301c18e8cbc8bdb321462e8c8b25021374286883d10e217b4643926905ba17a455293fb0ce917b626e850d106e407c7ed8751132a1c8c6359211074a4004960829505ce1eb42fa85ed0d3a12122f3c07b0b02179c02886510c16147c30a883f0c51185641284ab1f01182e2c085e70c5e01443058bcd0c2a0b643268a7c8c17182c028866189e21b4c963829306c20ada2f3c05101c6179a328c5810ca2320c6938bc5013230a469482f519e60fe2328c581050e01443a985e70b5618a431745ab82c20a4c2d5909e8c9b1b4c997462f978e34bc18a8cf48c53182c5e6861597620c745bb460b810a33ec60a84f90bf70bd41fc45e79716322c18a8c6a8bab0b6c61645c182c20a4c9d185aba7fa23545cc81e301e6008a28fc51f1909160607180508aff13dc0608639241115f62bf857c888311042c0453d8a7a2a9413a8c848b17153428e458195fa098c592457f84d609bc642457d964a09dc5a945778aee2e2c13b8bc68aef098c1338c848acf206c7e843ab86060eaa28ec51d2221158e26f850d202a48e22a0c2db16a9141e43385068a7b09dc1388ad88a431d5c82a44858dfa20c4242451f85b634aa28ec85d0a0d146e6738fd71a29003e00785768a2f003c3054511801e1e2a003c00f000d141e00787e289ff003c41744f3801e1fea270c00f0a411216007882c88bf003c3c24433801e1e1a1efc1e304510f6e16d8cd0858701dc06b41b9864a129c1ef405180a2054e641809905a230a2028c2c302a601440dc41c784fa1502028c4df00a209ac9bd8383038e4bd422f8cd510723f742ae86a9064f0b441cd8c30838f09ac16d937b05f2137c1ed832706024d3c347906b0afa1fb435484f70bd2206c65e850f0902125c24e8ce7194a0fec929405189be01440e3825704e210cc5a08a6d09ee1a2c41b8fdb25ea2d64181912b0eea18cc37792588867094497a843288bf3f44242443389be0b446188a9127f644aa0e3c2f909be46b40e3825125ea123a0e3d1ad25ea2d62028c2f909be071c02883db04ae098c1388bb114fa1a2c41c8fdd0aba182416886a90bd2117a1edd1ad179a33ec18085d4838f2bf41c48b4080a3137c028826304e22ec453e868b10723f742ae86090d5217a499193130865014617c84df05b60c9c180934f20d61fb427b881b19ee143c0e38481092e339c028877c864f4c4c5e441b98586054c17c84df03724dec0c38ccf19ea13fc34588391fba157435482d1073630aa0c3c26b05b6137c96a8187006a17ec17282d905a2226c44e87cd10e2206c77f8f570cf2143c051854b02ba15c424e904683730b0c0a982f909be0c9c1ed8cf516a61a2c41c8fdd0c1217a42708d2f235a0b4412b81b9185513860f093a305a230aa1edc32704ee0aac16d83db09c234cc0e2848f85a230c21edc27705b60c9c1ed848f16822cd434588391fba157435482d107362c4a247c27705b60f6c17c81e1272e123c27984f70ce609ec16c82d1152113ce9cb84f2891f0b4460343db85f210d444b84f70c66433467b432785f2137c27f827705560f6c1938cfb010a2f321edcafd010a2d02193c4df05f213fc19383db05a22dda1edc08509e50c9e19383db0eaa13bc16d8a372492123c5e493a325d20fba247c085269e339c24787ec87b72e940428cbc864f0c9c1ed44ff99ea2f1c1c4c4f70711123e40d84970a1d0f6e26f82770bf20aac1ed83ab86022f32193c2f909be09dc2fc82db1fbe0f6c31983010ef61c2c5e44153858631ac27b8153064e2c940f0868b106e3f6c1d58c8509fe322c9cb8be905fa47e421a85e918ba4cc413d848e89ff078427b921105be47e421a85e918ba02d4998822104f600045528ff105aa2fa21d5c327164a1a2c41e87a510723f744068837203e3f6c11284f7132a137c335827d0a8231741d2825117d20bf491387630ec217a42f885ff1ff6027483d83ab25ea0a5464543ab801e1abc2bb882f0fba410c16a827901ae01dc88042958c821dc42bf83f084a309f40f0931117a6502c0d68251093603cc9de829509a62f42193c4df09ee0d1c34588391fba1f9462e83ab17d220cc6438327091f0b545524327990a) (ReplayFast.packedGroup 6 0x6a409890bb088d06a603f81130a6607cc2758503026e03d4019869b2831047e089811f015602bc090841725390486011941900d2446208fc7250226140c3889419253a0c7c262813703921a542ec40e597e6320464f80e181de038203fc0e50d2601fc089801d08a21c8c9ca9269094a1004310860f061a4c247908fbd0e7e3ed437d88890f8e44dc08e8f511d5e018428f808081cb01fc08984f1081e07cc250930907fa10fc09b80ab023e0394011411fa83201749d4407f89e2007490192690802183c03f8113023e18a47d9411f83e214cc2c9824080ff49a4307862109e249cc139830d063e044c23d834d0882147c7d98f21023e3aba00ec1a9272602d40908015003a50640e481e10a5e003406f82f30002086c11f827b00fe112a14ec1e1272602d427785030a5e105c06f829d063e126c23b82f30b2600040b48623044114be0f093930202089c01d80470af208fc225c44b0055050e27c8edd0eea17d42b388aa803b044c0d493930242005497080b509de140c2b484a50006446c2f3849b283a07240f081c705e6100c06f8101209e1764023857907c608fc311830d08fe40cc81f852f003a3acc37581431f75179e2688417209e4f5c1f0861d080515a608981a92726048497080b508f3140ca0e81c903c215a4080804708f208822b4d393016a140c06f82f308f2000411041c9802a4f7c0e444798c4618441868479082a1bac3a2454189be136c328412183524b849c980b509de140c20781f301ea044411684810946128400184d7075e05e41b686ef0a820c0c182813f03962e445c98b6f0d6604822a0c4f90eea21b4455436d8a0611fc034813e845b140c277840f093602d40f9939301ea044497081f10a66164c116836d217a188c2b4941903964f221b6c593081e140c680936b000640cc8f890bf079201a41b6449ba5321922116c40f045a0c34196936a8223044409c81a502f644a20b5c7a70ea64e4c2778503081e07cc21f84d7075e0eb40d2817902d60d3429941a9822606a426e84df0936303c1688c648937140c24d813e8353044c281813f0352103c27c85030936179c34d853308fe150424086ef0826142c7ae883917263f7441984a317211a6e275840f00d2031c04b84d70eae000400190b109420d240d7912e8bcf07cc20780c50186072c0bc80e58532039224dc1a909d6103c281875309ae025c1d9860f24d106a60d484db09ba121684c82d118090e0e16c8a988353044c22881a90e460e0c24285e7107a1e94281813f0172126c00680af0bb2095c13e840101aa047479045d983c2089c09b84c50e2211fc34e84788af3078413d85d8890b179c421879710723f7441b8fdb09f218bc168830323ca146c3bb857905f21d8c2ae934f0a9a176c34d891b0909126e05c81e103961a8412b827d01aa10047908e5109351a8638884170a060c7c23f869d894a1a722f3c4f91fa2179a34ed02f229a40122a0c47f0d3a11da1c1d41903524c2409c85410016002405780c70a8e0e0c34ac23f089d15069ca84f10ea649a4139860f0e1a150433293df088201a4033847b0e7e16622a0c50301861a540e5451f815e123e01d85468883040401180ab0a8d07263fa81008353123c3498541283202e4089851f107a1e9441b8fdb09f211040f080c50a4206a421c823f0d4204c40578667039106a616586ef0ee218cc802825704fa03542008f51035200aa350c1e1032a08fc10d8ffb232a06bc20093ae8a83147c41c8fdd106e3f6ca0c811309f21504317c47d08260c543178c688a83078413d85d90396150437793fb0ee1150620b8503063e11fc2578379070239447578f2109370bcc08b80df1e19110628f8837203e150420982d50881123e24d869305a2146c025848e8d3b1204377837c8d274c248e584f10ea6140c349869780361a5620b91ec8d274c24278850324d2188430786e90d420ecc049800b0202151a347c0af02c6088a24dc52b03c209ec2ec849a8d0f0b44601449b84f6078427c8503225614343198837205a3f6c09c91e50dde126c20b831f08fe12bc1bc83810ce73c84336c11d1d5d0d560e3835486cf0bd41b3465199de0c545e0432781560c9a317d22718e518a624f84971a4517d624f849719d9179e1c78529197511f64828b9316de11f45c4458198ca316c9138be28afb0b44621454198b20e4c5c2451f89f20e3c285849718b5146e60e837316fd123e5be8315183511f69139015218d11b67e88c1e88832a841228a7888272f8c5b7836317c9005600a800902010e0e0f0822701be05d20a9c23926b2078c0ba414788be214203cc15300a2051c8fd8078828f0e0c23e841300a2051c220848e828f13e493993e90a3614344218797028e09ac236414786061e8c0a34441860620dc4218fdb0f2e4794377851f088209ac1388a6d05a2132c589451f8f46150228dc4db09ba33120a3cb35028e2c4a247c38f0a1e127c668447d8826014407182db1a664fa4247441380f201448fd8383164a1604645805118ba029c1c78839101a31ac1d5c67125150e0e03c939500a10d960d693b4864f02bc01141558bee0554100431da0f21df498c841280f301ec2f38581063a15f402880790a3e49a42f482db1a6648cc67b407980a20c742f385810afa01e45a98d2f0706136c9398d0e80f3014418e85e70b02))) (q (q (ReplayFast.packedGroup 6 0x74085802d146e02e40368503016a04440199249272613bc1da829f03de1144099823901be05ec04583af17a605ac10d90b104ae18743118611050e05a40cd856f024a009c1ac807e804f03c493e802701521e643cf87ff0f7a4ac40ab8f3082672e9c00e41258c521504092406d8a0600b405a801d021628dc088806d027d04861d683e680db007401682970216140c06c806c823f1b4c3d340d9946e4e4c05a84ef00d208e40bd83af02d6088430e86230c2205a41a4807f8006019e201806680db0074085802d146e140c05a811100da49249c980b502de0ab41b093cf061a11ec23f84a527b101b600e810b005a28dc05a81112232129438880030a0600b405a801d021628dc0889249272613bc23f84d100ce100c30e83a10d1a0f9c198874280cf0f8497183e480b321bc34f841508fd015e1388261172900b62818113027e016400e810b005a02ac05780230a06044c034847b08ee134c20a805726121b74149871f0611015e281811300b20074085802d015602bc011806908ee1054269847b00ae00cc03f814308020ff408580ab015e008c034909f0e3e07941088209039219a41c3869080b3140c0898059027d017663a80c11729016602c802d017212040988135013a044c10c850f107a1e949d380d080b30074085802d015602bc011806700ba02e403f8057095e12042818113006604c404e850f24fa20f43d280d100b20004106909e80b3095c24093a707224de4759804125b2098c54283531505015e0168113026201b400e8113005a042c05580af024100b6089807f003a042c281805700b2036401640f1884a143a06cc54704a200cc2bc816d023e4caa016c07f00ae016409b84c9098a044c00e810b0a06114409984af28320bac016840106f20e4423f80d9213e0794103820f0bd61a4206cc40127fa15d2016c547026e13247868f2101b23b7c240850f10723f7441b84af053e07bc0168f33213e05ec103805d275d00b60168e4f1c9a0d64482815f1f2a155c2de87bb0f7a1ebc82180f1211245b4002841f0772422c3d684f909ee3432099c50308ee506403480c703c6427a030c2db19c5016603f805700c212bc2818113003a042c07c80330266506410a80590802076c17682f103ca078c0bd83b300ce135c23282cc83531ac421640598902143c41c8fdd106e407c05c84af06b2140c08580f900660a7c0f784511e423b7c14e8f33005e08b40d48fa500b2057c7ca85570b7a1ed43de87ff20860d141a090890af60ac627b920882bf0ce40af85230a4a19a47dc422d8cca08b47dc429d82c240a4983422d9c9e39344828359005e057c7ca85570b7a1ef4821908906b600141dc8fb721ce3eec20e87ad09f213dc63a8d0d25ca342a0afc35906720e2c1ba838d0a863ed47d28eaf02be15c484392b0842b04cc3a980452612037c15886cb0dba0c2410a8219a406100210ac05d00d20e742da85bb050e4eba0adcefb1f723e944468f5080c3140c089801d021603e402b807f283201840a1840107fa056c0d4847709a610540e481db82d615d20e4c2ed02f601741cf85b50b7e0c220d4c0f900d20d240bd8bd302d606bc110415b88020ce48a891cd166e4c7a0a1c9051ca23ecc53786290606050c84f86ef02f601a423d412594de17d4314835707262ef424a8bd680c31d4c022930901be0ac43df86cb0dba01a402e8067061211ec2c3839f03ae3acc5d983fd1d5a3ebc10a8f3302b63d3a02bc11300ae0184036c4a507fa3c3408c8f2080c3015c09b84c52539015e03f801d0226042c281813301f201b424084a500060ccc02b83fd0a1e20f43d28f211f2a01840f281e302f60ecc034805d00ce135c7d28eaf1ea211941af8fbd00ea212a030cf21017205ac10d8257179d015e03f806d094a0ccc089872307fa3c8476f8efb1f2a03240658eaf1eee446c8b3806100c63ed47a88fa50a920d7402b406d8a06044c00e829728320494034847b08ee1c34269806d05da4f34184406d803a044c9f49419024a01a423d8503021603e4019816b0436088410c806c824b007408580f92832140c089803327d205ec0b590b1043601b434482190e9101b62008665050e06a409293db00da3ee20d4c6d705624f3c313416b8002455208fd0e70579037e2a380f9261205ec158817480ff009400ec11302d6007403f9393002a02d428180e5038e04fc0d484a50a5e037c08f41a9a236100c339416b803a01fc9c9850302d6044c072829d027d05ae00e807f016a4e4c08992e108f103960e49418803b01fc9c980b509de0074281840f03e605ac07a849b045a044409184810946128400184d7075e05e41b6850f10723f7404b94190e3e1c5c02e90a90c4649d40ed852a812f2fcc64e9251193d01fe00e807f0352025c072823f85b615f208fc1e105e6000410d823f0589025e0d4811f00fe140c20784eb03e6128400184d7012e04c405583b30a6a149437290ac812f103c28184eb023e128400184d707fa07cc03f801d1dbe04dc07a843d1f2a044ca0c80330d36025c7d28179076601742ef8eaf1f6e0d7c1de8ca2863f2fcc139c2d7193906a608f8113094a0ff479084a302323c3400a911b0cd9047e00e811f035218a40898e5d1e46506413981191e1d09ce31481c903c20bcc14c822704fa153a0d4c07f023e103c275811303e2) (ReplayFast.packedGroup 6 0xe560f083948033120c00c441f89164a7a178c2f125d110760c0876887af17e430443b786ae2dca1c9c3f925da0bd42f4906918090dae60c81b718390d6e16d91b516310d162b192390c0612ec8f5434180ee03c2013cae30882009c9278c9684bf0b6c5ee42598412110401382fb04320d3c628825b014e0b0a10cc1df193209741ee4209883e2fca013cc67069e3182010c3410042009c104821905b62ea41688344843308646618cc1055613e426f825704be09642868ac3166620e47ee860927de0b442f486a925ce300a10cc4f7003a086428684df16760f5c6724219906e210c7ed87971eca031c59e4209804e0d040108209175608645d084f70a1a20e47ee81c317464b940708ba9068b19f45b84209804e0d04010801d0412498c1ad420989ee0d1426f82f905b608221a2c4f70602140c59d82f704b2031c1a2906b0fce1c241a184b5120a407c319840f094648941f84209860241ac12c92631671009e1a08021003a009c104836b15f22ee45db84f90ac50dae26e84f706d6158c5838acd05a2044c37791b515e50dae1688b7f05b619f45ed420989ba082410183930a1a13e419b42039a1a080c5a44027803a00841a0836b004e2be49bd8bb686d700740108341004e0dac16d9263249e2d1a1c9c8430f2e4d3a1b5d2630691009e26e84f7004e14321a0c0e3004200741a0836b175a2bdc17b826b235a0b6c849927317510dae180836b062a13e4599826305ee41ac1ad84db24e632ea1b5c301167a09641c9806086830074071802109ba0d041b58af906962ee21b5c34109ba0074071802106d60b441db834b27d22bca1dbc02101c600741a0836b09ba0d2c00e802105b62c0a1b5c4dd09ee143441c880d160e029c1d5434189ba0074071802104120d0427c850d10861e5c06382d1161e0b6c1afd3e9168d0d065a580a70ce2175a104c4dd09ee0dcc28688430f2e0b440638b1d0cfa0e7a063c301018d080e17b82592359031e12c87a28043031c00e80210671031e9318021018e31642c18c730a1e20e47ee9239003a2c82063c02115c613dc0638b8518ca318c286883710723f6c7ee8f6524a2319c5f1801d04122c7c28a8c5a818f0084063801d0671031e0108ae3003a0d04063820304120d4e27b850d0ac620e4595855b161108263aa8503081e13ac26b906120c641e2101cae309ee29bc2848027906e407c01340c789ee326c596849f0a1220f43d280a704b64db2013c50327da506431983bc8043038c0108b8518b2007458f8fe718cd008600e80e309e21d4c28184dd083a008493981a327d249a4984852d0bd21aa434b8027170e31d45908c6917ca0d4c27c81df04b6125c17d8203202e1422013c4dd09ee009c5c48387092e10da013c027092e2c8c1b58c80804f13dc26e84f10ea6142441b8839203e2034410928b013a151c073810100160ecc26b8405085a09146404021803a00845c3858316420d4ca0c825b076d008626e801d01c600845c88b95093e0e1c86388371072044ca0c901f101a003405c82eb03b641ec0da90b306760d7c2a38209018e009a010c4f709ba007407180210a12127c107836b1655031e3a9909f012a2e9c06340219072203441b901f003a038c93482450bd20084597441d803a038c3328401083a10a45c3441d850a10745ca8b8f0c6a0e347b9441d850a10741c58f7288832ca41a78b2e885331bc1a78c74883f0d3c5f6441d8c72191c64c4417992a0d3c64e43f38dba1d9a1f0d2851ec90ef605c82b087730b6c59c43b185b6351a1cfc2db16d50e4e59e87a30fda206c287849724e633321c8ccdf006a33921c6c38b171e09bc57a438b84ce096c594438795ea029c5c2435398b2029c590433986720d4c18a834086f318dc637437598c209bc58f435398e60d4c5c3434186822e4a1b6d1ef17290d86107805d165e274c633435b85b632fa1a0cb8715ea0d045c2435398b2493c590434985b634221a2c2db19c10d0627b856283d70ec40f54339993e2e54597924f18cd0cde6868b4b26f6330a199c27704c609ac58043318472151a0bec17d008e010c2a340398072123a186d0cf23590af60f082bc849714049f6871d0495070e089871d03850c26879833681933bcc74d80c91d9d0af60c982bd05e502060ca8080858b5064089824b84960b2a15ec29b032a10a2156c4dd09b6332214ec4c321dd0a1e28093ec836b143c93d80d081031c7c165403f893a15ca01dc40f0076017c040403b807e00ec223405f80be018c90541ab821a199a006c01b001a4f7c0934017802e06ac0da8f24802f005c79b40cd9f023ac40668efc845b3c0c08c8f188437087c2b2821a822b064c08a844e8137008c193809a8433137c26e8baa842b13dc63184dd0a8a482202bc05726f9083e24f8c9c841b2e24640839318d108265c18c5707263122103cfd3269d076e27b83a507e5055e28081568393098c2db41578e3a4fb40ab847a82bf18cc90441578c660cec1fb4143800e1e6209ac4a3253904ce3aa8fee824b087c111804702f504463ce845481bf178c9f840d984ee098c5eb407f80fe3f12045c43900d901fe03f8bef19361aec63e407fa18a2fc43588be6803b41d400e406d85260b32034c4a30a6500b61d78178804f04042508532803b506400e802d146e042c281802700d203640bd8bd2804f)) (q (ReplayFast.packedGroup 6 0x67c41f84ab0a9d067e03c84dd0916067c1d5c0251fe208ae2558e5c833f4a040cf802527ee483c5c48b9305be0dfa10ac0cb004201e41c788371fb6407c41c928109ba085498492690c4211ec11581e10ea614840ba91e1053207cc0e58395073f2aa40868aa084570eac0cf42158196008403c838f106e3f6c41c8fdd09ba08541158835241e18cc16f8021250211ec9da8aa9086a2ab2115cc9517de4e1c64d4215833e4fdc1cf8b6e833f105c5c840cb871e20f43d288371fb6008403c84dd0196094401282150ea64c242d586a9033e4fdc16e8a78833f2e445558c7d060a01d420f905f033e08aa10ad281071e20dc7ed825100f2122c012821527ee2e4c1b2d2d71711032e010928101964c2430d802100f20d6c0f0827d084614845a1816506c90d6e1c788371fb60d6c1d5d3f705ae2dba1adc48b042b2e440368c7081970084940802100f2122c23d838f106e3f6c1ad827d0196085441a8633276a2ab42af8a86842b078455593b523ce18cc05c821486b7008403c835b17de4fdc5b7435b804201e41ad839fa7ee157c5c9435b804201e42458b9100da032a177c293279a4f3c0d391b50212043c0819051033601d409580e724420ad436c82ef02da066484f433795e2210453a429781de107a111c4a70a31058e10f822305da078c0b18229059106ee379801882e704345c3414580da31ba086c751074a18d4800921107e2115c17387aa819731c416b8be480db13741f0405398e648e4590402b906e20e47ed8fdd0eee014c3b140218056032c010806d021a0d4c08ac2d905a22a2a086c71103760a4c14b91b5022a1bfc0b4810d042605140b98023056e092e0f3816a80db032c015802104960b6c036826985a23032125c01d019600ac83a82db19c22ce4671823f89be0d2a0f8c2f705ea2c320ecc63518b1032e015802103b2032a0f4c07504d203c20ecc01d163e506408983530e22316405c8a9f09ee01d413480f1059e12040f89098819700ac6318021003a2c7c24f850f10723f740408c6500da0b5c5f1408185fe49448fa8be3004a316a02cc4dd165a2ca459085f91fa220dc41c883d203e203443882b12516032c33a402b804200aca0c81390495010e2fe8c96805700ac010804301021374a0c80b900b209ac05382e501a6341c3d2858880b3506405c801d16ce2d2c13b84f7073e0b3c1a980588103010c01584dd00420d2c08984dd09f2143416888371fb62b34377801d0102076433e85011f0e2c5a0ecc7530612126c0f4909e80870cdc0ec802b0042044c0368043047d0cde26e802b06960b440ec801d0042044c036804306130b6c58c41d98056008400e866b09ba0894a0c80b903b20cdc27b8fd1106e20e441e901f1fba1e9490481db0af60c24135934086132db4489860927de17fc2f8917d10ca13cc35586af16d619f458e41d989ba0d2c040c2d1159a1bbc040867d06a60c341388a668103044c1ad402b805613740ec80a7010232642fe830900d21432184c839101a4a2c63a4081805602040ec80a709e21d4c28184dd071e20e441e880d0f4a4c3418483ab0bfa09bc94583c50786034c06b82c307460c6c05c807109ae5074200840f082a119c550900f18910eae1d58c6e86a7044c32f430989e21d4c00e850300424c2493485610c5614d40f485df09ae103c8f041d9803a2ca4597838f106e407ca0c84c916410206015801d0c5a02040538345192e17f42cb4081803a18b459490af1659016603a8a74805719ac26e8021044a1144a0c8113017201a42868059106e20e441e901f101a1e94036804306a600ac63a80a701a20e941588681251601dc2bd92b110d645f2021c081034500ae3a8802100da1374286883d0f4a20e44068837203e13c43a99419018602e4089850308a20d4c015819b04fe062406f87d909ae00cc202840f0072029c0688077061207645f28be1074a1a042e687ab0b8607540218d8083b3208429e8c530b9a0762184cc69074a0ac4340864120f64a2c18492b081bf037c25283b280574c34015406da832031406181130a06042c1498487066208e403680330dfe010c38f818105750d4e00e833b96560b5c584406989ee13e463a4059a83202e4089801d09ba143441b883d203e1e9402c867d0e22496c0348563097501a65908b2d16120e9434080e1067601a4591405989ba143441e87a51072203441b901f283202e402c8563014e4c3463980d101a64a2c55682b100ee095c2f486332716315202cd419018a030c05c81130a0613745908b2d074a0d4c3408025052608e419d80588a3f05e42a3451586064c6a280cb2105a20b6492d91b514cd134e0c481d6899318d41de44c5969217e45a244bba61a2ab2252c1e9049d126e278926900de1072246cc6f18e612345f244958ac62ca42468b08891f31cc0708c68890f1d4c14982f303ce1bfc0ca8193030208e4910447f988248e458c447b85aa1b9a094c63904ba04a223cc4f9250a1dc223bc49d0a7e0b0a1a8c35100690d1626e834488cb2f6c91c8b0282bf03040af4455892e127c5df444b97be48e458344478b224a8a220ca6724722a621eec0eb0255026e0bd809a871b09bc1ee437389ba0dca0a6c56502990cce199838c8717098c1c544098906102221bc75b00a110b617b85ae839b121c0e64429803a01e2188c7050621) (q (ReplayFast.packedGroup 6 0x89428d402b800e0e3c421879705a213748958633004201e456686ef09160c0c27c83c703920b6412b802b276a2dfc08d85e902c61a3c05582290d8900ae54c8a77023617a40cf4027952a0d5c546400789ba008403c92810916009c4d88509107220f43e5880d0f4a21c402a8c9900ae01bc14f806d165e029c98685fd04de0f141e186790b62080406b8477201a12f41d383a90ae2052401b815d00e61ed422f800701d60a3c015406d89ba01e424592810a1220ec3d880970da601b204bc753193a0b742d58aae80df008403c9281004e015464c84dd0916142441e88710f4a20e440687cb17e601bc3918097165e029c98685fd04de0bec0aa923708ee0f1433c85b104320e9c2b885ad10fa193a04bc0792502025c5ca82d5042a2aba04bc4dd0916142441b901f0afe31d2037c027063d015e64c84dd0916142441d87b110723f7464f8841270e17e45978bf30eba1aa402b8c9d00db0a4c177920d155d015626e802100f2122c94080270a1220f43d28837104e01540368b2f261a2abc03780970526132c97f87a10dde040c7fa8c80812f009c036805500de4fa41b6836080df009c26e802100f2122c9408509107201544108bf300de327498492730d521ecc640406f804e0b5c5f9406da72a015626e802100f2122c94080270a1220ec3d88c9f10822cbc02a806d05260bbc9e793cd155e16ac9e1875709c901b603c8055193e327402bd2d7004a320202ad2810916327c4208b2f09ba142441c8fdd17e6025c17e87630bd2067c26e848b2502142441c8fdd05fa1d8c2f881cd19021d845ca84eb09ba122c284883d0f4a20dc80f8839136231d402e8057056201540ed8aaf0c8a315c19f85cb001e129c229809d0142029409b851101ce1034146802b820a0a42013c02b00da01bc065802681bf427c2f08fe5166d032e3a9849b24d2178484f402780de01b401584dd004201e494082930196009c0d68174804f0d3c01340cb871e20dc7ed848b0042032c9fb8175004a08ac0dd406f80da00ac0108079250201bc06f838f107220f43e587a5021a05140108079071e20f43d2930d014e21c441c8821101a1f2c24584dd02e60624106820917d9083605385fd04de19e4100933f01ad082663792370bd21d9c83486a90f6631ea0b9c0a705122a1c55482fb0bfa09bc1c685b124fa07748184145a61a029c26e833301ae11dc0388145050a13740b98b8f170617f42e79317040105ce104825903be0bec2e7931703f9051653c834f155104361c788371fb6407c41c84dd1652043459040df89ba0e3c24a88371072325c7ed901f1fba0434029406f80da00ac010807909164a0426e80df071e20dc41c883d1076209c40687a50f220cec053930d261249a435485e923b201bc2b0923707860f1420d86c902fa12f43908c710de61cdc22e8f3d05ae0d740a440df891605ca036c02b004201e406f81450ea64fa403681bb871e20f43d28025213e079c0dd930d043a2aac379820c843b0a4c0b3822925fd08365518019154106ee5958b230de60064590406d81be05149f4802100f2122c9408025071e20dc7ed84dd041a01b45c881bb170d01b603693f718e1051606f802b0526051419c81ad8dfe42d41098d3b05720adc1258312828b037c0108079091600ac940838f106e3f6c0128293107a1e9406584ab27ee39740ba909f03ce05140538841261a3b8c5568167016d051659692d71645037e0108079071e20e4410880d00564a0426e80df028a49cc98492690d5217a40d687b31612029c91b8be4835b2c8c053923718d105161c7883d0f4a122c0a28339007a06b442084ba835b0e3c41b8fdb10723f7480f8053074a0a540d6403d84fe062401e82a323ce0c2c8d141ad844a0e3c41c8fdd0e4619ac24584dd11e62cb417e811b0ec217c42ff86af001e117c3ee885105aa29a428b82790b52172c13f81891e8905d61c38b93068a2bd206fc02100f20e3c41b8fdb107a1e94015875109164a0426e81750ea613c41ad81ad16122fbc9868835241e2a1c31982e704fe062493880c301be04f45f284d7074a10148c341ad871e20f43d288391042203426e82d71656029c9868aab04fe062463892370bd21d9c35487b318fa1b6c364817d035a49c412780b902720bb40fb80d1059a161c038929082eb122c940817381960b5c0a2cb0910822fc2065cb2b1082326a015c0212502032c015814505262e649e693cf034e41448da806b02120c9c0bd909f02ea000429d4145804201e494084dd019600ac1c78837203e3f6c41c814502e6085410e82d5073d08765f6810d17c908562bc82a3072905ce1c78839106e407c7ed84dd02e62e3a0a2c48b09ba0d3c0a2402b80560a4c5cc93cd279e069c8da810f021205ec84f84d50272026a015c02b035f078413e819f0a42185c0d781ad1d3100ae01084dd00f20e3c41b8fdb10723f7480f93950cd61c8c0f7848b00562dbc23e892317260bf45c3811b0ec20e9414a85f10bfe1abc007845f0fba214416a8a7904f216a42e582811ef216e47b8402b8826008403c848b09ba01b41c788391fba4e54015862e837b40ec080402b9eba1bbc18288391fba4e5463982fd05aa1d8455086a90b960a0411183fd0055067e13e81e1037a0a2c05582bd05e60934062821c8197008403c848b071e20dc7ed80cb042a) (ReplayFast.packedGroup 6 0x10c41c883b10423f743d8898118ca0a4c0128c5b01962c7c17f8ebd02361aa42a686ad0be6488415b80e702d634ec06b85771709035e2458407008620e4410842b10761ec441b88271fb63d747b286ef0dee46d427f810310060c648ed812a81970bbc0138a9e815f003c002802100f2010c41b88391fb63f746328c6301024fdc58f82511709003e002802100f202bc5f1804310723f7441b8fdb0196160458f8c6509160bf408d85f3008620e47ee87610d5226043e584f90ea20b5415082a9153e00f45c2830503be3d7412d86c303fa1bbc37b812d025e028c111800f188e144403b80bd059d032e0d78b851eca3162057c00517c600140108079014f318c2af8c648117127c1df4057a7ce1b4c97582930c26181ca1381a70709002e14992211a760adc9e793cd02d6069c02b4005800a4c4c005406f845200ca02cc7550e1616ac1f79399088e1dea021c4f50815002e00280e30016001426e80210086014427a848b0a1620e44218fdd0f2e48e416d80c717b609ac17292f51a85010e021800b000a1d5426e80211ece141402884f50a1620e47ee8059011618b403790790efa196c0d984011c9e39347d98fb7095612b426284eb06520e941dd87ab20c63faa045c05909ba13d428588391fba20dc80f82db0cd61dbc26e846516d2242c5a386590c1215742ff85f105b229c493880b901860ac40ed821d0af611fc32586af0a0d016626e84f50a16210c3cb82db269e2da2021c00b000a1d5426e8021008613d4245850b106e210c80f87970a0a022c83c877d014e10047d984ab03e641e43be8059015714143aa81e10266196c160829904d9029e2c68633044a198c16881e5213e0b041de836a81171374002800b0086014c97a805985b61d5416c80a505a22df2029c48b09ea142c421879705a20b6416d80530b824d3c6204053a69e2bb2021c02100a1006e14993cf0035002e00284dd0042022c03c84f50916142441b8839203e20347ee80e309ba014c1d2800b00b2029c91c804307890166935805880174bd483c815f02e900260058009015e0cc2045c08b01c60012045c00526261374214848b09ea142441b901f000a022c3be90790c6600842008fb3095607cc275842909ea14143aa8025091a482405c80d681174bd426e8429091613d4284883d0f4a1d5405580250b56032c6398b9301162ab2065c4dd091613d4284883d0f4a032c06c808b06ca2e4206ccaab25ae2a8a065cc7125ae31a2055c0ab19360b5c5f840ab885213d426e848b0a1220dc80f80ab25ea032c935846881af44b417882c081972e442af8b6e815731c42af8be4811701d4259401b8526006a035c1610eaa427c0f18293279e05bc0b681b304521dec045912c803748340c0871b000f0644828400580d6001c010807905b2122c27a80050156032c14986ff05b642d406b821d0996059c00d80c303ce085c84f83170002084c15b40d7866e4fa457740cb815601ac00382d9000a0b6c1688c43163a2a6c01e826b05ca30fa055c06b000e008403c92f110861e5c41c8fdd000a01b416d80ab27d22dac063825e8157112c9a780c716d901b602a82d1170101ae003802100f20b64245800500d601b4050c1c5075501b610a82d1153501ae003802100f24bc4421879705b220e441084dd000a01ac012806d269e0b6c04d85ab004e1d4c692409b95de1984578406d950a009c5e1406b800e008403c92f110861e5c41b901f000a0b445c0934f188a4e5461f857f183d015606382d11639009e1498161056a12dc90640058042001c0138055071e0b6441c8fdd104220dc413807909ba2b3437986ef0696026c00293e900d62c0a002c29309ba2b3437986ef091601b48da90510212043c05084dd159a1bbc8da810902064bec149912b0c661bdc37a84f911d22994582806f15f6172c29882f9086a15743b18407063234fc35486b70bd217c42549221056e13fc22f81eb06b2039c0b59043100621449ae91790856001488e813b1d7d026e1c788430f2e137456686f306960dcc9a7835f0405015616c807909ba2b343798293013601543a984f1014a193436992c71732053415b40a59fe216ac540405580f21374245838f10861e5c16c809b05262b3437986ef014a07149e68293173246d49e790510212043c0bd83270a4201540b481911505029603c848b060602941d58bdb01b241b2052c251004a2a042558e5d0b55026e1c788430f2e20dc3e984dd159a1bbc18181c904c60b841498b99236a4144084810f02fe05ec117909f0172135404d40a189961bfc10982b7244234ec0cc816a812f1b4c06f92c680df2c041eb8b0480db0b64232806b899629c202bc3df2369015697e88391fba0df43778b5104ae0be42ae87630d5217a491083e9043e04948ac806b236900ae32b9050804f001c26e834b05a200ac0138b1706ae2c3a013c02b000e0b4426e912b0c6601549da82d9004d015626e82d100aa0edc5bd405585a213741b9834f183100de9da8a988057001c1c782d110722034010807909ba2b34379834b00564e5458c930924e649a43548b110bd2107c0738547013a48dc587402b800e0e3c421879705a220e47ee84dd225618cc56686ef069600ac867830d03920b6412b8af324b21102015c00705a21374895863300560be401b8b7f276a0e0a01bc2d109ba))))) (q (q (q (ReplayFast.packedGroup 6 0x41440818fe90cae07040c880c90e8e033c0b4903d1f124aac34c831100ca143c2028513106e20e442888270f9621fc2308f570df22c0418a8b44801f04540868723187a2f6433e830104c6014427a848b25f6347426d8529078e20e417b882116ca0b640a2800f004e026a086c01b23f64c4c086812f16fd043600d9313052619f4028815317be043441b8fdb23ca0b643778a83236a235408480251782136c1a58b0506564f82086c10d08122e749188bc082a74c4c9788839108620843cb82d9018e054c5b6812515e1054e18a815315a22d240aac4db004d054e0128cee829b0c5460c414987fe006a0a2c3151a0904be6228315183904960b082810741045608a931300360ed417c84df024a246c5c08303025e010c2458839084e046c76e80ff1fba09ac37b86f50bb6162c2ae412f89be10a41a58af2824b006c1da84df0eb60a4c33e80510086122c41c88211fba029c2ae82d90bd21aa42a6800b024a0c0c54288d525f628dc27783e906262f0c910832b075e101c073812da78a0f9a092c4f505f2137c1e391d504d63b7407f88e90dee1bd42ed851c822b4c4c26f875b269e1fb440d8043054a014433e846c821b127428740f98c76190427940eb9966313a06fc0b9045244b206cc02b02d1032e28186e2816f0bcc12382cc814313c491f817c812f18dc1328f8a8123077411891588103101c0d4406f89f64972015c189034e4eda00dc0090a0a1d540028021012e0094149909f00f200ac9f4806109564bc442187970036020411e8fef0dfe079c3b3862b0aca0aec07c80f300dd020616d80a117521704092401b80f2009403092f11072208441b84f127d2122c27a8755213e0a4c2828c5b2132318c00d840706ea0b7454f816711aa17541428dfb1bfa1eb41d184d700a6024405b40538a8e0cc407380f3012a48f420c889f0d5232d4646402b8056025c01289050042002403c804310861e5c41c8fdd0eaa427c002931300a602040f3821d05b6028616c8ac681030204050405380124c4c0158097004a241401080790086210c3cb800500a6031c1dc40819c0a2eaa015c097004a2414010800900f2010c41c8fdd09160a4c3aa800518ca0204630802b0b82003c8a48a9f04ea1852040d31318b2318c0408b1f04a217045c28a9f018202be03a826101e1025e00480e300124c4c04b40a789be182204bc005004201e40658096814333849a78ba8812f029c5f1401ba626318c00d82dd153d018617190790efa195438a81b303420fca015cc61006a2c7a007c70b0ef64e642c882930eaa0562004c005001e00240108cd50056319c0308009000a037c633402b99be319c24584f519ca154c41c88431fba1e5c1c881b705b22cf45d68acb04f6100413b8f768013003c050875309e200240158661012d00ae00780a1000a02bc004848b09f200ac18180d901d6136c168850f108604541c9879716e24c6c10a8b0c81d70d5c34340d985a2302a015c48b000a318406c909920d217a42d2850f170a20f4015887103b219d206cc00517c63184021883710723f6c41085a1170a00ac0758c5b0f661aa406c876681d7318402188371fb616845c2802b20d203662f492c118b100ae630837504ea085454f40098142001400784f10ea649a4984802b0526427c2f0849b083a082c004821105e2151c0a981971a7900ae01580cb85b609a2050c00501d6003c0108051000a010c421879710723f7441b8fdb091603642d080a118ca2eac1be82d905a21bbc56484cb181d02860028043106e3f6c24588391fba210c3cb80d90b42008401a80cb163e2e14050800517c6085416a8a9e81b313e46308cdd06060be402583c706fa15741688cdb0dde1aa406c8c0a81970c0c15586090cde03fa007c10d001e136c26c8005019648d493984848197003c06582ad05b64262065c00501960b6c012826881970094065410d800a003c075c4df120a31940758ce105a24bec60740eb85a60094607400f800a03ac0078c6705a23044030d3e900c103ae007800501d604349f480af0916010c1be883910861bbc37988210f2e20fc66482d9158e132c0138ba9024b031c59c410d81d60c0c27c80050042043498481a3272a16cc0f880af09160f1c12b811503224622086c3db09160df4379826881d713e43a88005004203ac9f480790916010c41b8fdb104e318c41f86f3241e20d462d82e7080e461c3eb83eb18b103ae0108079008620e44108021000a01e406592732612316c35487b317c5032e002802b97c60b5c631400f800a0084007802b19aa3394021883910863f743cb855d0d52032c67180eb0526002c9108d3b056e2cf40b580c70aee2eb2075c00501bf0b4460840cb8abe4b946088025199900ae0078005004200ac06580790916010c41c884310423f743cb80df25f6332c16c8ac9007a009c59d80c71755037e1be86ef000a109c2ae86a901b30a4c8da800b244234ec15b822902d6079c9a7826b15ed032e181866b000a02bc245804306fa03fc41c88430dea1bdc7ee879705a2303c4a9855d0c1215342ed811508be00f442c8b71018e1812057c02100f100ae18180af0916010c1be80ff10721bbc37986331fba338416884270aba182460682570d5217a41498691056e34ec01591b4815f334c0258cd0801f0014633800f000a008405780790916) (ReplayFast.packedGroup 6 0x49631c84f7248220dc41e87d3203e21c41fb823302e219dc2d185c2823f18e412e85b08207134427384b1089903ce04b88150ba1025e06083f480830e8c9df40298082003c0a6818d00c2052404b802901e6049400d40f38916114403085050eaa0304287883910420a4c0128f85003613bc07e84d701e6096c5958b2d1646020407384bf244103ce012927d013a04dc07984190e2a1df204bc4f518e231cc081811e80d728dc282875520c2025c5dd80ad0dc20a0a014c0610292053c081848b08a2030403580250052095c1d0801a805312ac0f780f10c2a0da49bb877d0d063be47d88f3306463ebca0185511e9600a47a74103891613d46388c730036137c9c992490a16039c0818c68829f052424584f500c2053c3fb8061004a3e1428588391fba1d7c03a80d6829f13d4638811f18e505260308148829b4c4c0204149878201420a2cc6f18e60d1c590412f87da0c62096c64706f1020e40d881101050106007804081af030421285d080ab04e407b40418082006c27680d702923274107883f190201549708c9920360ccc2f4812c80ab4d5430c86a900d231d402e9241015e20e441e8aaf10421e94097825706da0abc02a8428825f186426d810d109a027462b854707f6039c11a83e2825b16c408ac63918e9035e00d804107fe20fc53780d700f20c1418a8c7118d21bcc26d8edc81af20fc00e8a6f062a0c1427c8c71164231a40ef825b09b649047ae88370dde1f4c1499419022602e4a0982cc8083010408a867d00a20c5463983150916006c2778a3709be010c7ae88390dde2084012898918d246d411480d7015a20ac93740d7860a122c26f80ff0c7a3d7437a86a90d6e488407380d6822b045400e831518e613e4638811f96420bfc012837f18d1045602887cf062a04547ae86f318e1045626f84db004a31fa020c01b022a047c020867d00a1010664f848b025a187405a805d27c602bc020412d89be010c41e87a510723f74410848b09de2cbc1b682ff0ec617a463a805d021a213404e8c5720c204dc1fd8c8101ce0f8c20393c4823f327c64c811f003a10bc5978c81092e0d4208fcc99193e01449408347165e4e4c92480e71902107c354800a822b327c00d8c9d041e045400e8069023e31d208acc9f022a32649408c7500ba02bc0208125023f2cbc1b682ff021a0dfc04e90611901045626f927706a220e45978821272610a492480e701023202086c0c124f9040e89f808081fb1354a1240c98db2002a052cd0d0c723512048c419271a01ba007c0a50122003c16d8b7c814b024400780a501920b6c58182f704d62ed400d80fd01c62f7207ed3ad235a2f5c26d8619147a2efa052c091001e0b6c5ed8bb50d1620e44108fdd014e15742f486a901fa040c5ee875505b20292081c2ab04ae09c497392d881fb2f6c2ae86a9014e17a426f8b0308ca0d2c5d48bdd09de00949d183c1244211545df938900a2031e0738131080e04b2048c091001e0b6c06340cf8a061d4c1e98bbb0ca61652063cc1b08ea0c54319907918850246063809101934b8400d40c78036024400782db019e03f406387ed1036032426d8ced010a0c5468d80611a4503f65a38085062a2d8c0308b6a81933f4406440cf8dbe28f483093550bd202742eb8b47010a2d8a04dc25723f90246007809108520074131830120da009441282db04c634240608085003603c46a180b500ea18749f18aec8123098c180809100a241b41318301004a026a048c26306020084281809109be4d3c1cb87ed0d52206c7e88097019317d42874097881e03f4830849900060f3a048c26301220c0404b809b85b62da46848d2105ee13dc26d906a812f008451b810b0a06103c07e9061093202b41958003034a2eec1e783ad0d9a1b840b4834d252a1c641d84091862a098c01285f5084e0d22032c705082101560b082b5241a039c354841e801f019400d8055001e10a431287a7023e41a43548b75083e01b60739392801f0154007806502922bcc048807925e2210c3cb80e30a2a01b2048c2f724c62e042d78b7280ab019400d92e1001e021403281490122025c03c92f110861e5c0718054812f498c60f409189f20d3c2e983f909b617a417b90691621019603282f909be003c00d866b04ee46b404880970852007427a92f120da47e441c883d05ce17a416c8fdd10e21574354809b0a0a002c53b870b278218cc33b859b0e8e13bc05a939301922dd4254840708e60e8c9cf40c9844610f493a409b80162e0204bc091001e09dc03284df05f246b40c38b0715e61d5428287728123003c13b8065030e021418081b720da1fb4214881b0a1e125c5878079085e2cfa032c00f00ca2dfc0428c1c80cb003c04885050eaa019416c8a8327461c2c9cc93c10bca064486a409180ca2f7c048842925e220dc7ed8f87176d02460328bdf06062c1417b85af26361fb440d809680cb01942828301010a09dc04b88370fa64e8c38593c10c66024204bd2f10a1e01e424b842f19dd019600d80650852492427a92f1106e20e416c8fdb1042488c692815515e101963358085050a34343358665012d003e08a810d0036003c989806516f6053461f406589da4c4c3a98723052619f4369811f203601e484f8d3b056e3b6c14283330bd2187c30684f5091607748c581ed012a053c0cd81a70592)) (q (ReplayFast.packedGroup 6 0x7d419681010bd2156497b85b08203042c0a7813108864cd426884031c19038e9c981f301ea057a06fd31301c5034e3aa9393016a078481d8101044e011c12b82210bd2188c308867503624d5a05ec347164502de05880b6812f0f4c30580b70186031428f40118bd2187c30686750c660042033c4e926da18e405e809d012e0c942a383a300cd02de04e80ad01be034a030c71d050e062405b856b0cb6075414d806081c7038c08141498226506405c8156816f1d5438e80b7050d040e0ac82d70206038416881c318f9040e16b815901c20bf426f8079008620dc41c883d203e209c7ee87a510e21d8c3b085e90d520b4400d80790916141463e81490efa1bbc638810301ea03ec0afc1cb0c15040e03c84f509de1d549c981031656135c04a840501ba117419e8c5282932e4403c848b09ea141400d84ef0eaa31c40a48c53064a02f464a90b901ba04c4081415985ae0b4464d414981820522078c0211632133c60d40bd84ce18e49b680970cea02741d185e927ae135a039c073017a03c20aac4c124a1018e08981548017002c93d82c2805b17241fd81b9064a129c19a839900c60cac83b802d20dd035e03b849d01ad053e9df9275094e131a0a6c4bd07e101fe31884ab00fd04b63328b87171e41945ca4115825a0452047c483011d002e26d800a812f13dc04b4141a3aa0db2015c527005504fe0038b788253139c3714127984a0d1c610412585520a9c20f411d97fa0d1c5ff404f8042433c58b8b1b09be013a08bd2690c1a0902088c70b27b9042e0e7907881fb13441e740f785ea4eb2042ccf1178632040428d1e819b18d423c40cb8282496c1658439032a0dec8c78168818f327c63a8c9902522cba01acc89006a321204acc95068e326a017c02f18f5023e26d8409080e4502009c0130a8d02068a287c280d713a4065402180360a7c003802105260e6c37f821280a70e042cc402f98d218d46404021803600bc14f800704a200842288a37004a12ac4128e5d213e079c10e8293216a014a02ac459230d014e11c8e96805f006c14f8007005e0314029906100aa0caa029c29f000e014c017823b018a030c01084510956209472e8a37056500be00d80530042114414f800719b208741da828903de07849709249016a4e4c255882502d6397477e8ee31e6a08848a4808d005e188c86c80a902223f12029c29f000e014c03580c3043901ae14f800700d6014a036c35927d501ae99d821c80c316ec2e3816880a7014c09c829f000e0314010845100c2418407b832b0035018603084ab104a01ac791406180c241e2035c0c3018a08e47878009022e13bc4438eb080a7008414f800700d60094228912d00a604fc26184ab104a3c8c7d4845b1f8e41f4149928d04a61bfc0ca8193083a08e434f4053a046014c129406b8042114401288250956153c51b9147019901863be82490cba0c5a02cc26f0c6a16c2029c24d200622842c781f680430a7c00380790042042c51b8029839633640934005876a0012013c08f0045003e26f84db19dd002e2498508800f001c014800f16de018403c84f500b2009c5c892771072208424f800b0a0a1d5451b84ef00d64b8441f82dd05264e8c1428333171212ac53c80fd080e135c46a8053026202b4114822c80c30f040054059800a2e12013c00b24c62e3c03c84f501c62e4c1a3805915e9002e5ca800900162e4493b82dd14f220e441084f9004a2e2426d806100f2009c14283330c29018600e941902260a1419980b91e360474167400b971e19f403c848b0a1e20ec3d888391fba208427792fb1712136c0058333018e4b1c2f492c1170d002e177802714f1001e0038029001e2dbc0308b9309be2e1c27b801b1fa220e441093131722002c03c806b893e2e4c26f802517120dfc040806d0f91002e5c9801d0f920dfc0358b88800f00a40078b6f172a00240038b91001601e43798025171200645c3400b972a2e4424f801d15ea042c0058b930ea6506484f80b9012a07a42988a78801713e417f837f004a2e22003c3ff1726137c33e80510916010c41c883b052620847ee87b1018e002c9e693cf05de1b1c0b481a7000e29e2063c2931726137c57a87c9088a046c35485e909de4bec91080fd018e2e22086c077109a07e40da40f3800a302a057c00517c500a60868029001e02bc0a640418bd20102057c01d00f213d428287550036122c9c980b509de4c4c5f780af24ee20dc80f8bed17ca03cc31c84b5012d02be9c980e7091618740718be517e21a2c06084df107202bc4108a8701020a045f385dd0d1e03d417688d502f503ce5f6826717ca18e407985b1074617a41f283e7277e12e2086c029001e05340ac815f029e006c2778bef16120a145f6849f06a249dc5f88837107a028480f87a5024a13d45f280c10c72047c086884d012e17a404e81fb17c20e8c9cf8f26824b003c0148bf102b22fbc0a68079019e2f9c5f280c10249057e00d80e317de2c248688bf1093e096c26f815f00f213d4244837f107220f45f38fdd0f4a1d8c2f48be501820434426809d21722f820afc0e317e2137c24f801b17ca13dc7e880d706fe20e403b8be71fba2f840aec3fb0942118a0acd31302990556388921e82a712741a0414f84ce096c58b414d8052003c5f2831517e5052619e846f0b3a18cc25e86850ef5) (ReplayFast.packedGroup 6 0x2cc63e401d82f206ac0e5401b8022006c0708c81003a10dc2078c750d1620e47ee9251026a327200ec011000e006c00e855f193a00f401f401d8022006c0708c8119320bf40aa8c9d003a10a45978069068d00760088c9909be0084004800709ea122c21091f9165e17a40f080b503e6088410a91b7200e053a00dc011193e0044003801d00f2006c1a9803f85aa2aba00ec0110012001c00d801d19020f4c32990690c1a0b540d3800f155d00761bb829680370044139400f854617b492d400781220184020801d001e001c5c5801b1726103c01581351721007600382d109160104030805f00ba001c00e866b002200240078923170e2bd43e48b930a1e137c015811b107220f45c886010be63f74404802d0ec22e0c357833d007e0b54033c06708f21bdc0a3813a80cf03e42aa4061812e007202ec00705a2007400880090c3a02d4245804100ba017c85c800709de003c5c38b931706143c015833d107a2e44404836f05aa0c6c53c83e70502058c1d683a102ca069a02fc00f00be001a02ed395003b010402e80110cca003c00384290039017602e8041002219940078007003b0ccc14282d1003a3e2a02ec04109160044332800f000e017428788371fb60b4400e812d106a3f0c20184a7172101760088009001e001c02e82970d521e9c02fc2d1003501765c48baf01ee2ef2020c011001e001c1688b94803b2e3c31a8b86801f017400e831500220024003800f0082127416880438b0600b46244041801e017400e800700be010403c850305a2010403c8011001213bc18a8c73005631c401684a3189200ec993404185a219ac18a80050022002418284f9131231cc26f82fd0056046c28580ff1eba31c441b883d0082190c31e86f5005a1e9412d86011892138416180730146027c288828d081a03a408280da801f007418a8007001e125c1688c68801f007418a84f9000e017c00780430a15017e04b805d800e007427c831500ba14a403080110012019c245807908520a1402f82d10289019e003801d062a0174287406199d617ec634405d906e3f6c2d082d118dd010e41b8fdb1eca0b44247404185fa0c1441b88391fb63f743bb87750ec21d8c321863d0dea1ae428e401d800e019c17e80110082018402180790852050416884df0022002463a868b01ae20e400e8c5680870104030800700ce0bf426f80110012157c02182d1106e20e441e89b118ea017464e901f1fba1e94404802d0ec21d8c62b86af0d7201dc06b833d08de0dbc068884f0c7e01ba030c00700ce0bf407084df002232041c48cf08083001c03382fd09be1d6c00880410852031c1c48d07030e2d2a020c067000e038403882fd09be1d6c008800909ea010c030883718ea017464c80c7203e475c8fc80b5008101c60088c811a3e0c041318187169e41b4214406780ce0044042800700e2001c168801100124a5c139800680cf0214008800900ce01e4214838b050a199402f80a51f15017e281875317760ebc984926901260f2c2a393af087e017c0bc4067810a001c0088071000e0b44245875309ea00440048c9918ea017408a82670a1e49f42d88083106e20f404e85e910ea407c3d293bf099a019a042c007010a022c04bc01123f60022042c007002201c4003829f0022021433284db092e025c21480a1050a02ac64c8d0705ea0e22055c38b0022143c41e87a505a22cbc63a8115023e4db40fd8f2a812f03bc0088009083e1b3c008809709b60b4464040978716004402188390f960b446408b2f01de107c0ef82fb0d521d9c2f4812503fd0246168800681170044038c2d1193d01be42c864508bd018618083668057137c27c808a803b3f740ae401b800e2e4c0708b888023037c00892f5000d0046010801d01be004400d8c3d09be040c0798c1905b63f4461d88391fba029c2ae82d90bd21aa454a84ef20f21c2c32e865b24b6036408781090b8a0cac3a38137024604e42b680470c15006e037801b00f2040c1a187090589006e00e827700c2004406f801d0036040c27792f110861e5c16c90d110723f7441b84f508a201bc2828755060e0b9c174807109be029c1a385e9161e299c9168101022200ac5888299012101c600e80df00220184868801b020613bc97888430f2e0c1c17482e709ea0b6441b845100de14143aa8b1b183a2a640808111024e0a6414d84db012101be030801101be007416d80f1188101860818133003602d428281e10eaa1df483c82c10d4a07d4121821a8023040c00d831d003a037c00882db18750046081801b06aa028418e801d01be09dc08584f7002201e406782db184614a441b883d0a56407c3d280608023037c18e8277021613dc28282db16324bc441b8839107a210c41388210f4a21c43cb801f0022025c17382e90cf6308c35484db00de49bc1e68119025e0b3a00ec0df17da01c45f88103015e2f942678b0908520074345883d10e2122c05580e301a502ae282877d0efe01fc0f980aa80e3037c5f68103015e037c5f284f7063a2fbc1aa80a1161249dc1378837107a0b7480f87a5150e02dc5f480cf00c350640898149017212bc06a807100c102de06f831d17de49dc41e88710f4a20e4410809717ce136c28280110cf61aa493780e7016e151a057c0df015d042e16d8c1a8207037c003410182161c2c83c91830c66))) (q (q (ReplayFast.packedGroup 6 0x1e5c30682d9003e069c007c00f14cd008e0058003060600140f98007002200249c980f50396006c0bc81e10326095428786330a6e20da00ec499066a0c3c07d8032800700040108011187e002c16d8c43000a001c004801b05b22a6c10a8b1d030e31141e986d10452000a005c005000200840088009001613e400e848b093e1274214807917da2c245f78be1068e34043688bf0803b001400584f900020084011842900f22fb45848347003a2fc2011c00b000a13e4000802117da143c41e887100462c241a3826f17e2005c5f290690c6a4082011c005001600840008bed0a1e20dc7ed80070022002400d8355016a4e4c0f98bf101ea08a45f280332422133416f804d277d002e000802100550016000802100220014005848b092e10a46138c21162210b4609400b801613e400283030a1e20dc7ed87770c66210c3cb801f05b220e47ee80010042008c58b8f87161d008e00080210022002400381e106aa02d401b84270136029a005c005000e0044004801b000213bc0108c3f184e09dc28784db05b620dc42182d918861e5c54d821506a62c7403c8187263613d42038c4505ce0ba405087ad0746008c60080490806497c00540238312173c0eb818b00fa08a43878022800b00040108005005f125c5f3400580420004003802b09f2143c41d87b1107a1e9441c882100220024277800517da25245f384db005e2fc41a38b09085202d49c9840701ce00542158215150e221c2d380751cf604ac0468031020e04140a180a8805f00840038011001200fc010800117da001c008800906aa2c241378be709b6252401584f90a1e20f443884ef000a01e45f28635019a4b0433b86f70dea17a42f785f709fe1d9c82186a9083e023c07380ed259604dc04e800a805700445f94029a3f62fc2000c2d10001006e0618cd88007004400480070ece183430f81a724b5000600d8011001213bc003802f0eb6137c17e8001038e000c240848b093a0144015840f00861a2c41c8fdd0ec21aa49b58449065e03d4014402b8056038401080110012001c63e8c4b07f600f459181771545000e00380110012000401782fd003600ac26f875b09f213bc285811b10723f743b086a90082016c0168003006a0144251840f1fc2140c9b580fb01ea04c45dd803b03960f2473f40358002006c0178007002200240e3804100560bf408d84df09f2142c41c8fdd0ec21aa402d802d0d5e1ae441e88090cd6008402e85f3007a00440048491010e017c01a8a9d117a01dc19e806706e100d603a803480bf021c6248aa100ee00d202ec03d05aa29a202dc4f909be142c41e87a50bd2001c0088009038e1d6c5958c71008e314c03b805500a2016608680b92831015622884ad067a3ac481a8fa8808f004400483fb064a42e406e829d1ca204c407e404181c2001c0158c7d007a0b54551403582a23a3a000c02f003600ac070875b09f20004240848b085201440238725017a31ea000c011005e1d6c17e801b0056137c27c80210012001c285811b107217a47ee87610d520004020804700aa00d42518d0127d5015600d84f9005e1d6c01580070022002401082fd023617a426f850b10723f743b086a9000201040238751028a01649df814f07460eb41d7832d065e0f240d382291c9a3c8402a8fbc80b3004400480ad0162027427c84df0a1620dc7ed8007045201641a385391552062492d92ff054644547ff405989f2142c41e87a5002200240038b29019a1bbc007832114d1011e04a8b2a8083078405a8221043e09ec16a9007029e2aaa000c01b09f200bc17e811b0bd2038401080110012001c63d83471646078405a93930442011c00081bc806b00d4592402f800e00bc02082d5155a00f416b8c9a8083004400491fb005f00440048007005e01042148079003a325c596826f283202e406280c302f212640a98c54803b0044004800707a6506406280c300390106017801b00220024003848b0082325c28788371fb631cc80086ef001e0b54556400f89de081400740418916006c0088009000e0d541e98653002e41a42f4860d034e003c16a8aa914d2016455040178916143c41b8fdb000e0044004802106aa028422884f9044a045c0ca80410dde41f42c385930ee2005c02e8f3500da3d4c7df8fa90a96437c02d86350309017693493090ea612b482c83590a8e0f641e8815b027a10c2020c117032a0d54050822500820a2416582c702720afa020c1170ade49a41e9819b00823cd40368fb31ea6100c1ec83d503060cd42a380811f3501060cd92692612045c1e98451095a416421d83590b76151c05683d904523c847de8f511f2a3ed4379914a805f006c27c802100220024003802f085201e4089803f192e3e1463f8145092e0b540668aad0dde496a01fd419022613bc01f8711019500fe277930924d2472c93f861f01121ba414d82370a4100be00d84f90042001c228848b005e325c7c28c7f00fe143414b82d5106e20f43548aad1fb621c410a8b2d04de051431a9421200100be003801b004200440048355014200fc0178c7b18de0a5c00c82d50d521bbc55487670312003c92d82c70c3e183401c81391ffe03642c284d2805f001c008800909160d5498492690d5217a414b8b23005e167a01fc48b08a2006c008800909de008425593090d52472c93f82970112) (ReplayFast.packedGroup 5 0x3940e684368003187401190b9038e008406092e100924c4c00e83050c8e1c9c0038037008610dc000833d08de003c40e86ef0f520b54426802904ae058a028c2450045013e7f380228083495c0114035806a0b6c16b8007006d00d602082d1000e00d2000c00101d501360008c7880970004641404980023242023c00118bd010e0008c4e80830004647403f80022c5201dc001181100de0008bea806b000461a4033800230da018c001187100be0008b2680570004549402980022a9a011c00118d900860008b8c803f000460b401d8002324a00dc0011a8100660008bd4802f00045fd40118c2e4fd2007c4fb0ef2229c45490130f26053422e400b80022c9c7f18c90801300049c1400780020262002c0011a05000e03d8001800200840088009000e000c0e380050016006400b800f093e127400d802d17fe08fc585401b963208fc620400f8016008400380110012000c0e38019000a0c0c000850f106e210c7ed879723ca0b6400f86ef001d00660058005002200240038003038e0004010801b092e2c448fd823f0031006e002800b002200240038003038e000401080170032012c213827104d6299c01e8b188033309458d84db0695002e001800100420044004800b0032127c24e8bef005a2f8200cc00b000a004400480070006071c0008021003601e4584850f107220f47ee87a500322fc486884df1d7a046c3548d0100b22f8200dc01b000a002c0088009000e000c0e3800100422c245f28bf121a21a2c08d883d0f4a0074016803d17c22a1c248808700ee052a00ec0210002001c00880090006071c584801b17e2137c5f2868b10723f7475e86a9000a434408d85e90016011c5f0807700a9006e00880090006000401080198eb600a2005c001004200bc00284f9002200240038003038e00040108017003201e45f38bf121a20dfc5f780010022002400380030042071c5849419007a002a00cc005002e13e40088009000e000c0e38001004225245f38b0917ca2fc4868852902360dfc41e883b003218042f98bef0f4a1ec437b86f509fe00f4543807503d24a0c05f80bb014610cc08283dc802f004400491fb0005002e05c81e9150d00160088007000600040108bf305b6310c16c803d1535000e00380110012006c0008021000a002c00184f90606005c240848b093e127421480790a06008c094804f003a0472011cb19187610b460d40178016000c1818005000200840088009004600ac2878017108601e43cb806b003e0c2200bc00b0006008c00b802b860613e4000846b009d005e011800b00060c0c00280010042004400480070ca6143c00b884320d2)) (q (ReplayFast.packedGroup 4 0x3627e83031faa48a2005c003000e002c00680150065003601a8007001600dc0278031005200f400f400b800e0b4401a8013001600a401e801d00f2044ca0c844f001a0394175818f004e04da00ec2d1006a004c0248029007a0084027804d0d76138c077801d24de207c3e9901f007201440234039805200f40108001005e00240ef8040803f04fc01c801e809f14149228034808b013c09f4023808e0114011404f803e00ec1b180308097087c0f281a702c501161b1801c8057001c168813e8053001c014401185020042007c077001d00560098034801f001c007401380ae00a402b92690c36004c0d185b324e602843098607034e00ac03181910e92012c0eb8015095100ae01585b3034500ae0229268805300a416c82d5006d00a601482d100550116939867f0c3618640278057037e014c02284f10142004c0d185910b1e012c443839c80a7184c30381a70952068c2c881130595013e93486130c0e069c3a44039840e3d9200ac0392096014a009d27323f60054009404b83a2074c01c8470801713bc275804d000601240038037039a489c02588931fb6008c00581af00423d9483a801c8087013c00e401985a200ca00bc01700420c1400e401786060c0400c400f802e0b440214001816a001c01b92e1009200040269393038e) (q (ReplayFast.packedGroup 3 0x9400c4001800a00540008007001200fc9bd803a80130b4400a40058006001401e8028800b005400080030026002c3938079000e00248678005003600343778010800b000c005802d001e000c0058011003a000c0058013000200540038009219e005c18387eb0f4a1c9c03c86ef24aa001406a401d80560052002c0c1000900560018029007a00840008043005d004601485cb09d601943a187490daa10ec21f8011053204dc058832b015a043c36240118052235416382c9032204240b4819d06560482000c0030002187401480b50502004402540018002002c0648003035e0b440224001800606bc01080010045) (ReplayFast.packedGroup 0 0x278035002a000c009800b0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32530 : (runProg 6 (evenMask 217) (s32530,get4 s32530 0) p32530).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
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
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [12, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [12] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [12] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [12] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [12] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 43] [12] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [12] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [12] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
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
  have Z6465 := (m.poolC false [23, 43] [12] 0 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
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
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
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
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h28 h40 h64 h72 h76 h78 h79 h80 h91 h94 h103 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u96 := (R u80 (R u79 (R u78 Z806 78) 79) 80)
  have u112 := (R u80 (R u79 (R u78 Z807 78) 79) 80)
  have u27 := (R u91 Z1360 91)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u93 (R u91 (R u79 Z1591 79) 91) 93)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s32530 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3644,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1118,Z4652,Z1118,Z1118⟩,⟨(R (R (R Z2080 u72 72) u103 103) u112 112),Z5616,(R (R (R Z2080 u72 72) u103 103) u112 112),(R (R (R Z2080 u72 72) u103 103) u112 112)⟩,⟨Z2752,Z6472,Z2752,Z2752⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3852,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1240,Z5337,Z1240,Z1240⟩,⟨Z2242,(R Z5737 u96 96),Z2242,Z2242⟩,⟨Z2872,(R Z6740 u40 40),Z2872,Z2872⟩⟩,⟨⟨(R Z509 u76 76),Z4347,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1555 29),Z5427,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2420 109),(R (R Z5830 u103 103) u112 112),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3026,(R (R Z7169 u64 64) u128 128),Z3026,Z3026⟩⟩,⟨⟨(R Z957 u27 27),(R Z4517 u96 96),(R Z957 u27 27),(R Z957 u27 27)⟩,⟨Z1853,Z5520,Z1853,Z1853⟩,⟨(R u49 Z2590 49),Z6049,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨(R Z3263 u95 95),(R (R Z7672 u64 64) u128 128),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3708,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1146 u94 94),Z4681,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2150,Z5634,Z2150,Z2150⟩,⟨Z2778,Z6556,Z2778,Z2778⟩⟩,⟨⟨(R u8 Z251 8),Z3880,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R u28 Z1311 28),(R (R Z5365 u96 96) u103 103),(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨Z2270,Z5754,Z2270,Z2270⟩,⟨(R u113 Z2927 113),(R (R Z6828 u64 64) u128 128),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u28 (R u12 Z575 12) 28),Z4372,(R u28 (R u12 Z575 12) 28),(R u28 (R u12 Z575 12) 28)⟩,⟨Z1736,(R (R Z5456 u96 96) u103 103),Z1736,Z1736⟩,⟨(R u49 Z2505 49),Z5850,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3046,(R (R (R Z7376 u40 40) u64 64) u128 128),Z3046,Z3046⟩⟩,⟨⟨Z992,(R Z4538 u96 96),Z992,Z992⟩,⟨Z1870,(R Z5551 u103 103),Z1870,Z1870⟩,⟨Z2644,Z6160,Z2644,Z2644⟩,⟨Z3392,(R (R Z7767 u64 64) u128 128),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3763,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1181,(R Z4706 u112 112),Z1181,Z1181⟩,⟨Z2180,Z5650,Z2180,Z2180⟩,⟨Z2804,(R Z6604 u40 40),Z2804,Z2804⟩⟩,⟨⟨(R u8 Z310 8),(R Z4271 u96 96),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u91 Z1402 91),Z5381,(R u91 Z1402 91),(R u91 Z1402 91)⟩,⟨(R u45 Z2312 45),(R Z5794 u103 103),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2972,Z6910,Z2972,Z2972⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4416,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1787,(R Z5482 u103 103),Z1787,Z1787⟩,⟨(R u113 Z2521 113),(R Z5868 u112 112),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3099 u128 128),(R Z7570 u40 40),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z1018,Z4576,Z1018,Z1018⟩,⟨(R Z1946 u40 40),Z5570,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2667,(R (R Z6231 u64 64) u128 128),Z2667,Z2667⟩,⟨Z3498,(R (R Z7826 u64 64) u128 128),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3817,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u8 Z1207 8),Z4731,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2212,(R Z5721 u96 96),Z2212,Z2212⟩,⟨Z2835,Z6660,Z2835,Z2835⟩⟩,⟨⟨(R u65 Z441 65),Z4308,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1470 29),(R Z5409 u112 112),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2334 45),Z5814,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z2992,Z7019,Z2992,Z2992⟩⟩,⟨⟨Z920,Z4448,Z920,Z920⟩,⟨Z1826,(R Z5502 u112 112),Z1826,Z1826⟩,⟨(R u113 Z2553 113),Z5984,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R Z3181 u64 64),(R (R Z7651 u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4623 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1972,(R Z5598 u96 96),Z1972,Z1972⟩,⟨(R u113 Z2714 113),Z6412,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3656,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1124,Z4660,Z1124,Z1124⟩,⟨(R u45 Z2089 45),(R Z5620 u112 112),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2763,Z6484,Z2763,Z2763⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3857,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R (R Z1253 u72 72) u96 96),Z5342,(R (R Z1253 u72 72) u96 96),(R (R Z1253 u72 72) u96 96)⟩,⟨Z2248,(R Z5741 u96 96),Z2248,Z2248⟩,⟨Z2879,(R (R Z6747 u64 64) u128 128),Z2879,Z2879⟩⟩,⟨⟨(R u91 (R u79 Z550 79) 91),Z4356,(R u91 (R u79 Z550 79) 91),(R u91 (R u79 Z550 79) 91)⟩,⟨Z1659,(R Z5432 u96 96),Z1659,Z1659⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z5835 u103 103),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3031,(R (R Z7264 u64 64) u128 128),Z3031,Z3031⟩⟩,⟨⟨(R u91 Z967 91),(R (R Z4521 u96 96) u103 103),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1857,(R Z5535 u96 96),Z1857,Z1857⟩,⟨(R u113 Z2604 113),Z6076,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3326,Z7683,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3719,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1155,Z4690,Z1155,Z1155⟩,⟨Z2157,(R Z5638 u112 112),Z2157,Z2157⟩,⟨Z2782,(R (R Z6567 u64 64) u128 128),Z2782,Z2782⟩⟩,⟨⟨(R Z272 u14 14),Z3884,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u28 Z1322 28),(R Z5369 u96 96),(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R (R Z2290 u76 76) u112 112),(R Z5767 u103 103),(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z2946,(R Z6848 u40 40),Z2946,Z2946⟩⟩,⟨⟨(R u28 (R u12 Z585 12) 28),(R Z4380 u96 96),(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,⟨Z1752,(R Z5460 u96 96),Z1752,Z1752⟩,⟨(R u113 Z2509 113),(R Z5856 u112 112),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u28 Z3056 28),Z7507,(R u28 Z3056 28),(R u28 Z3056 28)⟩⟩,⟨⟨(R u28 Z997 28),(R Z4544 u96 96),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨(R u45 Z1880 45),Z5556,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2650,Z6188,Z2650,Z2650⟩,⟨Z3399,(R (R Z7781 u64 64) u128 128),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3769,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1190,Z4712,Z1190,Z1190⟩,⟨Z2185,(R (R Z5709 u96 96) u103 103),Z2185,Z2185⟩,⟨Z2808,(R Z6620 u40 40),Z2808,Z2808⟩⟩,⟨⟨(R u8 Z354 8),Z4276,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R (R (R u91 Z1409 91) u92 92) u95 95),Z5388,(R (R (R u91 Z1409 91) u92 92) u95 95),(R (R (R u91 Z1409 91) u92 92) u95 95)⟩,⟨(R u109 Z2316 109),Z5799,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2978,Z6972,Z2978,Z2978⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4425 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1799,(R Z5486 u103 103),Z1799,Z1799⟩,⟨(R u49 Z2525 49),Z5878,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R (R Z3103 u92 92) u128 128),(R (R Z7596 u64 64) u128 128),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z1025,(R Z4592 u103 103),Z1025,Z1025⟩,⟨Z1951,Z5574,Z1951,Z1951⟩,⟨Z2671,Z6253,Z2671,Z2671⟩,⟨Z3527,(R (R Z7836 u64 64) u128 128),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3823,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u8 Z1213 8),(R Z5316 u96 96),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2220,(R (R Z5725 u96 96) u103 103),Z2220,Z2220⟩,⟨(R Z2839 u103 103),(R (R Z6688 u64 64) u128 128),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u12 Z462 12),Z4313,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u29 Z1476 29),Z5413,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2361 109),(R (R Z5818 u103 103) u112 112),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z2996,(R (R Z7067 u64 64) u128 128),Z2996,Z2996⟩⟩,⟨⟨Z924,Z4455,Z924,Z924⟩,⟨Z1833,Z5506,Z1833,Z1833⟩,⟨(R u113 Z2557 113),Z5996,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R (R Z3207 u94 94) u128 128),Z7655,(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z4630 u103 103) u112 112),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1976,(R Z5602 u96 96),Z1976,Z1976⟩,⟨Z2734,Z6428,Z2734,Z2734⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3677,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1131,Z4668,Z1131,Z1131⟩,⟨(R u109 Z2115 109),Z5624,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2770,Z6533,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z226 65),Z3868,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1278 u27 27),Z5346,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u12 Z2252 12),(R (R Z5745 u96 96) u112 112),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R Z2888 u128 128),(R (R Z6817 u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u79 Z556 79),Z4364,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5436,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),Z5840,(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨(R u91 Z3035 91),(R (R Z7282 u64 64) u128 128),(R u91 Z3035 91),(R u91 Z3035 91)⟩⟩,⟨⟨(R u91 Z971 91),(R Z4527 u96 96),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1861,(R Z5539 u96 96),Z1861,Z1861⟩,⟨(R u113 Z2614 113),(R (R Z6100 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3333,Z7735,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3737,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1170,(R Z4696 u112 112),Z1170,Z1170⟩,⟨Z2165,Z5642,Z2165,Z2165⟩,⟨Z2786,Z6576,Z2786,Z2786⟩⟩,⟨⟨(R u78 Z291 78),Z4254,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1343,Z5373,Z1343,Z1343⟩,⟨(R u45 Z2297 45),Z5777,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2958,(R (R Z6868 u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z4399,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1759,Z5464,Z1759,Z1759⟩,⟨(R u113 Z2513 113),Z5860,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u28 Z3067 28),(R (R Z7538 u64 64) u128 128),(R u28 Z3067 28),(R u28 Z3067 28)⟩⟩,⟨⟨Z1002,(R Z4549 u96 96),Z1002,Z1002⟩,⟨(R u109 Z1917 109),(R Z5560 u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2654,(R Z6204 u40 40),Z2654,Z2654⟩,⟨Z3434,(R Z7798 u40 40),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3793,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1198 u95 95),Z4719,(R Z1198 u95 95),(R Z1198 u95 95)⟩,⟨Z2189,(R Z5713 u96 96),Z2189,Z2189⟩,⟨Z2815,(R (R (R Z6628 u40 40) u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z4287,(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨(R u28 (R u12 Z1425 12) 28),(R Z5395 u103 103),(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,⟨(R u109 Z2322 109),Z5804,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2984,Z6979,Z2984,Z2984⟩⟩,⟨⟨Z894,Z4432,Z894,Z894⟩,⟨(R Z1813 u103 103),(R Z5494 u112 112),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2529 49),Z5906,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R (R Z7611 u40 40) u64 64) u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z1036 u92 92),(R Z4603 u112 112),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1960,(R Z5578 u112 112),Z1960,Z1960⟩,⟨Z2676,Z6276,Z2676,Z2676⟩,Z3534⟩⟩,⟨⟨⟨Z141,Z3829,Z141,Z141⟩,⟨(R u8 Z1218 8),Z5324,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2232,(R (R Z5729 u96 96) u103 103),Z2232,Z2232⟩,⟨Z2847,Z6704,Z2847,Z2847⟩⟩,⟨⟨(R Z484 u14 14),Z4320,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u93 Z1497 93),Z5417,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z5822 u103 103),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3000,Z7111,Z3000,Z3000⟩⟩,⟨⟨Z928,Z4463,Z928,Z928⟩,⟨(R Z1843 u40 40),Z5512,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u49 Z2576 49),Z6008,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨(R Z3232 u64 64),(R Z7661 u40 40),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z1101,(R Z4640 u103 103),Z1101,Z1101⟩,⟨(R Z1998 u40 40),(R Z5606 u96 96),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2742,Z6444,Z2742,Z2742⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3684,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1140,(R Z4675 u112 112),Z1140,Z1140⟩,⟨Z2133,(R Z5628 u103 103),Z2133,Z2133⟩,⟨Z2774,Z6543,Z2774,Z2774⟩⟩,⟨⟨(R u65 Z239 65),Z3876,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u93 (R u91 Z1292 91) 93),Z5350,(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨(R u12 Z2257 12),(R Z5749 u96 96),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z2893,Z6822,Z2893,Z2893⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),Z4368,(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5440,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2496 49),(R Z5846 u112 112),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3042,Z7336,Z3042,Z3042⟩⟩,⟨⟨Z985,(R Z4532 u96 96),Z985,Z985⟩,⟨Z1865,(R Z5546 u112 112),Z1865,Z1865⟩,⟨Z2626,(R Z6140 u40 40),Z2626,Z2626⟩,⟨Z3372,Z7751,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3759,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1175,(R Z4702 u112 112),Z1175,Z1175⟩,⟨Z2175,(R Z5646 u112 112),Z2175,Z2175⟩,⟨Z2797,Z6592,Z2797,Z2797⟩⟩,⟨⟨Z300,Z4263,Z300,Z300⟩,⟨(R (R Z1356 u92 92) u94 94),(R Z5377 u112 112),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u45 Z2302 45),Z5785,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2964,(R (R Z6882 u64 64) u128 128),Z2964,Z2964⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),Z4408,(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨Z1763,Z5478,Z1763,Z1763⟩,⟨(R u113 Z2517 113),(R Z5864 u112 112),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3080,(R (R Z7563 u64 64) u128 128),Z3080,Z3080⟩⟩,⟨⟨(R u28 Z1007 28),Z4563,(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨Z1931,(R Z5565 u103 103),Z1931,Z1931⟩,⟨Z2663,Z6220,Z2663,Z2663⟩,⟨Z3491,(R (R (R Z7814 u40 40) u64 64) u128 128),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3810,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1203,Z4726,Z1203,Z1203⟩,⟨Z2205,(R (R Z5717 u96 96) u103 103),Z2205,Z2205⟩,⟨Z2822,Z6644,Z2822,Z2822⟩⟩,⟨⟨(R u1 Z408 1),Z4300,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u28 (R u12 Z1430 12) 28),Z5404,(R u28 (R u12 Z1430 12) 28),(R u28 (R u12 Z1430 12) 28)⟩,⟨Z2329,(R Z5810 u112 112),Z2329,Z2329⟩,⟨Z2988,(R (R Z7008 u64 64) u128 128),Z2988,Z2988⟩⟩,⟨⟨Z905,(R Z4439 u103 103),Z905,Z905⟩,⟨Z1818,Z5498,Z1818,Z1818⟩,⟨(R u113 Z2549 113),Z5956,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7643,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z1040 u92 92),Z4616,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1966,Z5582,Z1966,Z1966⟩,⟨Z2680,Z6352,Z2680,Z2680⟩,Z3542⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3843,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1223,(R Z5329 u96 96),Z1223,Z1223⟩,⟨Z2238,(R (R Z5733 u96 96) u112 112),Z2238,Z2238⟩,⟨(R (R Z2866 u40 40) u64 64),Z6724,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R u78 Z502 78),(R Z4328 u96 96),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u29 Z1504 29),(R Z5423 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2385 45),(R Z5826 u103 103),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3021 u27 27),(R Z7145 u40 40),(R Z3021 u27 27),(R Z3021 u27 27)⟩⟩,⟨⟨Z932,Z4468,Z932,Z932⟩,⟨Z1849,(R Z5516 u112 112),Z1849,Z1849⟩,⟨(R u49 Z2586 49),Z6024,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3237,Z7667,Z3237,Z3237⟩⟩,⟨⟨Z1111,(R Z4646 u103 103),Z1111,Z1111⟩,⟨Z2003,Z5611,Z2003,Z2003⟩,⟨Z2748,(R Z6464 u40 40),Z2748,Z2748⟩,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3649,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1119,(R Z4655 u112 112),Z1119,Z1119⟩,⟨(R (R (R Z2081 u72 72) u103 103) u112 112),(R Z5617 u103 103),(R (R (R Z2081 u72 72) u103 103) u112 112),(R (R (R Z2081 u72 72) u103 103) u112 112)⟩,⟨Z2754,Z6476,Z2754,Z2754⟩⟩,⟨⟨(R Z190 u72 72),Z3853,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R (R Z1248 u72 72) u96 96),Z5338,(R (R Z1248 u72 72) u96 96),(R (R Z1248 u72 72) u96 96)⟩,⟨Z2243,(R (R Z5738 u96 96) u112 112),Z2243,Z2243⟩,⟨Z2873,Z6741,Z2873,Z2873⟩⟩,⟨⟨Z512,(R Z4350 u112 112),Z512,Z512⟩,⟨(R u29 Z1557 29),Z5428,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 (R u79 Z2421 79) 109),(R (R Z5831 u103 103) u112 112),(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,⟨Z3028,Z7231,Z3028,Z3028⟩⟩,⟨⟨(R Z958 u27 27),(R Z4518 u96 96),(R Z958 u27 27),(R Z958 u27 27)⟩,⟨Z1854,(R Z5532 u96 96),Z1854,Z1854⟩,⟨(R u49 Z2591 49),Z6061,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3317,Z7676,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3710,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1147 u94 94),Z4683,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2151,Z5635,Z2151,Z2151⟩,⟨Z2779,Z6560,Z2779,Z2779⟩⟩,⟨⟨(R u8 Z259 8),Z3881,(R u8 Z259 8),(R u8 Z259 8)⟩,⟨Z1316,(R Z5366 u96 96),Z1316,Z1316⟩,⟨Z2271,Z5760,Z2271,Z2271⟩,⟨(R u113 Z2933 113),Z6839,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),(R Z4377 u96 96),(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨Z1737,(R Z5457 u96 96),Z1737,Z1737⟩,⟨(R u113 Z2506 113),Z5851,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3052,(R (R Z7382 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u28 Z994 28),(R Z4539 u96 96),(R u28 Z994 28),(R u28 Z994 28)⟩,⟨Z1871,Z5552,Z1871,Z1871⟩,⟨Z2645,(R (R Z6168 u64 64) u128 128),Z2645,Z2645⟩,⟨Z3393,(R Z7769 u40 40),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3764,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1184,(R Z4707 u112 112),Z1184,Z1184⟩,⟨Z2182,Z5651,Z2182,Z2182⟩,⟨Z2805,(R Z6608 u40 40),Z2805,Z2805⟩⟩,⟨⟨(R u79 Z340 79),(R Z4272 u96 96),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u91 Z1406 91),(R Z5382 u103 103),(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨(R u109 Z2313 109),(R Z5795 u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2973,(R (R Z6931 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4418,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1788,(R (R Z5483 u103 103) u112 112),Z1788,Z1788⟩,⟨Z2522,Z5869,Z2522,Z2522⟩,⟨(R (R Z3100 u92 92) u128 128),Z7571,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z1019,Z4578,Z1019,Z1019⟩,⟨(R Z1947 u40 40),Z5571,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2668,(R (R Z6232 u64 64) u128 128),Z2668,Z2668⟩,⟨Z3500,(R (R Z7829 u64 64) u128 128),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3818,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u8 Z1209 8),Z4732,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2217,(R Z5722 u96 96),Z2217,Z2217⟩,⟨(R Z2836 u103 103),(R (R Z6672 u64 64) u128 128),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u65 Z447 65),Z4309,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1471 29),(R Z5410 u112 112),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2335 45),Z5815,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z2993,(R (R Z7021 u64 64) u128 128),Z2993,Z2993⟩⟩,⟨⟨Z921,(R Z4450 u112 112),Z921,Z921⟩,⟨Z1827,Z5503,Z1827,Z1827⟩,⟨(R u113 Z2554 113),Z5989,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R Z3182 u64 64),(R Z7652 u40 40),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4624 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1973,(R Z5599 u96 96),Z1973,Z1973⟩,⟨(R u113 Z2719 113),Z6416,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3671,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1125,Z4663,Z1125,Z1125⟩,⟨(R u45 Z2090 45),Z5621,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2764,Z6488,Z2764,Z2764⟩⟩,⟨⟨Z194,Z3860,Z194,Z194⟩,⟨Z1254,Z5343,Z1254,Z1254⟩,⟨(R u12 Z2249 12),(R Z5742 u96 96),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2882,(R (R Z6763 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R u79 Z551 79),Z4357,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5433,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5836 u103 103),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u91 Z3032 91),(R Z7268 u40 40),(R u91 Z3032 91),(R u91 Z3032 91)⟩⟩,⟨⟨Z968,(R (R Z4522 u96 96) u103 103),Z968,Z968⟩,⟨Z1858,(R Z5536 u96 96),Z1858,Z1858⟩,⟨(R u113 Z2605 113),Z6080,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3327,(R (R Z7684 u64 64) u128 128),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3722,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1158,Z4691,Z1158,Z1158⟩,⟨Z2158,Z5639,Z2158,Z2158⟩,⟨Z2783,(R (R Z6568 u64 64) u128 128),Z2783,Z2783⟩⟩,⟨⟨(R u78 Z281 78),Z3885,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1327,(R Z5370 u96 96),Z1327,Z1327⟩,⟨(R (R Z2291 u76 76) u112 112),Z5771,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z2947,(R (R Z6855 u64 64) u128 128),Z2947,Z2947⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z4390 u103 103),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1753,(R Z5461 u96 96),Z1753,Z1753⟩,⟨(R u113 Z2510 113),Z5857,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u28 Z3061 28),Z7508,(R u28 Z3061 28),(R u28 Z3061 28)⟩⟩,⟨⟨(R u28 Z998 28),(R Z4546 u96 96),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨(R u45 Z1886 45),Z5557,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2651,Z6193,Z2651,Z2651⟩,⟨Z3401,(R (R Z7790 u64 64) u128 128),Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3771,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1193,Z4714,Z1193,Z1193⟩,⟨Z2186,(R Z5710 u96 96),Z2186,Z2186⟩,⟨Z2809,(R Z6624 u40 40),Z2809,Z2809⟩⟩,⟨⟨(R u8 Z356 8),Z4278,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R (R (R u91 Z1411 91) u92 92) u95 95),Z5389,(R (R (R u91 Z1411 91) u92 92) u95 95),(R (R (R u91 Z1411 91) u92 92) u95 95)⟩,⟨(R u109 Z2318 109),Z5800,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2979,(R Z6974 u40 40),Z2979,Z2979⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4427 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1801,(R Z5487 u103 103),Z1801,Z1801⟩,⟨(R u49 Z2526 49),Z5886,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R (R Z3104 u92 92) u128 128),(R Z7597 u40 40),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z1027,Z4595,Z1027,Z1027⟩,⟨Z1953,Z5575,Z1953,Z1953⟩,⟨Z2672,Z6256,Z2672,Z2672⟩,⟨Z3528,(R (R Z7847 u64 64) u128 128),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3824,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u8 Z1215 8),Z5317,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2223,(R (R Z5726 u96 96) u103 103),Z2223,Z2223⟩,⟨Z2840,Z6692,Z2840,Z2840⟩⟩,⟨⟨(R u12 Z463 12),Z4314,(R u12 Z463 12),(R u12 Z463 12)⟩,⟨(R u29 Z1483 29),Z5414,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z5819 u103 103),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z2997,Z7095,Z2997,Z2997⟩⟩,⟨⟨Z925,Z4456,Z925,Z925⟩,⟨Z1834,Z5507,Z1834,Z1834⟩,⟨(R u113 Z2558 113),(R Z6000 u40 40),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R (R Z3208 u94 94) u128 128),Z7657,(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨(R u93 Z1088 93),(R Z4634 u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1989,(R (R Z5603 u96 96) u112 112),Z1989,Z1989⟩,⟨Z2736,Z6432,Z2736,Z2736⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3679,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1133,Z4670,Z1133,Z1133⟩,⟨(R u109 Z2116 109),(R Z5625 u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2771,Z6536,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z227 65),Z3873,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 (R u91 Z1281 91) 93),(R Z5347 u112 112),(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨Z2253,(R (R Z5746 u96 96) u112 112),Z2253,Z2253⟩,⟨Z2889,Z6819,Z2889,Z2889⟩⟩,⟨⟨(R u91 (R u79 Z557 79) 91),Z4365,(R u91 (R u79 Z557 79) 91),(R u91 (R u79 Z557 79) 91)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5437,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2490 49),Z5841,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3037,(R (R Z7286 u64 64) u128 128),Z3037,Z3037⟩⟩,⟨⟨(R u91 Z979 91),(R Z4528 u96 96),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1862,(R Z5540 u96 96),Z1862,Z1862⟩,⟨(R u113 Z2615 113),Z6120,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3335,(R (R Z7740 u64 64) u128 128),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3738,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1171,(R Z4697 u112 112),Z1171,Z1171⟩,⟨Z2166,(R Z5643 u112 112),Z2166,Z2166⟩,⟨Z2787,Z6580,Z2787,Z2787⟩⟩,⟨⟨Z292,Z4256,Z292,Z292⟩,⟨Z1353,(R Z5374 u103 103),Z1353,Z1353⟩,⟨(R u45 Z2298 45),(R Z5779 u112 112),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2959,(R (R Z6873 u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R Z4402 u112 112),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨Z1760,(R Z5473 u103 103),Z1760,Z1760⟩,⟨(R u113 Z2514 113),Z5861,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u28 Z3068 28),(R (R (R Z7545 u40 40) u64 64) u128 128),(R u28 Z3068 28),(R u28 Z3068 28)⟩⟩,⟨⟨(R u28 Z1003 28),(R Z4550 u96 96),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨(R Z1920 u103 103),(R (R Z5561 u103 103) u112 112),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2659,Z6205,Z2659,Z2659⟩,⟨Z3439,(R (R (R Z7802 u40 40) u64 64) u128 128),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3794,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1199 u95 95),Z4720,(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨Z2197,(R Z5714 u96 96),Z2197,Z2197⟩,⟨Z2817,Z6632,Z2817,Z2817⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),(R Z4294 u112 112),(R (R (R u8 Z377 8) u16 16) u40 40),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨(R u28 Z1426 28),Z5399,(R u28 Z1426 28),(R u28 Z1426 28)⟩,⟨(R u109 Z2323 109),Z5805,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2985,(R (R Z6981 u64 64) u128 128),Z2985,Z2985⟩⟩,⟨⟨Z895,Z4433,Z895,Z895⟩,⟨(R Z1814 u103 103),Z5495,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2530 49),Z5926,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7617 u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z1037 u92 92),(R Z4604 u112 112),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1961,(R Z5579 u112 112),Z1961,Z1961⟩,⟨Z2677,Z6280,Z2677,Z2677⟩,Z3536⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3830,(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨Z1219,Z5325,Z1219,Z1219⟩,⟨Z2235,(R (R Z5730 u96 96) u103 103),Z2235,Z2235⟩,⟨Z2853,(R (R Z6708 u64 64) u128 128),Z2853,Z2853⟩⟩,⟨⟨(R u78 Z491 78),(R Z4325 u96 96),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u95 95),Z5418,(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u95 95),(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u95 95)⟩,⟨Z2382,(R (R Z5823 u103 103) u112 112),Z2382,Z2382⟩,⟨Z3005,Z7112,Z3005,Z3005⟩⟩,⟨⟨Z929,Z4464,Z929,Z929⟩,⟨Z1845,(R Z5513 u103 103),Z1845,Z1845⟩,⟨(R u49 Z2577 49),Z6012,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨(R Z3233 u64 64),(R Z7663 u40 40),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z1105,(R Z4642 u103 103),Z1105,Z1105⟩,⟨(R Z1999 u40 40),(R Z5607 u96 96),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2743,(R (R Z6448 u64 64) u128 128),Z2743,Z2743⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3686,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1142 u94 94),Z4677,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2136,(R Z5629 u103 103),Z2136,Z2136⟩,⟨Z2775,Z6544,Z2775,Z2775⟩⟩,⟨⟨(R Z244 u77 77),Z3877,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u93 (R u91 Z1293 91) 93),Z5351,(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨(R u12 Z2258 12),(R Z5750 u96 96),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R u49 Z2895 49),Z6823,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u12 Z569 12),Z4369,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1712,Z5441,Z1712,Z1712⟩,⟨(R u49 Z2497 49),Z5847,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R u91 Z3043 91),(R (R Z7342 u64 64) u128 128),(R u91 Z3043 91),(R u91 Z3043 91)⟩⟩,⟨⟨Z989,(R (R Z4534 u96 96) u112 112),Z989,Z989⟩,⟨Z1866,Z5547,Z1866,Z1866⟩,⟨Z2628,Z6144,Z2628,Z2628⟩,⟨Z3373,(R (R Z7753 u64 64) u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3760,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1177,(R Z4703 u112 112),Z1177,Z1177⟩,⟨Z2176,Z5647,Z2176,Z2176⟩,⟨Z2801,Z6596,Z2801,Z2801⟩⟩,⟨⟨(R u8 Z304 8),Z4264,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨(R Z1358 u94 94),Z5378,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u45 Z2303 45),(R Z5789 u103 103),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2965,(R Z6893 u40 40),Z2965,Z2965⟩⟩,⟨⟨(R u80 (R u79 Z757 79) 80),Z4410,(R u80 (R u79 Z757 79) 80),(R u80 (R u79 Z757 79) 80)⟩,⟨Z1765,Z5479,Z1765,Z1765⟩,⟨(R u113 Z2518 113),(R Z5865 u112 112),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3081,(R (R Z7565 u64 64) u128 128),Z3081,Z3081⟩⟩,⟨⟨Z1008,Z4564,Z1008,Z1008⟩,⟨Z1941,(R Z5567 u112 112),Z1941,Z1941⟩,⟨Z2664,Z6224,Z2664,Z2664⟩,⟨Z3493,(R (R (R Z7816 u40 40) u64 64) u128 128),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3811,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u8 Z1204 8),Z4727,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2209,(R Z5718 u96 96),Z2209,Z2209⟩,⟨Z2828,Z6648,Z2828,Z2828⟩⟩,⟨⟨Z429,Z4303,Z429,Z429⟩,⟨(R u28 (R u12 Z1432 12) 28),Z5405,(R u28 (R u12 Z1432 12) 28),(R u28 (R u12 Z1432 12) 28)⟩,⟨(R u45 Z2330 45),Z5811,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z2989,(R Z7009 u40 40),Z2989,Z2989⟩⟩,⟨⟨Z906,Z4443,Z906,Z906⟩,⟨Z1820,(R Z5499 u112 112),Z1820,Z1820⟩,⟨(R u113 Z2550 113),Z5964,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3158,(R Z7644 u40 40),Z3158,Z3158⟩⟩,⟨⟨(R Z1041 u92 92),Z4618,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1967,Z5584,Z1967,Z1967⟩,⟨(R u49 Z2682 49),Z6380,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3543⟩⟩,⟨⟨⟨Z177,Z3847,Z177,Z177⟩,⟨Z1228,Z5330,Z1228,Z1228⟩,⟨Z2239,(R Z5734 u96 96),Z2239,Z2239⟩,⟨Z2867,(R (R Z6730 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R u78 Z503 78),Z4336,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u29 Z1505 29),Z5424,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2393 45),(R Z5827 u103 103),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R Z3022 u27 27),(R (R (R Z7151 u40 40) u64 64) u128 128),(R Z3022 u27 27),(R Z3022 u27 27)⟩⟩,⟨⟨Z933,(R Z4514 u96 96),Z933,Z933⟩,⟨Z1850,Z5517,Z1850,Z1850⟩,⟨(R u49 Z2587 49),(R (R Z6028 u64 64) u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨(R (R Z3259 u95 95) u128 128),Z7668,(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩,⟨⟨Z1114,(R Z4647 u103 103),Z1114,Z1114⟩,⟨Z2068,(R Z5612 u112 112),Z2068,Z2068⟩,⟨Z2749,Z6465,Z2749,Z2749⟩,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3651,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1121,(R Z4656 u112 112),Z1121,Z1121⟩,⟨Z2083,Z5618,Z2083,Z2083⟩,⟨Z2757,Z6477,Z2757,Z2757⟩⟩,⟨⟨(R Z191 u76 76),Z3854,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R (R Z1251 u72 72) u96 96),Z5339,(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨Z2244,(R Z5739 u96 96),Z2244,Z2244⟩,⟨Z2876,Z6742,Z2876,Z2876⟩⟩,⟨⟨(R u12 Z516 12),(R Z4352 u112 112),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u29 Z1568 29),Z5429,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 (R u79 Z2424 79) 109),(R Z5833 u103 103),(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,⟨(R u91 Z3029 91),(R (R Z7237 u64 64) u128 128),(R u91 Z3029 91),(R u91 Z3029 91)⟩⟩,⟨⟨Z959,(R Z4519 u96 96),Z959,Z959⟩,⟨Z1855,(R Z5533 u96 96),Z1855,Z1855⟩,⟨(R u113 Z2602 113),Z6068,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3318,(R (R Z7677 u64 64) u128 128),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z35,Z3715,Z35,Z35⟩,⟨Z1148,Z4684,Z1148,Z1148⟩,⟨Z2154,Z5636,Z2154,Z2154⟩,⟨Z2780,Z6564,Z2780,Z2780⟩⟩,⟨⟨(R u8 Z260 8),Z3882,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1317,(R Z5367 u96 96),Z1317,Z1317⟩,⟨Z2276,(R Z5762 u103 103),Z2276,Z2276⟩,⟨(R u113 Z2934 113),Z6842,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u12 Z580 12),(R Z4378 u96 96),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1749,(R Z5458 u96 96),Z1749,Z1749⟩,⟨(R u113 Z2507 113),Z5852,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3054,(R (R Z7500 u64 64) u128 128),Z3054,Z3054⟩⟩,⟨⟨Z995,(R Z4540 u96 96),Z995,Z995⟩,⟨(R u45 Z1873 45),Z5553,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2646,Z6172,Z2646,Z2646⟩,⟨Z3395,(R (R (R Z7775 u40 40) u64 64) u128 128),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3765,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1186,(R Z4708 u112 112),Z1186,Z1186⟩,⟨Z2183,Z5652,Z2183,Z2183⟩,⟨Z2806,(R Z6612 u40 40),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z343 79),Z4273,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R (R u91 Z1407 91) u92 92) u95 95),(R Z5385 u112 112),(R (R (R u91 Z1407 91) u92 92) u95 95),(R (R (R u91 Z1407 91) u92 92) u95 95)⟩,⟨(R u109 Z2314 109),Z5796,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2975,(R (R Z6958 u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4419,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1789,(R Z5484 u103 103),Z1789,Z1789⟩,⟨(R u49 Z2523 49),Z5871,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R (R Z3101 u92 92) u128 128),Z7572,(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z1021,Z4584,Z1021,Z1021⟩,⟨(R Z1948 u40 40),(R Z5572 u112 112),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2669,Z6244,Z2669,Z2669⟩,⟨Z3505,(R (R Z7831 u64 64) u128 128),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3820,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1210,Z5313,Z1210,Z1210⟩,⟨Z2218,(R Z5723 u96 96),Z2218,Z2218⟩,⟨(R Z2837 u103 103),Z6676,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R Z455 u77 77),Z4310,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u29 Z1474 29),(R Z5411 u112 112),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2337 45),Z5816,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z2994,(R (R Z7030 u64 64) u128 128),Z2994,Z2994⟩⟩,⟨⟨Z922,(R Z4451 u112 112),Z922,Z922⟩,⟨Z1828,Z5504,Z1828,Z1828⟩,⟨(R u113 Z2555 113),Z5992,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3183,Z7653,Z3183,Z3183⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4627 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1974,(R (R Z5600 u96 96) u103 103),Z1974,Z1974⟩,⟨(R u113 Z2720 113),(R Z6420 u40 40),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3672,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1127,Z4664,Z1127,Z1127⟩,⟨(R u45 Z2096 45),Z5622,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2768,(R (R Z6489 u64 64) u128 128),Z2768,Z2768⟩⟩,⟨⟨(R u1 Z195 1),Z3861,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1260 29),(R Z5344 u103 103),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2250,(R (R Z5743 u96 96) u112 112),Z2250,Z2250⟩,⟨Z2885,(R (R Z6778 u64 64) u128 128),Z2885,Z2885⟩⟩,⟨⟨(R u91 Z554 91),Z4360,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5434,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z5837 u103 103),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3033,(R (R (R Z7271 u40 40) u64 64) u128 128),Z3033,Z3033⟩⟩,⟨⟨Z969,(R (R Z4523 u96 96) u103 103),Z969,Z969⟩,⟨Z1859,(R (R Z5537 u96 96) u112 112),Z1859,Z1859⟩,⟨(R u113 Z2612 113),Z6084,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3328,(R (R Z7686 u64 64) u128 128),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3733,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1167,Z4692,Z1167,Z1167⟩,⟨Z2159,Z5640,Z2159,Z2159⟩,⟨Z2784,(R Z6572 u40 40),Z2784,Z2784⟩⟩,⟨⟨(R u78 Z282 78),(R Z3930 u96 96),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1341,(R Z5371 u96 96),Z1341,Z1341⟩,⟨(R (R Z2293 u76 76) u112 112),Z5775,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z2952,(R Z6856 u40 40),Z2952,Z2952⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4392 u103 103),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1755,(R Z5462 u96 96),Z1755,Z1755⟩,⟨(R u113 Z2511 113),Z5858,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u28 Z3062 28),(R (R Z7511 u64 64) u128 128),(R u28 Z3062 28),(R u28 Z3062 28)⟩⟩,⟨⟨Z999,(R Z4547 u96 96),Z999,Z999⟩,⟨(R u109 Z1905 109),Z5558,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2652,Z6196,Z2652,Z2652⟩,⟨Z3403,(R (R Z7795 u64 64) u128 128),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3773,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1195 u95 95),Z4716,(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨Z2187,(R Z5711 u96 96),Z2187,Z2187⟩,⟨Z2810,(R (R (R Z6625 u40 40) u64 64) u128 128),Z2810,Z2810⟩⟩,⟨⟨(R u8 Z359 8),Z4280,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R (R u91 Z1412 91) u95 95),(R (R Z5392 u103 103) u112 112),(R (R u91 Z1412 91) u95 95),(R (R u91 Z1412 91) u95 95)⟩,⟨(R u109 Z2319 109),Z5801,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2982,Z6975,Z2982,Z2982⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4428 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1811,Z5488,Z1811,Z1811⟩,⟨(R u49 Z2527 49),Z5890,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3105,(R (R Z7604 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨Z1031,Z4596,Z1031,Z1031⟩,⟨Z1956,Z5576,Z1956,Z1956⟩,⟨Z2673,Z6268,Z2673,Z2673⟩,⟨Z3531,(R (R Z7848 u64 64) u128 128),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3826,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1216,Z5321,Z1216,Z1216⟩,⟨Z2224,(R (R (R Z5727 u96 96) u103 103) u112 112),Z2224,Z2224⟩,⟨Z2841,Z6696,Z2841,Z2841⟩⟩,⟨⟨(R u12 Z474 12),Z4316,(R u12 Z474 12),(R u12 Z474 12)⟩,⟨(R u93 Z1493 93),Z5415,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2363 109),(R Z5820 u103 103),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z2998,Z7101,Z2998,Z2998⟩⟩,⟨⟨Z926,Z4459,Z926,Z926⟩,⟨Z1838,Z5508,Z1838,Z1838⟩,⟨Z2574,Z6001,Z2574,Z2574⟩,⟨(R Z3209 u94 94),(R (R Z7659 u64 64) u128 128),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z1091,(R Z4636 u103 103),Z1091,Z1091⟩,⟨Z1990,(R Z5604 u96 96),Z1990,Z1990⟩,⟨Z2737,Z6436,Z2737,Z2737⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3680,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1134,Z4671,Z1134,Z1134⟩,⟨(R u109 Z2121 109),(R Z5626 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2772,(R Z6540 u40 40),Z2772,Z2772⟩⟩,⟨⟨(R u65 Z232 65),Z3874,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1286 93),Z5348,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2254,(R Z5747 u96 96),Z2254,Z2254⟩,⟨(R Z2890 u128 128),Z6820,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u91 Z558 91),Z4366,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5438 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2492 49),Z5842,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u91 Z3038 91),(R (R Z7291 u64 64) u128 128),(R u91 Z3038 91),(R u91 Z3038 91)⟩⟩,⟨⟨(R u91 Z980 91),(R Z4529 u96 96),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1863,(R Z5541 u96 96),Z1863,Z1863⟩,⟨(R u113 Z2616 113),Z6132,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3337,(R (R (R Z7747 u40 40) u64 64) u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3756,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1172,(R Z4699 u112 112),Z1172,Z1172⟩,⟨Z2171,(R Z5644 u112 112),Z2171,Z2171⟩,⟨Z2795,Z6584,Z2795,Z2795⟩⟩,⟨⟨(R u78 Z293 78),Z4258,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R (R Z1354 u92 92) u94 94),Z5375,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u45 Z2299 45),(R Z5782 u112 112),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2962,(R (R Z6877 u64 64) u128 128),Z2962,Z2962⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R Z4404 u112 112),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨Z1761,Z5475,Z1761,Z1761⟩,⟨(R u113 Z2515 113),Z5862,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u28 Z3072 28),(R (R Z7551 u64 64) u128 128),(R u28 Z3072 28),(R u28 Z3072 28)⟩⟩,⟨⟨(R u28 Z1004 28),(R Z4551 u96 96),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z1924,(R Z5563 u103 103),Z1924,Z1924⟩,⟨Z2660,Z6208,Z2660,Z2660⟩,⟨Z3488,(R (R (R Z7807 u40 40) u64 64) u128 128),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3795,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1200 u95 95),Z4723,(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨Z2198,(R Z5715 u96 96),Z2198,Z2198⟩,⟨Z2818,Z6636,Z2818,Z2818⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),(R Z4296 u112 112),(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨(R u28 (R u12 Z1427 12) 28),Z5400,(R u28 (R u12 Z1427 12) 28),(R u28 (R u12 Z1427 12) 28)⟩,⟨(R u109 Z2325 109),Z5806,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2986,Z6994,Z2986,Z2986⟩⟩,⟨⟨Z901,Z4435,Z901,Z901⟩,⟨Z1815,Z5496,Z1815,Z1815⟩,⟨(R u49 Z2531 49),Z5942,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7622 u64 64) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z1038,Z4608,Z1038,Z1038⟩,⟨Z1962,(R Z5580 u112 112),Z1962,Z1962⟩,⟨Z2678,Z6284,Z2678,Z2678⟩,Z3538⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z3831,(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨(R u8 Z1220 8),Z5326,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2236,(R (R Z5731 u96 96) u103 103),Z2236,Z2236⟩,⟨(R (R Z2864 u40 40) u64 64),(R (R Z6712 u64 64) u128 128),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R u78 Z492 78),(R Z4326 u96 96),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u29 Z1501 29),(R Z5420 u96 96),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2383 45),(R Z5824 u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3011,Z7114,Z3011,Z3011⟩⟩,⟨⟨Z930,Z4466,Z930,Z930⟩,⟨Z1846,Z5514,Z1846,Z1846⟩,⟨(R u49 Z2578 49),Z6016,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨(R Z3234 u64 64),(R Z7664 u40 40),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z1107,(R Z4643 u103 103),Z1107,Z1107⟩,⟨(R Z2001 u40 40),Z5608,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2746,Z6456,Z2746,Z2746⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3688,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1143 u94 94),Z4679,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2144,(R Z5630 u103 103),Z2144,Z2144⟩,⟨Z2776,Z6548,Z2776,Z2776⟩⟩,⟨⟨Z247,Z3878,Z247,Z247⟩,⟨(R u93 Z1299 93),(R Z5363 u96 96),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u12 Z2260 12),(R Z5751 u96 96),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u49 Z2907 49),Z6824,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),Z4370,(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨Z1734,Z5442,Z1734,Z1734⟩,⟨(R u49 Z2500 49),Z5848,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R u91 Z3044 91),(R (R Z7361 u64 64) u128 128),(R u91 Z3044 91),(R u91 Z3044 91)⟩⟩,⟨⟨Z990,(R (R Z4535 u96 96) u112 112),Z990,Z990⟩,⟨Z1867,Z5549,Z1867,Z1867⟩,⟨Z2640,Z6148,Z2640,Z2640⟩,⟨Z3375,(R (R Z7762 u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3761,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1178,(R Z4704 u112 112),Z1178,Z1178⟩,⟨Z2177,Z5648,Z2177,Z2177⟩,⟨Z2802,(R (R Z6600 u64 64) u128 128),Z2802,Z2802⟩⟩,⟨⟨(R u8 Z306 8),(R Z4269 u96 96),(R u8 Z306 8),(R u8 Z306 8)⟩,⟨(R (R Z1359 u92 92) u94 94),Z5379,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u45 Z2306 45),(R Z5790 u103 103),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2969,Z6894,Z2969,Z2969⟩⟩,⟨⟨(R u80 (R u79 Z759 79) 80),Z4412,(R u80 (R u79 Z759 79) 80),(R u80 (R u79 Z759 79) 80)⟩,⟨Z1770,Z5480,Z1770,Z1770⟩,⟨(R u113 Z2519 113),(R Z5866 u112 112),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3086,(R (R Z7566 u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨(R u28 Z1009 28),Z4567,(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1943,Z5568,Z1943,Z1943⟩,⟨Z2665,Z6228,Z2665,Z2665⟩,⟨Z3495,(R (R (R Z7817 u40 40) u64 64) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3813,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1205,Z4728,Z1205,Z1205⟩,⟨Z2210,(R Z5719 u96 96),Z2210,Z2210⟩,⟨Z2831,(R (R Z6652 u64 64) u128 128),Z2831,Z2831⟩⟩,⟨⟨(R u65 Z434 65),Z4304,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u28 (R u12 Z1433 12) 28),Z5406,(R u28 (R u12 Z1433 12) 28),(R u28 (R u12 Z1433 12) 28)⟩,⟨(R u45 Z2331 45),Z5812,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z2990,(R Z7012 u40 40),Z2990,Z2990⟩⟩,⟨⟨Z907,Z4444,Z907,Z907⟩,⟨Z1821,(R Z5500 u112 112),Z1821,Z1821⟩,⟨(R u113 Z2551 113),Z5968,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R Z3179 u64 64),Z7646,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z1042,Z4619,Z1042,Z1042⟩,⟨Z1969,Z5585,Z1969,Z1969⟩,⟨(R u113 Z2708 113),(R (R Z6400 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3551⟩⟩,⟨⟨⟨Z183,Z3848,Z183,Z183⟩,⟨Z1231,Z5334,Z1231,Z1231⟩,⟨Z2240,(R Z5735 u96 96),Z2240,Z2240⟩,⟨Z2869,Z6735,Z2869,Z2869⟩⟩,⟨⟨(R u78 Z504 78),(R Z4340 u103 103),(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u29 Z1507 29),Z5425,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2394 45),(R (R Z5828 u103 103) u112 112),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3023 u27 27),(R (R Z7157 u64 64) u128 128),(R Z3023 u27 27),(R Z3023 u27 27)⟩⟩,⟨⟨Z934,(R Z4515 u96 96),Z934,Z934⟩,⟨Z1851,Z5518,Z1851,Z1851⟩,⟨(R u49 Z2588 49),Z6033,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨(R (R Z3260 u95 95) u128 128),Z7670,(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨Z1116,(R Z4648 u103 103),Z1116,Z1116⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),Z5613,(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112)⟩,⟨Z2750,Z6467,Z2750,Z2750⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3654,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1122,Z4659,Z1122,Z1122⟩,⟨(R u45 Z2084 45),Z5619,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2762,Z6480,Z2762,Z2762⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3855,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R (R Z1252 u72 72) u96 96),(R Z5341 u96 96),(R (R Z1252 u72 72) u96 96),(R (R Z1252 u72 72) u96 96)⟩,⟨(R u12 Z2246 12),(R Z5740 u96 96),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z2878,Z6744,Z2878,Z2878⟩⟩,⟨⟨(R u12 Z521 12),Z4354,(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5430,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z5834 u103 103),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3030,(R (R Z7256 u64 64) u128 128),Z3030,Z3030⟩⟩,⟨⟨(R Z960 u27 27),(R Z4520 u96 96),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1856,(R (R Z5534 u96 96) u103 103),Z1856,Z1856⟩,⟨(R u113 Z2603 113),Z6073,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3325,(R (R Z7681 u64 64) u128 128),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3716,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1154,Z4687,Z1154,Z1154⟩,⟨Z2156,Z5637,Z2156,Z2156⟩,⟨Z2781,(R (R Z6565 u64 64) u128 128),Z2781,Z2781⟩⟩,⟨⟨(R u8 Z263 8),Z3883,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u28 Z1321 28),(R (R Z5368 u96 96) u112 112),(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨Z2282,(R Z5764 u103 103),Z2282,Z2282⟩,⟨Z2942,(R (R Z6847 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R u28 (R u12 Z581 12) 28),(R Z4379 u96 96),(R u28 (R u12 Z581 12) 28),(R u28 (R u12 Z581 12) 28)⟩,⟨Z1750,(R (R Z5459 u96 96) u112 112),Z1750,Z1750⟩,⟨(R u113 Z2508 113),(R Z5853 u112 112),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3055,Z7505,Z3055,Z3055⟩⟩,⟨⟨Z996,(R Z4543 u96 96),Z996,Z996⟩,⟨(R u45 Z1879 45),(R Z5554 u112 112),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2649,Z6184,Z2649,Z2649⟩,⟨Z3397,Z7776,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3767,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1187,Z4709,Z1187,Z1187⟩,⟨Z2184,(R Z5708 u96 96),Z2184,Z2184⟩,⟨Z2807,(R Z6616 u40 40),Z2807,Z2807⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4275,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R (R (R u91 Z1408 91) u92 92) u95 95),Z5387,(R (R (R u91 Z1408 91) u92 92) u95 95),(R (R (R u91 Z1408 91) u92 92) u95 95)⟩,⟨(R u109 Z2315 109),(R Z5797 u112 112),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2976,(R (R Z6970 u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4420,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1791,(R Z5485 u103 103),Z1791,Z1791⟩,⟨(R u49 Z2524 49),Z5872,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3102 u92 92),(R (R Z7577 u64 64) u128 128),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z1022,Z4588,Z1022,Z1022⟩,⟨(R Z1950 u40 40),Z5573,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2670,Z6248,Z2670,Z2670⟩,⟨Z3506,(R (R Z7832 u64 64) u128 128),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3821,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u8 Z1211 8),Z5314,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2219,(R Z5724 u96 96),Z2219,Z2219⟩,⟨(R Z2838 u103 103),Z6680,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z459,Z4312,Z459,Z459⟩,⟨(R u29 Z1475 29),Z5412,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2360 109),(R Z5817 u103 103),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z2995,(R (R Z7035 u64 64) u128 128),Z2995,Z2995⟩⟩,⟨⟨Z923,(R Z4452 u112 112),Z923,Z923⟩,⟨Z1832,Z5505,Z1832,Z1832⟩,⟨(R u113 Z2556 113),Z5993,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R (R Z3206 u94 94) u128 128),Z7654,(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨(R u93 Z1082 93),(R Z4628 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1975,(R Z5601 u96 96),Z1975,Z1975⟩,⟨Z2731,Z6424,Z2731,Z2731⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3675,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1128,Z4667,Z1128,Z1128⟩,⟨(R u109 Z2110 109),Z5623,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2769,(R (R Z6492 u64 64) u128 128),Z2769,Z2769⟩⟩,⟨⟨(R u65 Z221 65),Z3866,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1273 29),Z5345,(R u29 Z1273 29),(R u29 Z1273 29)⟩,⟨(R u12 Z2251 12),(R (R Z5744 u96 96) u112 112),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R Z2887 u128 128),(R (R Z6805 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u91 (R u79 Z555 79) 91),Z4362,(R u91 (R u79 Z555 79) 91),(R u91 (R u79 Z555 79) 91)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5435 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z5839,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨(R u91 Z3034 91),(R (R Z7277 u64 64) u128 128),(R u91 Z3034 91),(R u91 Z3034 91)⟩⟩,⟨⟨(R u91 Z970 91),(R (R Z4524 u96 96) u103 103),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1860,(R Z5538 u96 96),Z1860,Z1860⟩,⟨(R u113 Z2613 113),Z6088,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3331,Z7734,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3735,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1169,(R Z4694 u112 112),Z1169,Z1169⟩,⟨Z2162,Z5641,Z2162,Z2162⟩,⟨Z2785,Z6573,Z2785,Z2785⟩⟩,⟨⟨(R u78 Z290 78),Z3958,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1342,(R Z5372 u96 96),Z1342,Z1342⟩,⟨(R (R Z2294 u76 76) u112 112),Z5776,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z2953,(R (R (R Z6862 u40 40) u64 64) u128 128),Z2953,Z2953⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4396,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1756,(R Z5463 u96 96),Z1756,Z1756⟩,⟨(R u113 Z2512 113),Z5859,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3066,(R (R Z7530 u64 64) u128 128),Z3066,Z3066⟩⟩,⟨⟨(R u28 Z1000 28),(R Z4548 u96 96),(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨(R u109 Z1906 109),(R Z5559 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2653,Z6200,Z2653,Z2653⟩,⟨Z3417,(R Z7797 u40 40),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3774,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1196 u95 95),Z4718,(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨Z2188,(R (R Z5712 u96 96) u112 112),Z2188,Z2188⟩,⟨Z2813,(R (R (R Z6627 u40 40) u64 64) u128 128),Z2813,Z2813⟩⟩,⟨⟨(R u8 Z365 8),(R Z4284 u103 103),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u28 Z1424 28),(R Z5394 u103 103),(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨(R u109 Z2320 109),Z5803,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2983,Z6976,Z2983,Z2983⟩⟩,⟨⟨Z883,Z4431,Z883,Z883⟩,⟨(R Z1812 u103 103),Z5493,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2528 49),Z5902,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7605 u40 40),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z1034,Z4599,Z1034,Z1034⟩,⟨Z1957,(R Z5577 u112 112),Z1957,Z1957⟩,⟨Z2674,Z6272,Z2674,Z2674⟩,⟨Z3533,(R (R Z7850 u64 64) u128 128),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3827,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u8 Z1217 8),(R Z5322 u112 112),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2225,(R (R Z5728 u96 96) u103 103),Z2225,Z2225⟩,⟨Z2844,(R (R Z6700 u64 64) u128 128),Z2844,Z2844⟩⟩,⟨⟨(R u12 Z475 12),Z4319,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1495 93),Z5416,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z5821 u103 103),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z2999,(R Z7110 u40 40),Z2999,Z2999⟩⟩,⟨⟨Z927,Z4460,Z927,Z927⟩,⟨(R Z1840 u40 40),(R Z5510 u96 96),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨Z2575,Z6004,Z2575,Z2575⟩,⟨Z3211,(R Z7660 u40 40),Z3211,Z3211⟩⟩,⟨⟨Z1095,(R Z4638 u103 103),Z1095,Z1095⟩,⟨Z1996,(R Z5605 u96 96),Z1996,Z1996⟩,⟨Z2738,Z6440,Z2738,Z2738⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3682,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1137,Z4672,Z1137,Z1137⟩,⟨(R u109 Z2122 109),(R (R Z5627 u103 103) u112 112),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2773,Z6541,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z233 65),Z3875,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1287 93),Z5349,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u12 Z2255 12),(R Z5748 u96 96),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R Z2892 u128 128),(R Z6821 u40 40),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u12 Z567 12),Z4367,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5439,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2493 49),(R Z5843 u112 112),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R u91 Z3041 91),(R (R Z7331 u64 64) u128 128),(R u91 Z3041 91),(R u91 Z3041 91)⟩⟩,⟨⟨(R u91 Z982 91),(R Z4531 u96 96),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1864,(R Z5543 u103 103),Z1864,Z1864⟩,⟨(R u113 Z2617 113),Z6136,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3339,Z7748,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3758,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1173,(R Z4700 u112 112),Z1173,Z1173⟩,⟨Z2174,(R Z5645 u112 112),Z2174,Z2174⟩,⟨Z2796,Z6588,Z2796,Z2796⟩⟩,⟨⟨(R Z296 u72 72),Z4260,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R (R Z1355 u92 92) u94 94),Z5376,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u45 Z2301 45),Z5783,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2963,(R (R Z6880 u64 64) u128 128),Z2963,Z2963⟩⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u94 94),Z4406,(R (R u78 (R Z722 u77 77) 78) u94 94),(R (R u78 (R Z722 u77 77) 78) u94 94)⟩,⟨Z1762,(R Z5476 u112 112),Z1762,Z1762⟩,⟨(R u113 Z2516 113),(R Z5863 u112 112),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3073 u64 64),(R (R Z7556 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u28 Z1006 28),(R Z4552 u96 96),(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨Z1930,(R Z5564 u103 103),Z1930,Z1930⟩,⟨Z2662,Z6216,Z2662,Z2662⟩,⟨Z3489,(R (R (R Z7811 u40 40) u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3799,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1201,Z4724,Z1201,Z1201⟩,⟨Z2203,(R Z5716 u96 96),Z2203,Z2203⟩,⟨Z2820,Z6640,Z2820,Z2820⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),Z4297,(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨(R u28 (R u12 Z1429 12) 28),Z5401,(R u28 (R u12 Z1429 12) 28),(R u28 (R u12 Z1429 12) 28)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z5807 u112 112),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z2987,(R (R Z7000 u64 64) u128 128),Z2987,Z2987⟩⟩,⟨⟨Z904,(R Z4438 u103 103),Z904,Z904⟩,⟨(R Z1817 u103 103),Z5497,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2532 49),(R (R Z5950 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7626 u64 64) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z1039 u92 92),Z4612,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1963,Z5581,Z1963,Z1963⟩,⟨Z2679,(R (R Z6292 u64 64) u128 128),Z2679,Z2679⟩,Z3540⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3842,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨(R u8 Z1221 8),Z5327,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2237,(R Z5732 u96 96),Z2237,Z2237⟩,⟨(R (R Z2865 u40 40) u64 64),(R Z6723 u40 40),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨Z495,(R Z4327 u96 96),Z495,Z495⟩,⟨(R u29 Z1502 29),Z5422,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2384 45),(R Z5825 u103 103),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3016,(R (R Z7136 u64 64) u128 128),Z3016,Z3016⟩⟩,⟨⟨Z931,Z4467,Z931,Z931⟩,⟨Z1848,Z5515,Z1848,Z1848⟩,⟨(R u49 Z2579 49),Z6020,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨(R Z3235 u64 64),(R (R (R Z7666 u40 40) u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z1108,(R Z4644 u103 103),Z1108,Z1108⟩,⟨(R Z2002 u40 40),Z5610,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2747,Z6460,Z2747,Z2747⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3707,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1145 u94 94),Z4680,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2145,(R Z5631 u103 103),Z2145,Z2145⟩,⟨Z2777,Z6552,Z2777,Z2777⟩⟩,⟨⟨(R u8 Z250 8),Z3879,(R u8 Z250 8),(R u8 Z250 8)⟩,⟨Z1307,(R Z5364 u96 96),Z1307,Z1307⟩,⟨(R u12 Z2261 12),(R Z5752 u96 96),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u113 Z2921 113),Z6826,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u12 Z574 12),Z4371,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1735,(R Z5455 u96 96),Z1735,Z1735⟩,⟨(R u49 Z2502 49),Z5849,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R u91 Z3045 91),(R (R Z7369 u64 64) u128 128),(R u91 Z3045 91),(R u91 Z3045 91)⟩⟩,⟨⟨(R u28 Z991 28),(R (R Z4536 u96 96) u112 112),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1868,Z5550,Z1868,Z1868⟩,⟨Z2642,Z6152,Z2642,Z2642⟩,⟨Z3378,(R (R Z7765 u64 64) u128 128),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3762,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1180,(R Z4705 u112 112),Z1180,Z1180⟩,⟨Z2178,Z5649,Z2178,Z2178⟩,⟨Z2803,(R Z6601 u40 40),Z2803,Z2803⟩⟩,⟨⟨(R u8 Z307 8),(R Z4270 u96 96),(R u8 Z307 8),(R u8 Z307 8)⟩,⟨(R u91 Z1400 91),Z5380,(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨(R u45 Z2308 45),(R Z5793 u103 103),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z2970,Z6895,Z2970,Z2970⟩⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u95 95),Z4414,(R (R u79 (R Z776 u77 77) 79) u95 95),(R (R u79 (R Z776 u77 77) 79) u95 95)⟩,⟨Z1783,(R Z5481 u103 103),Z1783,Z1783⟩,⟨(R u113 Z2520 113),(R Z5867 u112 112),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3092,Z7568,Z3092,Z3092⟩⟩,⟨⟨Z1016,Z4573,Z1016,Z1016⟩,⟨(R Z1945 u40 40),Z5569,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2666,(R (R Z6229 u64 64) u128 128),Z2666,Z2666⟩,⟨Z3496,(R (R Z7822 u64 64) u128 128),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3814,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1206,Z4730,Z1206,Z1206⟩,⟨Z2211,(R (R Z5720 u96 96) u112 112),Z2211,Z2211⟩,⟨(R Z2834 u103 103),Z6656,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u65 Z440 65),Z4306,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1468 29),(R Z5408 u112 112),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2332 45),Z5813,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z2991,(R (R (R Z7015 u40 40) u64 64) u128 128),Z2991,Z2991⟩⟩,⟨⟨Z908,Z4447,Z908,Z908⟩,⟨Z1822,(R Z5501 u112 112),Z1822,Z1822⟩,⟨(R u113 Z2552 113),Z5980,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R Z3180 u64 64),Z7647,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u29 Z1044 29),Z4620,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1971,Z5586,Z1971,Z1971⟩,⟨(R u113 Z2713 113),Z6404,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3561⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3850,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1234,(R Z5335 u112 112),Z1234,Z1234⟩,⟨Z2241,(R Z5736 u96 96),Z2241,Z2241⟩,⟨Z2870,Z6736,Z2870,Z2870⟩⟩,⟨⟨Z505,Z4343,Z505,Z505⟩,⟨(R u29 Z1509 29),(R Z5426 u112 112),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2396 45),(R (R Z5829 u103 103) u112 112),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R Z3024 u27 27),(R (R Z7166 u64 64) u128 128),(R Z3024 u27 27),(R Z3024 u27 27)⟩⟩,⟨⟨Z936,(R Z4516 u96 96),Z936,Z936⟩,⟨Z1852,Z5519,Z1852,Z1852⟩,⟨(R u49 Z2589 49),Z6040,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨(R (R Z3261 u95 95) u128 128),Z7671,(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨Z1117,Z4651,Z1117,Z1117⟩,⟨(R (R Z2079 u72 72) u103 103),Z5615,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2751,Z6468,Z2751,Z2751⟩,Z3642⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32530 ok32530)
