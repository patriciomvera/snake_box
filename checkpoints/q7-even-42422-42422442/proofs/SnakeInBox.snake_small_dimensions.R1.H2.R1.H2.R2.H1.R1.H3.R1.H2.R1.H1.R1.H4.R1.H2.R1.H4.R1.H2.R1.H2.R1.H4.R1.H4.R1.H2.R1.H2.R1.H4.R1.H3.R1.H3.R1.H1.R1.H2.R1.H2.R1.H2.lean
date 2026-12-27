import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s36146 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375389) (lf 972867685371658276) (lf 57349)) (node (lf 1400995) (lf 13691805772) (lf 1400995) (lf 1400995)) (node (lf 12027736542807803314182) (lf 116560312827956) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1925351) (lf 1062977065811017832) (lf 1925351) (lf 1925351))) (node (node (lf 9740205138888510980100) (lf 3375437) (lf 127550328799302) (lf 9740205138888510980100)) (node (lf 130303739125901) (lf 7822203192758487072784) (lf 130303739125901) (lf 130303739125901)) (node (lf 1062970472097464516) (lf 123159530176596) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 109412288176133265261412394) (lf 8560172030501967134728) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1187857) (lf 3178881) (lf 1187857) (lf 1187857)) (node (lf 134702322458773) (lf 112160655638556) (lf 134702322458773) (lf 134702322458773)) (node (lf 9002984002601856041108) (lf 137998105182220) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 925807) (lf 1044912086343794700) (lf 925807) (lf 925807))) (node (node (lf 963870385950048390) (lf 783720904101576748) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1548469) (lf 109962706092076) (lf 1548469) (lf 1548469)) (node (lf 2056403) (lf 90170356006948) (lf 2056403) (lf 2056403)) (node (lf 1024123) (lf 7969876226739257507860) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1204363) (lf 3309861) (lf 882796791127900198) (lf 1204363)) (node (lf 1368103) (lf 1080987068958376032) (lf 1368103) (lf 1368103)) (node (lf 44535120437257) (lf 109963377180726) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693637) (lf 5534653800828964536328) (lf 7315693637) (lf 7315693637))) (node (node (lf 13624500363) (lf 3359063) (lf 1071975465952673872) (lf 13624500363)) (node (lf 25841409253391) (lf 9298077826646756917264) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535388905489) (lf 139654083887216) (lf 44535388905489) (lf 44535388905489)) (node (lf 110016824881924623227781164) (lf 8560262102494514708488) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 79724123619464) (lf 918813493921341456) (lf 79724123619464) (lf 79724123619464)) (node (lf 101717107957927) (lf 139648446742556) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441748119) (lf 747682759824424974) (lf 119311441748119) (lf 119311441748119)) (node (lf 16175169768) (lf 675618014800035854) (lf 16175169768) (lf 16175169768))) (node (node (lf 1261056277933637640) (lf 1144008871808360492) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 8523341855) (lf 9298239971626505338924) (lf 8523341855) (lf 8523341855)) (node (lf 15101305045) (lf 1044926383417786406) (lf 15101305045) (lf 15101305045)) (node (lf 9335178535360133824700) (lf 8707836061681529323540) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4630814725) (lf 3375413) (lf 9076680890955053170744) (lf 4630814725)) (node (lf 12416508041) (lf 16912769148) (lf 12416508041) (lf 12416508041)) (node (lf 127556839309448) (lf 131953610063926) (lf 127556839309448) (lf 127556839309448)) (node (lf 1892455) (lf 639585919246123016) (lf 1892455) (lf 1892455))) (node (node (lf 112711552835723) (lf 3342691) (lf 112711552835723) (lf 112711552835723)) (node (lf 167133283991596) (lf 9372080975723843518480) (lf 167133283991596) (lf 167133283991596)) (node (lf 16309199059) (lf 85221278531592) (lf 16309199059) (lf 16309199059)) (node (lf 139104127393965) (lf 666609716033650700) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5704491029) (lf 1143993478645571600) (lf 5704491029) (lf 5704491029)) (node (lf 171527639580724) (lf 7896125284738862252062) (lf 171527639580724) (lf 171527639580724)) (node (lf 5973401673) (lf 1130511268542185492) (lf 5973401673) (lf 5973401673)) (node (lf 13724936101522781798452) (lf 972855590743752718) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 85837127663780156267462668) (lf 1144009971319988270) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 614467) (lf 109962840309806) (lf 614467) (lf 614467)) (node (lf 6376054815) (lf 972885282054144068) (lf 6376054815) (lf 6376054815)) (node (lf 211114554949728) (lf 882787995705966614) (lf 211114554949728) (lf 211114554949728)))) (node (node (node (lf 1543626759) (lf 3350935) (lf 972885277557784644) (lf 1543626759)) (node (lf 11745468587) (lf 6346391609265000529936) (lf 11745468587) (lf 11745468587)) (node (lf 59928820162629) (lf 9372081006510169096264) (lf 59928820162629) (lf 59928820162629)) (node (lf 1108016365787996326) (lf 675614716265152520) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 81604190059559036492267526) (lf 3309941) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 33538930286613) (lf 8264925057125391384604) (lf 33538930286613) (lf 33538930286613)) (node (lf 102762974726246480931749908) (lf 1130538755527983112) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17114734831) (lf 7969732107153134878732) (lf 17114734831) (lf 17114734831))) (node (node (lf 2080563219) (lf 10469531676) (lf 2080563219) (lf 2080563219)) (node (lf 1564843) (lf 6715398563727063498796) (lf 1564843) (lf 1564843)) (node (lf 1007709) (lf 85222218137622) (lf 1007709) (lf 1007709)) (node (lf 69826975260759) (lf 9076473705580984451092) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 10671595665) (lf 918844280247222339) (lf 10671595665) (lf 10671595665)) (node (lf 112713432342661) (lf 138550143057966) (lf 112713432342661) (lf 112713432342661)) (node (lf 15101305049) (lf 134150821412934) (lf 15101305049) (lf 15101305049)) (node (lf 3358987) (lf 6789149506826970382372) (lf 3358987) (lf 3358987))))) (node (node (node (node (lf 90119) (lf 3490077) (lf 972867685371740196) (lf 90119)) (node (lf 10773348923200854310916) (lf 14228414548) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535120453701) (lf 8855401024664405458996) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990891) (lf 1108013062084804712) (lf 1990891) (lf 1990891))) (node (node (lf 9731907717) (lf 3490125) (lf 135247849717830) (lf 9731907717)) (node (lf 1062952877763674276) (lf 98965710602256) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8707854107422429315212) (lf 123159664394326) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943819) (lf 74772159971336) (lf 16040943819) (lf 16040943819))) (node (node (lf 1140973577) (lf 878287698908119056) (lf 1140973577) (lf 1140973577)) (node (lf 9002839869819446395028) (lf 116558702215196) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426915254343) (lf 1130531059214909452) (lf 65426915254343) (lf 65426915254343)) (node (lf 7584194641) (lf 1062926485121794060) (lf 7584194641) (lf 7584194641))) (node (node (lf 3825393685) (lf 900827139401121836) (lf 3825393685) (lf 3825393685)) (node (lf 12685058221) (lf 8855355984270085161004) (lf 12685058221) (lf 12685058221)) (node (lf 9224371956932425629850) (lf 1044925281758674980) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2089211) (lf 9002893894868871446548) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1597587) (lf 3227943) (lf 972868784883286054) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 15033983072) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57730333810761) (lf 112162400469046) (lf 57730333810761) (lf 57730333810761)) (node (lf 6778560549) (lf 7231754255613330292744) (lf 6778560549) (lf 6778560549))) (node (node (lf 24740957888523) (lf 3539287) (lf 1071984262045827152) (lf 24740957888523)) (node (lf 131403384971407) (lf 9298113855443775946768) (lf 131403384971407) (lf 131403384971407)) (node (lf 62128917192777) (lf 698134917183275016) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104127639757) (lf 9003056017858387312648) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10134659219) (lf 963849490866397200) (lf 10134659219) (lf 10134659219)) (node (lf 101717107859607) (lf 7895981169550786134046) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804653068439) (lf 85221681266702) (lf 135804653068439) (lf 135804653068439)) (node (lf 16443662547) (lf 7231862345302922264590) (lf 16443662547) (lf 16443662547))) (node (node (lf 221203) (lf 900827139535339566) (lf 221203) (lf 221203)) (node (lf 2089151) (lf 9372080991117006307372) (lf 2089151) (lf 2089151)) (node (lf 14832804045) (lf 1130534359494672422) (lf 14832804045) (lf 14832804045)) (node (lf 1148555360443678942) (lf 9003074038853966594068) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 13221568645) (lf 3359031) (lf 972878680488017976) (lf 13221568645)) (node (lf 15637880997) (lf 17046683715) (lf 15637880997) (lf 15637880997)) (node (lf 1663051) (lf 8855355999663247949896) (lf 1663051) (lf 1663051)) (node (lf 7047274535) (lf 7231790284410349322248) (lf 7047274535) (lf 7047274535))) (node (node (lf 112711552868493) (lf 3260777) (lf 112711552868493) (lf 112711552868493)) (node (lf 1466419) (lf 8264852999531353325596) (lf 1466419) (lf 1466419)) (node (lf 16309182611) (lf 74775045734408) (lf 16309182611) (lf 16309182611)) (node (lf 9298240007368015970476) (lf 8781316788803793485836) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 99516339626131) (lf 783712101566103580) (lf 99516339626131) (lf 99516339626131)) (node (lf 1515701) (lf 8855392005370522796062) (lf 1515701) (lf 1515701)) (node (lf 123709622509781) (lf 137998642053140) (lf 123709622509781) (lf 123709622509781)) (node (lf 139104664576181) (lf 1062927584633421838) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 8117414155484147122316) (lf 1080962877555081268) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1728707) (lf 112161863598126) (lf 1728707) (lf 1728707)) (node (lf 17114603743) (lf 1071964473856475204) (lf 17114603743) (lf 17114603743)) (node (lf 3219847) (lf 9076680872263355498518) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764917767) (lf 3227973) (lf 1098986069003206724) (lf 4764917767)) (node (lf 15772016811) (lf 7895918111459421437968) (lf 15772016811) (lf 15772016811)) (node (lf 100344827939109294114947140) (lf 9298113888429124780108) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13282160193960349040712) (lf 9076473698983914684424) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 96216999387275) (lf 3187075) (lf 96216999387275) (lf 96216999387275)) (node (lf 64324987297813) (lf 8264952078723155656732) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311307530389) (lf 1130484879725854732) (lf 119311307530389) (lf 119311307530389)) (node (lf 140203773485231) (lf 6789149493632830849036) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5838725143) (lf 1135014318951071772) (lf 5838725143) (lf 5838725143)) (node (lf 1466523) (lf 7527082324569524437036) (lf 1466523) (lf 1466523)) (node (lf 679963) (lf 1130531059885998102) (lf 679963) (lf 679963)) (node (lf 140204310421687) (lf 738671708118220820) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 15100797073) (lf 1080973869248479299) (lf 15100797073) (lf 15100797073)) (node (lf 125908377247941) (lf 100067638165556) (lf 125908377247941) (lf 125908377247941)) (node (lf 827427) (lf 118757658394704) (lf 827427) (lf 827427)) (node (lf 3293453) (lf 7969741127546529169444) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1138821) (lf 3440927) (lf 1098968476817162276) (lf 1138821)) (node (lf 11611185285) (lf 1144030862041055299) (lf 11611185285) (lf 11611185285)) (node (lf 48933703852103) (lf 9371954894725486215220) (lf 48933703852103) (lf 48933703852103)) (node (lf 1990819) (lf 1130537662727225452) (lf 1990819) (lf 1990819))) (node (node (lf 1138699) (lf 3244369) (lf 1108004263508508742) (lf 1138699)) (node (lf 1062952877763625100) (lf 7896107262643771342864) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15973728458) (lf 139652339056726) (lf 15973728458) (lf 15973728458)) (node (lf 68726792478797) (lf 1098953083654291464) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 44531361882121) (lf 878296495001272336) (lf 44531361882121) (lf 44531361882121)) (node (lf 65424767508531) (lf 117658213859356) (lf 65424767508531) (lf 65424767508531)) (node (lf 65427317907527) (lf 1130534357749841932) (lf 65427317907527) (lf 65427317907527)) (node (lf 925801) (lf 9076842996352382992396) (lf 925801) (lf 925801))) (node (node (lf 5973155863) (lf 1080958479508570156) (lf 5973155863) (lf 5973155863)) (node (lf 16980091053) (lf 8265105209906579554348) (lf 16980091053) (lf 16980091053)) (node (lf 8389402717) (lf 1098968479434702884) (lf 8389402717) (lf 8389402717)) (node (lf 8389566573) (lf 1044916484390305812) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 1409359877) (lf 3375405) (lf 1071947978161913894) (lf 1409359877)) (node (lf 12282290311) (lf 16107044931) (lf 12282290311) (lf 12282290311)) (node (lf 99135164195684672269221896) (lf 116560447045686) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638241445) (lf 8559919828922833928200) (lf 15638241445) (lf 15638241445))) (node (node (lf 42334217707533) (lf 3539291) (lf 1108015258624950352) (lf 42334217707533)) (node (lf 1071952929991475342) (lf 8855446040869469945872) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12396716473473078755400) (lf 1130484879457419272) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 132507057823949) (lf 5460875833932270125068) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 14161207443) (lf 10939924496) (lf 14161207443) (lf 14161207443)) (node (lf 135802505322647) (lf 95668115193886) (lf 135802505322647) (lf 135802505322647)) (node (lf 1108004270019068054) (lf 1130534357884059662) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16309182643) (lf 8560027918612425900046) (lf 16309182643) (lf 16309182643))) (node (node (lf 1269907) (lf 1080959575597277230) (lf 1269907) (lf 1269907)) (node (lf 12819226783) (lf 7527091332868290822190) (lf 12819226783) (lf 12819226783)) (node (lf 14832738461) (lf 882806692436803640) (lf 14832738461) (lf 14832738461)) (node (lf 9408965512754617893054) (lf 738672807629848598) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11074183301) (lf 3178809) (lf 9076843020541638803512) (lf 11074183301)) (node (lf 127555698213028) (lf 5829873768000938803216) (lf 127555698213028) (lf 127555698213028)) (node (lf 15772262603) (lf 123158724870216) (lf 15772262603) (lf 15772262603)) (node (lf 7986798631) (lf 8559955857719852957704) (lf 7986798631) (lf 7986798631))) (node (node (lf 6346382602072256233604) (lf 3195245) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12148170899) (lf 6641602571436743295004) (lf 12148170899) (lf 12148170899)) (node (lf 64327403610181) (lf 1130531058946473992) (lf 64327403610181) (lf 64327403610181)) (node (lf 13503584177088541573166) (lf 675616915288408076) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 117110136348821) (lf 900827138327379996) (lf 117110136348821) (lf 117110136348821)) (node (lf 417835) (lf 117658348077086) (lf 417835) (lf 417835)) (node (lf 1008925627905638600) (lf 1062934734143586324) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 139104664330421) (lf 9076842997451894620174) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10551960982613777399830) (lf 13087703092) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 42336097181701) (lf 9371900848231422787630) (lf 42336097181701) (lf 42336097181701)) (node (lf 2089183) (lf 16844980294) (lf 2089183) (lf 2089183)) (node (lf 3350935) (lf 972859988790345750) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208302727) (lf 3211591) (lf 8781623064364780814404) (lf 11208302727)) (node (lf 3020251149) (lf 6420241635954756255760) (lf 3020251149) (lf 3020251149)) (node (lf 100344827939107644646129676) (lf 9371954907919625748556) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132506789404873) (lf 747672310303211528) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10671497359) (lf 3416479) (lf 10671497359) (lf 10671497359)) (node (lf 93091568025196665124454420) (lf 8264961085922410414108) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 134704738771141) (lf 747682759690207244) (lf 134704738771141) (lf 134704738771141)) (node (lf 16040911023) (lf 7969822179145682452492) (lf 16040911023) (lf 16040911023))) (node (node (lf 118208171532435) (lf 900827138461597726) (lf 118208171532435) (lf 118208171532435)) (node (lf 9224227824150015983770) (lf 98967589650476) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810635) (lf 1098963531296833558) (lf 1810635) (lf 1810635)) (node (lf 140204310192311) (lf 6789149498030877360148) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1843357) (lf 1135017065582231619) (lf 1843357) (lf 1843357)) (node (lf 7822338331541218279556) (lf 109963242962996) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 843811) (lf 129752774836304) (lf 843811) (lf 843811)) (node (lf 3408145) (lf 828752496758816804) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1138823) (lf 3178789) (lf 8707908128071660404772) (lf 1138823)) (node (lf 15369281669) (lf 1135024762163740739) (lf 15369281669) (lf 15369281669)) (node (lf 48933166964745) (lf 138550545711156) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852597349) (lf 1108016360619688046) (lf 7852597349) (lf 7852597349))) (node (node (lf 11476770955) (lf 3424597) (lf 1108015258624950342) (lf 11476770955)) (node (lf 3154436111) (lf 7896125277042280857616) (lf 3154436111) (lf 3154436111)) (node (lf 15973728398) (lf 138553498501216) (lf 15973728398) (lf 15973728398)) (node (lf 62129722466349) (lf 1062924286098538504) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 79724190736521) (lf 819734301515366416) (lf 79724190736521) (lf 79724190736521)) (node (lf 65424633159703) (lf 131951865233436) (lf 65424633159703) (lf 65424633159703)) (node (lf 103366625961301253300994070) (lf 1130538755796418572) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 132507124990184) (lf 7231790287708884205582) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 5973155849) (lf 11543273516) (lf 5973155849) (lf 5973155849)) (node (lf 4228309023) (lf 123156845821996) (lf 4228309023) (lf 4228309023)) (node (lf 6241820701) (lf 137999849930790) (lf 6241820701) (lf 6241820701)) (node (lf 1139548161054703836) (lf 1044916484390387732) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 2483134469) (lf 3178801) (lf 882806686732550200) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 1135039060579942512) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128106595131529) (lf 9371909859828724056118) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443547845) (lf 5534662808028219293704) (lf 16443547845) (lf 16443547845))) (node (node (lf 81000834017446539126980612) (lf 3440993) (lf 9076861061328427384936) (lf 81000834017446539126980612)) (node (lf 7583686701) (lf 9298239956233342550032) (lf 7583686701) (lf 7583686701)) (node (lf 101553901350691461164236816) (lf 747682759421771784) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 132507057627309) (lf 5534689831825006821388) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1946329107) (lf 1134996725959720976) (lf 1946329107) (lf 1946329107)) (node (lf 9076653869361651925142) (lf 8264961087021922041886) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287348821) (lf 1130485979774369812) (lf 53332287348821) (lf 53332287348821)) (node (lf 68727329415221) (lf 828740402130911246) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10478020865789331144716) (lf 1135002774548742190) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1548473) (lf 100067235512366) (lf 1548473) (lf 1548473)) (node (lf 6510338135) (lf 107762541969476) (lf 6510338135) (lf 6510338135)) (node (lf 8389533793) (lf 9076545764274534137878) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 1006706695) (lf 3440955) (lf 1044942872669372484) (lf 1006706695)) (node (lf 1400875) (lf 7822122127965194256400) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 9298239987019668127816) (lf 1679437) (lf 1679437)) (node (lf 15638257831) (lf 6124994647185017716744) (lf 15638257831) (lf 15638257831))) (node (node (lf 7527046286980775231620) (lf 3482023) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16308920467) (lf 8855211860285916020764) (lf 16308920467) (lf 16308920467)) (node (lf 102762974726248130400632900) (lf 1130534357481406472) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192090799) (lf 6789140486433576091660) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 954862087519248530) (lf 954848888547205148) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1548459) (lf 9371954882630858309662) (lf 1548459) (lf 1548459)) (node (lf 123159866671304) (lf 747682760361295894) (lf 123159866671304) (lf 123159866671304)) (node (lf 1135041812513849524) (lf 675621313334919188) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 14966579351) (lf 12214362166) (lf 14966579351) (lf 14966579351)) (node (lf 97926681115941660810297348) (lf 123156980039726) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6510321745) (lf 129752774836294) (lf 6510321745) (lf 6510321745)) (node (lf 3211529) (lf 8707836062781040951318) (lf 3211529) (lf 3211529)))) (node (node (node (lf 747680011046158471) (lf 3342663) (lf 9076843027138708570180) (lf 747680011046158471)) (node (lf 59926403915789) (lf 8855211853688846254096) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306960629957) (lf 139651667968076) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175145189) (lf 7969822176946659196936) (lf 16175145189) (lf 16175145189))) (node (node (lf 10671480967) (lf 3359103) (lf 10671480967) (lf 10671480967)) (node (lf 101716973625493) (lf 109961632350236) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704470204565) (lf 1130511268005314572) (lf 134704470204565) (lf 134704470204565)) (node (lf 7584211053) (lf 7969876222341210996748) (lf 7584211053) (lf 7584211053))) (node (node (lf 118209782145159) (lf 13087522846) (lf 118209782145159) (lf 118209782145159)) (node (lf 8389107765) (lf 7527172396562072010796) (lf 8389107765) (lf 8389107765)) (node (lf 1827019) (lf 747687708499165220) (lf 1827019) (lf 1827019)) (node (lf 1144050111280234678) (lf 8707691946493453205524) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 319523) (lf 1080976068271767619) (lf 319523) (lf 319523)) (node (lf 56630687899719) (lf 112162266251316) (lf 56630687899719) (lf 56630687899719)) (node (lf 1925349) (lf 138005084799056) (lf 1925349) (lf 1925349)) (node (lf 3375385) (lf 882795692287361060) (lf 3375385) (lf 3375385)))))) (node (node (node (node (node (lf 90117) (lf 3391773) (lf 1044925280483328036) (lf 90117)) (node (lf 1466531) (lf 1135019264605519939) (lf 1466531) (lf 1466531)) (node (lf 98531217821732469624815622) (lf 9298113875234985246772) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990887) (lf 1071984265065775208) (lf 1990887) (lf 1990887))) (node (node (lf 9731907719) (lf 3391821) (lf 129749620490310) (lf 9731907719)) (node (lf 130304812884133) (lf 8855220860888101011472) (lf 130304812884133) (lf 130304812884133)) (node (lf 990904631520952460) (lf 131955623329876) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040960235) (lf 8707745983091911983112) (lf 16040960235) (lf 16040960235))) (node (node (lf 9346855575561) (lf 3244417) (lf 9346855575561) (lf 9346855575561)) (node (lf 6936804533563976614036) (lf 9298077833243826683932) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9003002017000365523092) (lf 972862741059141644) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7584211025) (lf 1062926485121712140) (lf 7584211025) (lf 7584211025))) (node (node (lf 963870386419851398) (lf 810742501865848876) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1548461) (lf 7822338316140471222316) (lf 1548461) (lf 1548461)) (node (lf 1728667) (lf 137999715794980) (lf 1728667) (lf 1728667)) (node (lf 1040507) (lf 8560172037099036901396) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1335435) (lf 3326245) (lf 882796791798988838) (lf 1335435)) (node (lf 10846928735012479320070) (lf 15033172003) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57730333745221) (lf 7822338321638029361206) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315693605) (lf 6051162634893771505672) (lf 7315693605) (lf 7315693605))) (node (node (lf 7453250302387237781643) (lf 3408215) (lf 1098997064119550032) (lf 7453250302387237781643)) (node (lf 61026049777679) (lf 9371864802941729341456) (lf 61026049777679) (lf 61026049777679)) (node (lf 62128917192781) (lf 9372081028500401651824) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104396091627) (lf 8707836055084459556872) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1204243) (lf 918813493921603600) (lf 1204243) (lf 1204243)) (node (lf 101717107957911) (lf 6641602572536254922782) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804653084887) (lf 882790748645785614) (lf 135804653084887) (lf 135804653084887)) (node (lf 1990771) (lf 9076473702282449567758) (lf 1990771) (lf 1990771))) (node (node (lf 1261056277933621256) (lf 1144021519279570988) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 1564855) (lf 9372026947921477763116) (lf 1564855) (lf 1564855)) (node (lf 15101305037) (lf 1130531060959739942) (lf 15101305037) (lf 15101305037)) (node (lf 2089087) (lf 9002983966861419020308) (lf 2089087) (lf 2089087)))) (node (node (node (lf 9463472261) (lf 3391797) (lf 101160439038008) (lf 9463472261)) (node (lf 15637880999) (lf 16912449603) (lf 15637880999) (lf 15637880999)) (node (lf 1044953874296242312) (lf 138550679928886) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7449944167) (lf 7969633025762309292040) (lf 7449944167) (lf 7449944167))) (node (node (lf 95117487743109) (lf 3178857) (lf 95117487743109) (lf 95117487743109)) (node (lf 1369155862459154448) (lf 6346391615862070296604) (lf 1369155862459154448) (lf 1369155862459154448)) (node (lf 14295916691) (lf 137997836664840) (lf 14295916691) (lf 14295916691)) (node (lf 9298240007368016167116) (lf 7969660049559096819724) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 3556941829) (lf 711654507528044572) (lf 3556941829) (lf 3556941829)) (node (lf 12416639157) (lf 8265060166213724373022) (lf 12416639157) (lf 12416639157)) (node (lf 6510288981) (lf 85222083837972) (lf 6510288981) (lf 6510288981)) (node (lf 13724904574675183108148) (lf 1107963581578133518) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10537312397) (lf 918833285130903604) (lf 10537312397) (lf 10537312397)) (node (lf 680003) (lf 9298059828740921819182) (lf 680003) (lf 680003)) (node (lf 8523603999) (lf 1044942876092203076) (lf 8523603999) (lf 8523603999)) (node (lf 3162371) (lf 7969876227838769135638) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617368583) (lf 3547567) (lf 1044942872669454404) (lf 2617368583)) (node (lf 11611234443) (lf 6715326490739862650896) (lf 11611234443) (lf 11611234443)) (node (lf 44535388872717) (lf 8265096220299510841420) (lf 44535388872717) (lf 44535388872717)) (node (lf 1908841) (lf 7969669054559328321544) (lf 1908841) (lf 1908841))) (node (node (lf 9961376916589078724614) (lf 3342709) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 31339638464533) (lf 95667980976156) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726248130400518164) (lf 698136016963354636) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140203907735727) (lf 8560027917512914272268) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 3691175955) (lf 13087506460) (lf 3691175955) (lf 3691175955)) (node (lf 1564827) (lf 7895990184446622285868) (lf 1564827) (lf 1564827)) (node (lf 778323) (lf 972862741730230294) (lf 778323) (lf 778323)) (node (lf 69826975162423) (lf 6125057704176870785044) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 1302685) (lf 918844288233209928) (lf 1302685) (lf 1302685)) (node (lf 125908377215173) (lf 139649654702126) (lf 125908377215173) (lf 125908377215173)) (node (lf 123709958095064) (lf 138005084799046) (lf 123709958095064) (lf 123709958095064)) (node (lf 3490059) (lf 7231871364596804927524) (lf 3490059) (lf 3490059))))) (node (node (node (node (lf 548871) (lf 3522845) (lf 1044925280483409956) (lf 548871)) (node (lf 10773348927598900822020) (lf 14227767363) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 48933166964805) (lf 117659824472116) (lf 48933166964805) (lf 48933166964805)) (node (lf 1925315) (lf 1130538761970434152) (lf 1925315) (lf 1925315))) (node (node (lf 13490004101) (lf 3539277) (lf 1044953867785797702) (lf 13490004101)) (node (lf 1062944631225090188) (lf 7379517363785671557136) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1062970472097415308) (lf 9298167937122211463254) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16040943787) (lf 972852292208869384) (lf 16040943787) (lf 16040943787))) (node (node (lf 44531361898505) (lf 711647910458277904) (lf 44531361898505) (lf 44531361898505)) (node (lf 9002857884217955877012) (lf 9298113862040845713436) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106488855) (lf 1062934733606715404) (lf 48934106488855) (lf 48934106488855)) (node (lf 925805) (lf 1071933684510752780) (lf 925805) (lf 925805))) (node (node (lf 5972877333) (lf 918828892922937388) (lf 5972877333) (lf 5972877333)) (node (lf 12685058205) (lf 112161729380396) (lf 12685058205) (lf 12685058205)) (node (lf 1810525) (lf 1062939682415673380) (lf 1810525) (lf 1810525)) (node (lf 2056435) (lf 9076680871163843870740) (lf 2056435) (lf 2056435)))) (node (node (node (lf 7158066364012550996100) (lf 3260711) (lf 1107976775717666854) (lf 7158066364012550996100)) (node (lf 12282355879) (lf 1135030264486920288) (lf 12282355879) (lf 12282355879)) (node (lf 48933703852041) (lf 9371864823832450269238) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906709733) (lf 630578719320277000) (lf 15906709733) (lf 15906709733))) (node (node (lf 42333143932939) (lf 3359067) (lf 1099005860212703312) (lf 42333143932939)) (node (lf 131403384938639) (lf 9371900831738748370960) (lf 131403384938639) (lf 131403384938639)) (node (lf 53331750363153) (lf 698136016694919176) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104127639725) (lf 9076842994153359736840) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 12013707411) (lf 1080953530431176720) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669479) (lf 8855211861385427648542) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108007568621101266) (lf 1044920335231418382) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 16443662515) (lf 738668408912248846) (lf 16443662515) (lf 16443662515))) (node (node (lf 221195) (lf 918841538044854318) (lf 221195) (lf 221195)) (node (lf 12819292335) (lf 8855247898978539700270) (lf 12819292335) (lf 12819292335)) (node (lf 16980353237) (lf 1130537658029604902) (lf 16980353237) (lf 16980353237)) (node (lf 1148555360443678910) (lf 9076861015148939018260) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 10000375941) (lf 3408183) (lf 1062950674377605176) (lf 10000375941)) (node (lf 15637717129) (lf 17047249022) (lf 15637717129) (lf 15637717129)) (node (lf 7181279307) (lf 112163608428616) (lf 7181279307) (lf 7181279307)) (node (lf 7449927751) (lf 666607516339306504) (lf 7449927751) (lf 7449927751))) (node (node (lf 95118293049477) (lf 3309929) (lf 95118293049477) (lf 95118293049477)) (node (lf 3691421747) (lf 8855148809891132719132) (lf 3691421747) (lf 3691421747)) (node (lf 8929188018558074372242) (lf 137997836746760) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9298226494919463764140) (lf 9002677717688710758412) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 117108525670547) (lf 810737553593761820) (lf 117108525670547) (lf 117108525670547)) (node (lf 516157) (lf 116558836432926) (lf 516157) (lf 516157)) (node (lf 119311441764553) (lf 972862741596012564) (lf 119311441764553) (lf 119311441764553)) (node (lf 134706483601589) (lf 1071934784022380558) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1302559) (lf 12080021539) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 9298077843139431333934) (lf 1613893) (lf 1613893)) (node (lf 1827031) (lf 1098986071620747332) (lf 1827031) (lf 1827031)) (node (lf 3293443) (lf 82468741365782) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4765048839) (lf 3293509) (lf 1107993268392165444) (lf 4765048839)) (node (lf 8633859947400709554314) (lf 86871082516496) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100344237589254090412032012) (lf 117661435084876) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1621353597059760200) (lf 738665111048454152) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 9731956875) (lf 3219847) (lf 9731956875) (lf 9731956875)) (node (lf 93089501971846011145191444) (lf 98966515908636) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 117112149942421) (lf 698140415009931276) (lf 117112149942421) (lf 117112149942421)) (node (lf 16040943791) (lf 747674509326467084) (lf 16040943791) (lf 16040943791))) (node (node (lf 3691175943) (lf 1144003926019784732) (lf 3691175943) (lf 3691175943)) (node (lf 2056371) (lf 7822230229749414133804) (lf 2056371) (lf 2056371)) (node (lf 104576584825608356753915930) (lf 1062934734277804054) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 135805995245751) (lf 8560027921910960783380) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1843359) (lf 1080973874818842696) (lf 1843359) (lf 1843359)) (node (lf 117111747289221) (lf 9371765743541136310324) (lf 117111747289221) (lf 117111747289221)) (node (lf 876647) (lf 138003205521488) (lf 876647) (lf 876647)) (node (lf 3162383) (lf 8560036937906308562980) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1204357) (lf 3473695) (lf 1107975676206120996) (lf 1204357)) (node (lf 15369347237) (lf 1080981565829988419) (lf 15369347237) (lf 15369347237)) (node (lf 57729796874311) (lf 131953475846196) (lf 57729796874311) (lf 57729796874311)) (node (lf 8929278100447367282850) (lf 1108015261108060268) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1006739467) (lf 3293521) (lf 1062977062656868422) (lf 1006739467)) (node (lf 1433647) (lf 8265042144118633463824) (lf 1433647) (lf 1433647)) (node (lf 14899822734) (lf 9372081014206750490710) (lf 14899822734) (lf 14899822734)) (node (lf 59930564993069) (lf 1107960283043250184) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 5435957261) (lf 783715955024183312) (lf 5435957261) (lf 5435957261)) (node (lf 31339772698647) (lf 123155772080156) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232641372183) (lf 1098963530625744908) (lf 52232641372183) (lf 52232641372183)) (node (lf 7584161873) (lf 9076861010750892507148) (lf 7584161873) (lf 7584161873))) (node (node (lf 3825377289) (lf 1080958476085649452) (lf 3825377289) (lf 3825377289)) (node (lf 16980091037) (lf 117659287601196) (lf 16980091037) (lf 16980091037)) (node (lf 6510321693) (lf 882796796832153638) (lf 6510321693) (lf 6510321693)) (node (lf 8389566557) (lf 1062930883168223252) (lf 8389566557) (lf 8389566557)))) (node (node (node (lf 2483101701) (lf 3457325) (lf 1107976775717748774) (lf 2483101701)) (node (lf 15503646887) (lf 16107724912) (lf 15503646887) (lf 15503646887)) (node (lf 99135754527527676485861384) (lf 8265105215404137693238) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443613413) (lf 8707493781512778776584) (lf 16443613413) (lf 16443613413))) (node (node (lf 42334217674757) (lf 3318163) (lf 1108019656671526992) (lf 42334217674757)) (node (lf 1071961176664260750) (lf 123154966773776) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12396644407632368042000) (lf 698140414741495816) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 132507057823917) (lf 6051171644292049518604) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14161436819) (lf 9664225296) (lf 14161436819) (lf 14161436819)) (node (lf 135801968320663) (lf 8264952079822667284510) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108007568621101206) (lf 1130537656418992142) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 9224480056519836713138) (lf 8707601871202370748430) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1269899) (lf 11678277678) (lf 1269899) (lf 1269899)) (node (lf 17114325167) (lf 7896026214343152943150) (lf 17114325167) (lf 17114325167)) (node (lf 16980353181) (lf 101165472202808) (lf 16980353181) (lf 16980353181)) (node (lf 8523849841) (lf 7969732112650693017622) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 13221666949) (lf 3277113) (lf 9076861034940148318264) (lf 13221666949)) (node (lf 127554490237064) (lf 6420169578360718196752) (lf 127554490237064) (lf 127554490237064)) (node (lf 13758980235) (lf 9298167929425630068808) (lf 13758980235) (lf 13758980235)) (node (lf 6912794663) (lf 8707529810309797806088) (lf 6912794663) (lf 6912794663))) (node (node (lf 7526974222789667537028) (lf 3244397) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16308936883) (lf 7379472334386467536924) (lf 16308936883) (lf 16308936883)) (node (lf 48933972254741) (lf 1062934733338279944) (lf 48933972254741) (lf 48933972254741)) (node (lf 13503584177088541540398) (lf 7969669056758351577100) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 117110136283269) (lf 918820090991370268) (lf 117110136283269) (lf 117110136283269)) (node (lf 94905178124558540946620442) (lf 9371909846634584522782) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 123159866687700) (lf 1130534358286712852) (lf 123159866687700) (lf 123159866687700)) (node (lf 134705544077493) (lf 9076861011850404134926) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10551960982613777399822) (lf 1135006073083625524) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 97926681115943860034904130) (lf 8855401021365870575662) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1826975) (lf 118757658394694) (lf 1826975) (lf 1826975)) (node (lf 3449251) (lf 1044917583902015510) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10134610055) (lf 3227975) (lf 9076770969544670511172) (lf 10134610055)) (node (lf 3020201997) (lf 7379472327789397770256) (lf 3020201997) (lf 3020201997)) (node (lf 100344827939109294114897932) (lf 131955086458956) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16175145191) (lf 7231952413996934955016) (lf 16175145191) (lf 16175145191))) (node (node (lf 11745239183) (lf 3441021) (lf 11745239183) (lf 11745239183)) (node (lf 101716973740197) (lf 100066027552796) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311307415701) (lf 1130494775330652172) (lf 119311307415701) (lf 119311307415701)) (node (lf 17114718383) (lf 8707691942095406694412) (lf 17114718383) (lf 17114718383))) (node (node (lf 118209782145171) (lf 1080953531370700830) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548349) (lf 9297969755648862617644) (lf 1548349) (lf 1548349)) (node (lf 2056413) (lf 1130537656955863062) (lf 2056413) (lf 2056413)) (node (lf 135805189939383) (lf 7231871355800711905300) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1843345) (lf 1144024264971190339) (lf 1843345) (lf 1843345)) (node (lf 8412634141899923931268) (lf 7822338320538517733428) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 942187) (lf 138004547862608) (lf 942187) (lf 942187)) (node (lf 3457297) (lf 7969822192339821985828) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1204359) (lf 3195173) (lf 9076843009546522525732) (lf 1204359)) (node (lf 99517413499013) (lf 1135024766928781398) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259986953) (lf 139650057355316) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047258181) (lf 1130538762373087342) (lf 7047258181) (lf 7047258181))) (node (node (lf 13624254603) (lf 3473749) (lf 1108019656671526982) (lf 13624254603)) (node (lf 7449468967) (lf 8265060158517142978576) (lf 7449468967) (lf 7449468967)) (node (lf 130856783528078) (lf 139653010145376) (lf 130856783528078) (lf 130856783528078)) (node (lf 68726792233005) (lf 1071931485487497224) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9731956877) (lf 900809545336029200) (lf 9731956877) (lf 9731956877)) (node (lf 93694038668630720082395158) (lf 9298239962830412316700) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103367511432038939215151126) (lf 738668406630473742) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507124990184) (lf 666610815545278478) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1261038683465875464) (lf 13087637548) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 8523341879) (lf 9298167914032467279916) (lf 8523341879) (lf 8523341879)) (node (lf 8389369933) (lf 91269867634726) (lf 8389369933) (lf 8389369933)) (node (lf 1139548161054703804) (lf 1062930883168305172) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 4630618117) (lf 3211569) (lf 882806687403638840) (lf 4630618117)) (node (lf 12416508069) (lf 1144046257687216240) (lf 12416508069) (lf 12416508069)) (node (lf 128107668906121) (lf 123157516910646) (lf 128107668906121) (lf 128107668906121)) (node (lf 16443547813) (lf 6789041405042750504968) (lf 16443547813) (lf 16443547813))) (node (node (lf 95117487743115) (lf 3514795) (lf 9076870070726705397868) (lf 95117487743115)) (node (lf 7583686673) (lf 9372026932528314974224) (lf 7583686673) (lf 7583686673)) (node (lf 1728595) (lf 1130494775062216712) (lf 1728595) (lf 1728595)) (node (lf 139104127590605) (lf 6051198665889813790732) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3556941843) (lf 1134986279256612880) (lf 3556941843) (lf 3556941843)) (node (lf 9076653868811560468630) (lf 8855256897381701435422) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106603593) (lf 738675560972320788) (lf 48934106603593) (lf 48934106603593)) (node (lf 64329148440629) (lf 882783596988366862) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 10478164980977407000588) (lf 1135002771931029550) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12752224440) (lf 9371765740242601426990) (lf 12752224440) (lf 12752224440)) (node (lf 8523620447) (lf 138001863196740) (lf 8523620447) (lf 8523620447)) (node (lf 211114689265776) (lf 828744800177422358) (lf 211114689265776) (lf 211114689265776)))) (node (node (node (lf 1543577607) (lf 3473723) (lf 1062957271447289924) (lf 1543577607)) (node (lf 3154485291) (lf 8264843985735028801552) (lf 3154485291) (lf 3154485291)) (node (lf 44535388921925) (lf 9372026963314640552008) (lf 44535388921925) (lf 44535388921925)) (node (lf 16577847527) (lf 6789077433839769534472) (lf 16577847527) (lf 16577847527))) (node (node (lf 7527046286980976582788) (lf 3178869) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 8929043885775664726162) (lf 94568469331996) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762089264516544363790356) (lf 1098963530357309448) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140203907735783) (lf 7231862344203410636812) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 954862087049461892) (lf 1080953531236483100) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1548443) (lf 131951999451166) (lf 1548443) (lf 1548443)) (node (lf 778333) (lf 1130494776001740822) (lf 778333) (lf 778333)) (node (lf 1103514964915290292) (lf 7969669061156398088212) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 12819095695) (lf 13087719478) (lf 12819095695) (lf 12819095695)) (node (lf 97926681115943859833552900) (lf 9298167915131978907694) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6510288977) (lf 138004547862598) (lf 6510288977) (lf 6510288977)) (node (lf 3227913) (lf 9076770944255903072278) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1122313) (lf 3375433) (lf 9003074065242245660740) (lf 1122313)) (node (lf 90673421238057828838834188) (lf 94567664025616) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 121509793800333) (lf 9372081008709192351820) (lf 121509793800333) (lf 121509793800333)) (node (lf 15638241481) (lf 882780298453483528) (lf 15638241481) (lf 15638241481))) (node (node (lf 11745222791) (lf 3383707) (lf 11745222791) (lf 11745222791)) (node (lf 134702591025317) (lf 7822338307344378200092) (lf 134702591025317) (lf 134702591025317)) (node (lf 9003002018649834406084) (lf 85221546967052) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7584211049) (lf 8707745985290935238668) (lf 7584211049) (lf 7584211049))) (node (node (lf 819742003734659206) (lf 1134993975838007326) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4094009373) (lf 7822320301741961707564) (lf 4094009373) (lf 4094009373)) (node (lf 2056415) (lf 882795697320525860) (lf 2056415) (lf 2056415)) (node (lf 1112522164304265398) (lf 9002839851673342902292) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 417827) (lf 1080976073842098252) (lf 417827) (lf 417827)) (node (lf 47833655336967) (lf 9298077846437966217268) (lf 47833655336967) (lf 47833655336967)) (node (lf 1990885) (lf 138005219033168) (lf 1990885) (lf 1990885)) (node (lf 3408153) (lf 7969876235535350530084) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 286725) (lf 3440925) (lf 1062939679261245476) (lf 286725)) (node (lf 1351717) (lf 1135019269370642508) (lf 1351717) (lf 1351717)) (node (lf 12027736550504384708614) (lf 9371900851529957670964) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1892547) (lf 1130534363923857512) (lf 1892547) (lf 1892547))) (node (node (lf 110510650499207) (lf 3440973) (lf 130849266335814) (lf 110510650499207)) (node (lf 130303739076749) (lf 95667175669776) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062962225558880396) (lf 138552693194836) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 15906726091) (lf 9002893888271801679880) (lf 15906726091) (lf 15906726091))) (node (node (lf 1140973581) (lf 3342721) (lf 1140973581) (lf 1140973581)) (node (lf 9002857885867424759972) (lf 8265096193911231774748) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002018649834291348) (lf 972854493581082636) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7584194665) (lf 972854491232206860) (lf 7584194665) (lf 7584194665))) (node (node (lf 7896026205551422750854) (lf 900814494413422636) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1548445) (lf 7896125292435443646508) (lf 1548445) (lf 1548445)) (node (lf 2056395) (lf 1044925280483049499) (lf 2056395) (lf 2056395)) (node (lf 1007723) (lf 8707745989688981749780) (lf 1007723) (lf 1007723)))) (node (node (node (lf 1597579) (lf 3162407) (lf 7969876236634862157862) (lf 1597579)) (node (lf 10847144907794593103878) (lf 15033720928) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933166948361) (lf 7896125297933001785398) (lf 48933166948361) (lf 48933166948361)) (node (lf 7852564549) (lf 6124949611188743929864) (lf 7852564549) (lf 7852564549))) (node (node (lf 1155085) (lf 3424599) (lf 1108004263508508752) (lf 1155085)) (node (lf 91277957943849737030778894) (lf 8855391997673941401616) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 53331750395921) (lf 139654889193596) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507057873101) (lf 9076770936559321677832) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1543675923) (lf 918841536031588368) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669491) (lf 7527046288075924013086) (lf 135802102669491) (lf 135802102669491)) (node (lf 122610110881943) (lf 85221681184782) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986913395) (lf 6125057700878335901710) (lf 7986913395) (lf 7986913395))) (node (node (lf 237595) (lf 810743601377476654) (lf 237595) (lf 237595)) (node (lf 1564847) (lf 138550008840236) (lf 1564847) (lf 1564847)) (node (lf 16980386013) (lf 1062940781927301158) (lf 16980386013) (lf 16980386013)) (node (lf 115457101795695841518534718) (lf 9076770943156391444500) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 10000343173) (lf 3424565) (lf 1062950674377523256) (lf 10000343173)) (node (lf 15637733513) (lf 16913031292) (lf 15637733513) (lf 15637733513)) (node (lf 127557845983368) (lf 139650191573046) (lf 127557845983368) (lf 127557845983368)) (node (lf 7986815079) (lf 5534689829625983565832) (lf 7986815079) (lf 7986815079))) (node (node (lf 112709673787525) (lf 3211625) (lf 112709673787525) (lf 112709673787525)) (node (lf 167133283991568) (lf 6715326497336932417564) (lf 167133283991568) (lf 167133283991568)) (node (lf 16309215443) (lf 74772159619080) (lf 16309215443) (lf 16309215443)) (node (lf 9298240007368016167084) (lf 8559955859918876213260) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 5704687637) (lf 774708756574732316) (lf 5704687637) (lf 5704687637)) (node (lf 12416639157) (lf 8855355976573503766558) (lf 12416639157) (lf 12416639157)) (node (lf 5973385289) (lf 137998641971220) (lf 5973385289) (lf 5973385289)) (node (lf 112434676543674628493180980) (lf 972855590743834638) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 14832345229) (lf 954862087988478004) (lf 14832345229) (lf 14832345229)) (node (lf 1614019) (lf 9371846805035894243374) (lf 1614019) (lf 1614019)) (node (lf 15101321431) (lf 1130531062973005892) (lf 15101321431) (lf 15101321431)) (node (lf 3187075) (lf 8560172038198548529174) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764852231) (lf 3178821) (lf 1062957271447371844) (lf 4764852231)) (node (lf 15772000427) (lf 7379409277394614468624) (lf 15772000427) (lf 15772000427)) (node (lf 59928820162573) (lf 8855392030659290234956) (lf 59928820162573) (lf 59928820162573)) (node (lf 13282160193960349040712) (lf 8559964864919107715080) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 9961448974183116652550) (lf 3252619) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 64325255864357) (lf 9371729701549977747484) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311307530437) (lf 698139315498287116) (lf 119311307530437) (lf 119311307530437)) (node (lf 16175194287) (lf 8707601870102859120652) (lf 16175194287) (lf 16175194287))) (node (node (lf 5838659603) (lf 1134996726765027356) (lf 5838659603) (lf 5838659603)) (node (lf 2056383) (lf 95669054717996) (lf 2056383) (lf 2056383)) (node (lf 778315) (lf 972859991139221526) (lf 778315) (lf 778315)) (node (lf 69826975031351) (lf 7231862348601457147924) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 15100797085) (lf 954873077803057219) (lf 15100797085) (lf 15100797085)) (node (lf 117111478853765) (lf 9372080992216517935150) (lf 117111478853765) (lf 117111478853765)) (node (lf 843877) (lf 135250333057094) (lf 843877) (lf 843877)) (node (lf 3195149) (lf 747687702794911780) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359007) (lf 1062939679261327396) (lf 77978150488493595035746308)) (node (lf 88255274414894044026257412) (lf 14228676692) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57729259987013) (lf 123157382692916) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925283) (lf 1130534364192292972) (lf 1925283) (lf 1925283))) (node (node (lf 13490069641) (lf 3178833) (lf 1062968266563715142) (lf 13490069641)) (node (lf 1062952877763674252) (lf 100065222246416) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16040681615) (lf 131955757547606) (lf 16040681615) (lf 16040681615)) (node (lf 9224444023324234301610) (lf 1044909887320539144) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5435957263) (lf 774708755769425936) (lf 5435957263) (lf 5435957263)) (node (lf 9002857885867424645268) (lf 9371900838335818137628) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426915254295) (lf 1130533258238197772) (lf 65426915254295) (lf 65426915254295)) (node (lf 7584194641) (lf 1098955282677628940) (lf 7584194641) (lf 7584194641))) (node (node (lf 3825393673) (lf 918828887084392492) (lf 3825393673) (lf 3825393673)) (node (lf 16980091061) (lf 8855392013067104190508) (lf 16980091061) (lf 16980091061)) (node (lf 6510321749) (lf 1130533259848810532) (lf 6510321749) (lf 6510321749)) (node (lf 2056427) (lf 81369229738004) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1089541) (lf 3309863) (lf 972868784883367974) (lf 1089541)) (node (lf 11745419399) (lf 1144037463741677664) (lf 11745419399) (lf 11745419399)) (node (lf 57729796874249) (lf 8265096208204882935862) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443580645) (lf 630578719991365640) (lf 16443580645) (lf 16443580645))) (node (node (lf 24740957921293) (lf 3391835) (lf 1108013059601662032) (lf 24740957921293)) (node (lf 855780147877691534) (lf 8855401004873196158992) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 62127843385361) (lf 1130481580922486792) (lf 62127843385361) (lf 62127843385361)) (node (lf 130307900154029) (lf 9003074032256896827400) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 14161191059) (lf 1080943082922860560) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669463) (lf 94568603549726) (lf 135802102669463) (lf 135802102669463)) (node (lf 999917878962176150) (lf 1062934733740933134) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 16577880275) (lf 738668409583337486) (lf 16577880275) (lf 16577880275))) (node (node (lf 1286299) (lf 963865983540813870) (lf 1286299) (lf 1286299)) (node (lf 12819292319) (lf 98967723868206) (lf 12819292319) (lf 12819292319)) (node (lf 14832803997) (lf 1107976778201088038) (lf 14832803997) (lf 14832803997)) (node (lf 1148555360443547838) (lf 6125057705276382412822) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 11074117765) (lf 3424567) (lf 1098979471933440056) (lf 11074117765)) (node (lf 15637880969) (lf 1144052852273938499) (lf 15637880969) (lf 15637880969)) (node (lf 5167996939) (lf 116561655005256) (lf 5167996939) (lf 5167996939)) (node (lf 7449927719) (lf 666607517010395144) (lf 7449927719) (lf 7449927719))) (node (node (lf 112711552835717) (lf 3342697) (lf 112711552835717) (lf 112711552835717)) (node (lf 7717969971) (lf 86871887822876) (lf 7717969971) (lf 7717969971)) (node (lf 1744981) (lf 972862740790706184) (lf 1744981) (lf 1744981)) (node (lf 9298240007367613317292) (lf 7231799293808627335180) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 99516339626117) (lf 900805692213190684) (lf 99516339626117) (lf 99516339626117)) (node (lf 1007677) (lf 8265105202209998159902) (lf 1007677) (lf 1007677)) (node (lf 123709622509769) (lf 1044920335634071572) (lf 123709622509769) (lf 123709622509769)) (node (lf 139104664461525) (lf 1098956382189256718) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10551816850382935736334) (lf 12080930868) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 46734412161093) (lf 8265096203806836424750) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114587351) (lf 1130537660042870852) (lf 17114587351) (lf 17114587351)) (node (lf 3318163) (lf 1044917583901933590) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9597689991) (lf 3342661) (lf 8560262135479863541828) (lf 9597689991)) (node (lf 1417261) (lf 9297870661063897497616) (lf 1417261) (lf 1417261)) (node (lf 100344827885064449117683724) (lf 123158993305676) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1621357445551800392) (lf 8707601867903835865096) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 96216999387271) (lf 3375485) (lf 96216999387271) (lf 96216999387271)) (node (lf 93091568025198314593337380) (lf 9297969746852769595420) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134705007239381) (lf 738675560435449868) (lf 134705007239381) (lf 134705007239381)) (node (lf 17114718439) (lf 7231952416195958210572) (lf 17114718439) (lf 17114718439))) (node (node (lf 5838921751) (lf 1144000075715338268) (lf 5838921751) (lf 5838921751)) (node (lf 1400987) (lf 8264952087519248678956) (lf 1400987) (lf 1400987)) (node (lf 1827037) (lf 1071941933532561430) (lf 1827037) (lf 1827037)) (node (lf 140204310323415) (lf 8707601874500905631764) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1286289) (lf 13422362691) (lf 1286289) (lf 1286289)) (node (lf 125907840311429) (lf 7527172400960118521908) (lf 125907840311429) (lf 125907840311429)) (node (lf 942183) (lf 127553751547984) (lf 942183) (lf 942183)) (node (lf 3211535) (lf 9076545771971115532324) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1335429) (lf 3490079) (lf 8560262117887677497380) (lf 1335429)) (node (lf 12148056197) (lf 14362632278) (lf 12148056197) (lf 12148056197)) (node (lf 44535120453641) (lf 9298239976024551850036) (lf 44535120453641) (lf 44535120453641)) (node (lf 1876069) (lf 1130538762238869612) (lf 1876069) (lf 1876069))) (node (node (lf 80396297311661228071944203) (lf 3375445) (lf 1099005860212703302) (lf 80396297311661228071944203)) (node (lf 3154468903) (lf 8855337954478412857360) (lf 3154468903) (lf 3154468903)) (node (lf 15973564558) (lf 131956428636256) (lf 15973564558) (lf 15973564558)) (node (lf 68727060930637) (lf 972852292208951304) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5435957257) (lf 878297594512916496) (lf 5435957257) (lf 5435957257)) (node (lf 65424767508519) (lf 9298167905236374257692) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426780905495) (lf 1130537656284774412) (lf 65426780905495) (lf 65426780905495)) (node (lf 925777) (lf 5534689832924518449166) (lf 925777) (lf 925777))) (node (node (lf 5972860937) (lf 1080971124496269356) (lf 5972860937) (lf 5972860937)) (node (lf 1564735) (lf 9371909854331165917228) (lf 1564735) (lf 1564735)) (node (lf 6241820749) (lf 1130511269750145062) (lf 6241820749) (lf 6241820749)) (node (lf 8389566525) (lf 1107966880113016852) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 4630585349) (lf 3359023) (lf 9076843010646034153510) (lf 4630585349)) (node (lf 100617059360903) (lf 1135039058432458864) (lf 100617059360903) (lf 100617059360903)) (node (lf 128107668906181) (lf 8855401025763917086774) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906676933) (lf 9002641686692668473352) (lf 15906676933) (lf 15906676933))) (node (node (lf 42334217805837) (lf 3375457) (lf 9076843038133824847960) (lf 42334217805837)) (node (lf 1071961176664227982) (lf 9298167898639304491024) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12396716465226405969936) (lf 1130485978969063432) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 139104396091597) (lf 6789041407241773760524) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 7748434236364146507923) (lf 13087408144) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 98966650126366) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568553951382) (lf 1130538755930636302) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2007157) (lf 9002749776382260445198) (lf 2007157) (lf 2007157))) (node (node (lf 1286173) (lf 11677491246) (lf 1286173) (lf 1286173)) (node (lf 17114325151) (lf 8264961095818015064110) (lf 17114325151) (lf 17114325151)) (node (lf 9298167940976408625308) (lf 1044936279022436408) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 8523849825) (lf 8560027923010472411158) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 13221798021) (lf 3359035) (lf 107757508804676) (lf 13221798021)) (node (lf 127555698213000) (lf 6641530507245635469328) (lf 127555698213000) (lf 127555698213000)) (node (lf 1925323) (lf 9371954905720602493000) (lf 1925323) (lf 1925323)) (node (lf 16040927463) (lf 9002677715489687502856) (lf 16040927463) (lf 16040927463))) (node (node (lf 7527046280383705464964) (lf 3162479) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12282388627) (lf 7527046286976412385308) (lf 12282388627) (lf 12282388627)) (node (lf 64327672045637) (lf 1130533257969762312) (lf 64327672045637) (lf 64327672045637)) (node (lf 140203907735787) (lf 9076473701182937939980) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 810733704834072708) (lf 918841536836894748) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1564861) (lf 123155906297886) (lf 1564861) (lf 1564861)) (node (lf 119311374647496) (lf 1098963531162615828) (lf 119311374647496) (lf 119311374647496)) (node (lf 1135041812513980628) (lf 6789077440436839301140) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10671546511) (lf 1144013272338382900) (lf 10671546511) (lf 10671546511)) (node (lf 97926090784102505085681668) (lf 117659421818926) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 17114587295) (lf 127553751547974) (lf 17114587295) (lf 17114587295)) (node (lf 3514795) (lf 1062931982679932950) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208351879) (lf 3260743) (lf 8707908145663846449220) (lf 11208351879)) (node (lf 7315234853) (lf 7527046280379342618640) (lf 7315234853) (lf 7315234853)) (node (lf 130305886871749) (lf 9372026965513663807564) (lf 130305886871749) (lf 130305886871749)) (node (lf 15638257865) (lf 828737102924939272) (lf 15638257865) (lf 15638257865))) (node (node (lf 10671480971) (lf 3506557) (lf 10671480971) (lf 10671480971)) (node (lf 134702591025331) (lf 7527172387765978988572) (lf 134702591025331) (lf 134702591025331)) (node (lf 134704738771093) (lf 828747552983023628) (lf 134704738771093) (lf 134704738771093)) (node (lf 9372026984762366017710) (lf 882782497476739084) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 118208171532423) (lf 10940039198) (lf 118208171532423) (lf 118208171532423)) (node (lf 4094074925) (lf 9371756731943835041836) (lf 4094074925) (lf 4094074925)) (node (lf 1810587) (lf 1107970730551590934) (lf 1810587) (lf 1810587)) (node (lf 1144050111280365782) (lf 828743700665794580) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 123155906789520) (lf 1144024269602144328) (lf 123155906789520) (lf 123155906789520)) (node (lf 8412670170696942895236) (lf 8265060178308352278580) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 106994141370981130044981282) (lf 138004682096720) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3358995) (lf 8560118002699601379364) (lf 3358995) (lf 3358995))))) (node (node (node (node (lf 1335431) (lf 3227941) (lf 9076861023945032040484) (lf 1335431)) (node (lf 125906229502117) (lf 1144031961552699459) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933703852101) (lf 9372080995515052818484) (lf 48933703852101) (lf 48933703852101)) (node (lf 7047258149) (lf 5239505895649074839560) (lf 7047258149) (lf 7047258149))) (node (node (lf 11476787339) (lf 3490133) (lf 1044953867785797712) (lf 11476787339)) (node (lf 4228243471) (lf 8855355968876922372112) (lf 4228243471) (lf 4228243471)) (node (lf 53331750395977) (lf 9372081019704308629600) (lf 53331750395977) (lf 53331750395977)) (node (lf 110016824881924623630630956) (lf 1098953083654373384) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 9731956873) (lf 900799095143686160) (lf 9731956873) (lf 9731956873)) (node (lf 93696104730989123407855654) (lf 9372026939125384740892) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038389123694614) (lf 738675560569667598) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16175186156) (lf 6051207674188580175886) (lf 16175186156) (lf 16175186156))) (node (node (lf 1261056275651919880) (lf 1135014320024813612) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 4228243487) (lf 9371954890327439704108) (lf 4228243487) (lf 4228243487)) (node (lf 6241755165) (lf 137999850012710) (lf 6241755165) (lf 6241755165)) (node (lf 1139548161054572732) (lf 1098959680724140052) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 2483200005) (lf 3244337) (lf 7969876246530466807864) (lf 2483200005)) (node (lf 11208532105) (lf 1144046255204073539) (lf 11208532105) (lf 11208532105)) (node (lf 127557845983428) (lf 9298167919530025418806) (lf 127557845983428) (lf 127557845983428)) (node (lf 15369543845) (lf 7231763262812585050120) (lf 15369543845) (lf 15369543845))) (node (node (lf 112709673787531) (lf 3162467) (lf 9076897092324469669996) (lf 112709673787531)) (node (lf 7583670289) (lf 138548129792016) (lf 7583670289) (lf 7583670289)) (node (lf 5839167571) (lf 828747552714588168) (lf 5839167571) (lf 5839167571)) (node (lf 139104127590573) (lf 6124985642184786214924) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 46731190509587) (lf 1135014318145765392) (lf 46731190509587) (lf 46731190509587)) (node (lf 1515577) (lf 100066161770526) (lf 1515577) (lf 1515577)) (node (lf 5973401685) (lf 1130494775867523092) (lf 5973401685) (lf 5973401685)) (node (lf 68727329300533) (lf 882783597659455502) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10478164998020038606868) (lf 1135014320159031342) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 565315) (lf 8265042160611307880494) (lf 565315) (lf 565315)) (node (lf 6510338079) (lf 107762542051396) (lf 6510338079) (lf 6510338079)) (node (lf 1729451534465237088) (lf 7969822184643240591382) (lf 1729451534465237088) (lf 1729451534465237088)))) (node (node (node (lf 2617319431) (lf 3506491) (lf 1098986069003124804) (lf 2617319431)) (node (lf 3154468875) (lf 8855139796094808195088) (lf 3154468875) (lf 3154468875)) (node (lf 44535388921869) (lf 138551887888456) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040911015) (lf 7231799291609604079624) (lf 16040911015) (lf 16040911015))) (node (node (lf 1171471) (lf 3195253) (lf 1171471) (lf 1171471)) (node (lf 1482805) (lf 6641611578635998052380) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632852) (lf 1130537656016338952) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16175194343) (lf 738667309400621068) (lf 16175194343) (lf 16175194343))) (node (node (lf 954862087519248516) (lf 1080949679992627228) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 2056381) (lf 138549069316126) (lf 2056381) (lf 2056381)) (node (lf 761939) (lf 85222218055702) (lf 761939) (lf 761939)) (node (lf 1135041811574325428) (lf 8559964871516177481748) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 14966579343) (lf 1144014371850010678) (lf 14966579343) (lf 14966579343)) (node (lf 117111747322053) (lf 9371954891426951331886) (lf 117111747322053) (lf 117111747322053)) (node (lf 12986944728738600517712) (lf 130852286480454) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3293449) (lf 9076843001849941131286) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4899020807) (lf 3408201) (lf 9076861041537218084932) (lf 4899020807)) (node (lf 95119232770189) (lf 9297933711458680799248) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886822541) (lf 8855401042256591503444) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175145161) (lf 882780299124572168) (lf 16175145161) (lf 16175145161))) (node (node (lf 11745353871) (lf 3408255) (lf 11745353871) (lf 11745353871)) (node (lf 134702591025301) (lf 7896125283639350624284) (lf 134702591025301) (lf 134702591025301)) (node (lf 8117540287063797563540) (lf 137998105100300) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129856913489) (lf 76971183226892) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 963857191810515078) (lf 1135014319085289502) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8389107741) (lf 8265042159511796252716) (lf 8389107741) (lf 8389107741)) (node (lf 1826971) (lf 90170355925028) (lf 1826971) (lf 1826971)) (node (lf 1144050110474928310) (lf 882786895523250196) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1351843) (lf 13691543628) (lf 1351843) (lf 1351843)) (node (lf 12027736550504451858498) (lf 8265096207105371308084) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1876163) (lf 1044953871208480856) (lf 1876163) (lf 1876163)) (node (lf 3424537) (lf 8560172045895129923620) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 548869) (lf 3473693) (lf 1098968476817080356) (lf 548869)) (node (lf 10773132750418740527108) (lf 1144026463994478659) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1646665) (lf 8265105214304626065460) (lf 1646665) (lf 1646665)) (node (lf 1892515) (lf 1099005862830047336) (lf 1892515) (lf 1892515))) (node (node (lf 13490004103) (lf 3457357) (lf 134148203872326) (lf 13490004103)) (node (lf 846771849111306380) (lf 7822230214356251344912) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1062970472097464460) (lf 139652204838996) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 15906726059) (lf 9076680864566774104072) (lf 15906726059) (lf 15906726059))) (node (node (lf 44531361898509) (lf 702640711203520528) (lf 44531361898509) (lf 44531361898509)) (node (lf 9002857885867424759956) (lf 8855392004271011168284) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1761367) (lf 1044920335097200652) (lf 1761367) (lf 1761367)) (node (lf 7584194665) (lf 1044912086343876620) (lf 7584194665) (lf 7584194665))) (node (node (lf 1543675913) (lf 900814488306475052) (lf 1543675913) (lf 1543675913)) (node (lf 2072765) (lf 8265060173910305767468) (lf 2072765) (lf 2072765)) (node (lf 1663131) (lf 1044925283906158628) (lf 1663131) (lf 1663131)) (node (lf 2072827) (lf 8781532965983954173972) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1335443) (lf 3211559) (lf 91264834388006) (lf 1335443)) (node (lf 10847144912192639614982) (lf 15033172035) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729259970569) (lf 8265060179407863906358) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564517) (lf 6789032397843495747592) (lf 7852564517) (lf 7852564517))) (node (node (lf 42332338626571) (lf 3473751) (lf 1062977062656868432) (lf 42332338626571)) (node (lf 96218744414351) (lf 116557896908816) (lf 96218744414351) (lf 96218744414351)) (node (lf 62127843418129) (lf 137999849668635) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507057873069) (lf 8707908112678497615880) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 82814444134824463330082835) (lf 954842291477438480) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 135802505339063) (lf 7822194193255813709854) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804250415255) (lf 137998239318030) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577896691) (lf 6789140487533087719438) (lf 16577896691) (lf 16577896691))) (node (node (lf 253979) (lf 819750800632234030) (lf 253979) (lf 253979)) (node (lf 1564831) (lf 139649520484396) (lf 1564831) (lf 1564831)) (node (lf 15101304989) (lf 1071947981182058534) (lf 15101304989) (lf 15101304989)) (node (lf 140204310388927) (lf 9076843000750429503508) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 11074084997) (lf 3506485) (lf 1107986671322316856) (lf 11074084997)) (node (lf 12416491657) (lf 17046986878) (lf 12416491657) (lf 12416491657)) (node (lf 1044953874296242312) (lf 9372080996614564446262) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7047274567) (lf 6789068426640514777096) (lf 7047274567) (lf 7047274567))) (node (node (lf 112710479126669) (lf 3228009) (lf 112710479126669) (lf 112710479126669)) (node (lf 167133283975184) (lf 7526983236581629083676) (lf 167133283975184) (lf 167133283975184)) (node (lf 14430134419) (lf 85221278613512) (lf 14430134419) (lf 14430134419)) (node (lf 8855504637150434525356) (lf 8707529812508821061644) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 46732801187861) (lf 878296495806578716) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515703) (lf 112160789856286) (lf 1515703) (lf 1515703)) (node (lf 6510288969) (lf 85222083919892) (lf 6510288969) (lf 6510288969)) (node (lf 139104664576213) (lf 1044913185855504398) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 121506572181645) (lf 1008913530995081268) (lf 121506572181645) (lf 121506572181645)) (node (lf 1663171) (lf 8265060175009817395246) (lf 1663171) (lf 1663171)) (node (lf 1843423) (lf 1062957274601717828) (lf 1843423) (lf 1843423)) (node (lf 3195139) (lf 8707745990788493377558) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617434119) (lf 3195205) (lf 1071964470836330564) (lf 2617434119)) (node (lf 11745452171) (lf 7526983229984559317008) (lf 11745452171) (lf 11745452171)) (node (lf 59928551661581) (lf 116561923440716) (lf 59928551661581) (lf 59928551661581)) (node (lf 1621357445551800420) (lf 8707538817509052563464) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 9961448981879765196806) (lf 3449251) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 64325255864341) (lf 7527082315773431414812) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704738771155) (lf 666609718919331852) (lf 134704738771155) (lf 134704738771155)) (node (lf 17114718443) (lf 9002749775282748817420) (lf 17114718443) (lf 17114718443))) (node (node (lf 3691241495) (lf 1134992876326379548) (lf 3691241495) (lf 3691241495)) (node (lf 1466539) (lf 7379508371979579588652) (lf 1466539) (lf 1466539)) (node (lf 680011) (lf 1044920335768289302) (lf 680011) (lf 680011)) (node (lf 140204310421719) (lf 738671707447132180) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1302673) (lf 963880277192015907) (lf 1302673) (lf 1302673)) (node (lf 125907571875973) (lf 8264961099116549947444) (lf 125907571875973) (lf 125907571875973)) (node (lf 827459) (lf 138005219033158) (lf 827459) (lf 827459)) (node (lf 3244301) (lf 747687703466000420) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1106053) (lf 3408159) (lf 1071946878650286116) (lf 1106053)) (node (lf 12148121765) (lf 1135023662652096579) (lf 12148121765) (lf 12148121765)) (node (lf 40136939708425) (lf 9298167918430513791028) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990851) (lf 1099008061853302892) (lf 1990851) (lf 1990851))) (node (node (lf 900799099506311300) (lf 3211601) (lf 1098997064119550022) (lf 900799099506311300)) (node (lf 8707709974640019669132) (lf 7527172381168909221904) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040845455) (lf 138552827412566) (lf 16040845455) (lf 16040845455)) (node (lf 1941613) (lf 1062924286098456584) (lf 1941613) (lf 1941613))) (node (node (lf 1140957193) (lf 774698305241579536) (lf 1140957193) (lf 1140957193)) (node (lf 1499191) (lf 8855401011470265925660) (lf 1499191) (lf 1499191)) (node (lf 47834326425623) (lf 1071941932861472780) (lf 47834326425623) (lf 47834326425623)) (node (lf 7584161873) (lf 8707836057283482812428) (lf 7584161873) (lf 7584161873))) (node (node (lf 5972877321) (lf 918841537910636588) (lf 5972877321) (lf 5972877321)) (node (lf 12684992669) (lf 116559775957036) (lf 12684992669) (lf 12684992669)) (node (lf 6510321741) (lf 1071946881670430756) (lf 6510321741) (lf 6510321741)) (node (lf 2072701) (lf 972858889278636052) (lf 2072701) (lf 2072701)))) (node (node (node (lf 872488965) (lf 3326247) (lf 1062940778772955174) (lf 872488965)) (node (lf 15503581351) (lf 16107462768) (lf 15503581351) (lf 15503581351)) (node (lf 57730333745161) (lf 8855392018564662329398) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638241477) (lf 7969624018563054534664) (lf 15638241477) (lf 15638241477))) (node (node (lf 42333143965709) (lf 3473755) (lf 1071986461069115472) (lf 42333143965709)) (node (lf 1071961176664260774) (lf 117657408552976) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 62128917192721) (lf 698139315229851656) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104396091621) (lf 9076861008551869251592) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 12013723795) (lf 1080971122617221136) (lf 12013723795) (lf 12013723795)) (node (lf 135801968418967) (lf 7895990176750040891422) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076798002144061571222) (lf 1071941932995690510) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880243) (lf 7969732108252646506510) (lf 16577880243) (lf 16577880243))) (node (node (lf 1302683) (lf 1080959579020197934) (lf 1302683) (lf 1302683)) (node (lf 17114325175) (lf 9371756733043346669614) (lf 17114325175) (lf 17114325175)) (node (lf 16980353229) (lf 1130538757541249062) (lf 16980353229) (lf 16980353229)) (node (lf 1148555359906676926) (lf 738672806958759958) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 13221601413) (lf 3506487) (lf 1107986671322398776) (lf 13221601413)) (node (lf 101166211170440) (lf 1144052856904466556) (lf 101166211170440) (lf 101166211170440)) (node (lf 1679563) (lf 117661166649416) (lf 1679563) (lf 1679563)) (node (lf 7986798663) (lf 7969660047360073564168) (lf 7986798663) (lf 7986798663))) (node (node (lf 112711552966797) (lf 3506539) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282405043) (lf 6420241642551826022428) (lf 12282405043) (lf 12282405043)) (node (lf 64327135158341) (lf 1044920334828765192) (lf 64327135158341) (lf 64327135158341)) (node (lf 1957999) (lf 675616914617319436) (lf 1957999) (lf 1957999))) (node (node (lf 117108525670533) (lf 900805692213452828) (lf 117108525670533) (lf 117108525670533)) (node (lf 1007679) (lf 8855401012569777553438) (lf 1007679) (lf 1007679)) (node (lf 123709622493385) (lf 1130531059751780372) (lf 123709622493385) (lf 123709622493385)) (node (lf 139104664461493) (lf 1107963581578215438) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10551960965571011592206) (lf 12080144436) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 55530505183301) (lf 116559910174766) (lf 55530505183301) (lf 55530505183301)) (node (lf 14967038111) (lf 10402529350) (lf 14967038111) (lf 14967038111)) (node (lf 3326211) (lf 1107967979624644630) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10134560903) (lf 3162439) (lf 8707836088069808390212) (lf 10134560903)) (node (lf 3020251173) (lf 9371657637358869921808) (lf 3020251173) (lf 3020251173)) (node (lf 100344827939109294114947084) (lf 9298167931624653324364) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1621357445551784008) (lf 747672309632122888) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 9731956871) (lf 3391869) (lf 9731956871) (lf 9731956871)) (node (lf 93091568025198314593337364) (lf 9371756723147742019612) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510599237781) (lf 1130493675819008012) (lf 121510599237781) (lf 121510599237781)) (node (lf 140203773452463) (lf 828739302619283468) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 47832447049751) (lf 900806791725080606) (lf 47832447049751) (lf 47832447049751)) (node (lf 2056363) (lf 8855247897879028072492) (lf 2056363) (lf 2056363)) (node (lf 1810643) (lf 1130534358420930582) (lf 1810643) (lf 1810643)) (node (lf 140204310323383) (lf 9002749779680795328532) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 15100780689) (lf 13423370312) (lf 15100780689) (lf 15100780689)) (node (lf 8412670172896167502018) (lf 8265042163909842763828) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 843843) (lf 138004279394384) (lf 843843) (lf 843843)) (node (lf 3244303) (lf 828752496087728164) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1597573) (lf 3522847) (lf 8707836070477622345764) (lf 1597573)) (node (lf 15369412773) (lf 14362001475) (lf 15369412773) (lf 15369412773)) (node (lf 57730333745223) (lf 9372026952319524274228) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315726437) (lf 1130537662861443182) (lf 7315726437) (lf 7315726437))) (node (node (lf 9597722763) (lf 3391829) (lf 1108013059601662022) (lf 9597722763)) (node (lf 3154468879) (lf 109960827043856) (lf 3154468879) (lf 3154468879)) (node (lf 130856783528078) (lf 9298240000213807661152) (lf 130856783528078) (lf 130856783528078)) (node (lf 68727060930605) (lf 1044909887320621064) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10035389073414974177288) (lf 810727102260609040) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 65424633258023) (lf 9371954881531346681884) (lf 65424633258023) (lf 65424633258023)) (node (lf 103367511432038939215151174) (lf 1107970729880502284) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507192107241) (lf 6051198666989325418510) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5973155861) (lf 11544059948) (lf 5973155861) (lf 5973155861)) (node (lf 4228309039) (lf 8855446056262632734764) (lf 4228309039) (lf 4228309039)) (node (lf 8389369941) (lf 91269867552806) (lf 8389369941) (lf 8389369941)) (node (lf 114852565098911132447113276) (lf 972858889278717972) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1409392645) (lf 3457327) (lf 9076861025044543668262) (lf 1409392645)) (node (lf 127005875364007) (lf 1135039055815114819) (lf 127005875364007) (lf 127005875364007)) (node (lf 119310502109321) (lf 117659958689846) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906676901) (lf 5460875831733246869512) (lf 15906676901) (lf 15906676901))) (node (node (lf 81000833945388945089052676) (lf 3408225) (lf 9076861052532334362712) (lf 81000833945388945089052676)) (node (lf 3154485265) (lf 131951059927056) (lf 3154485265) (lf 3154485265)) (node (lf 12396716473473078722576) (lf 738675560167014408) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 139104396091565) (lf 639588118269378572) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1220629) (lf 1134986279256350736) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 7527091324072197799966) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777753) (lf 675621316220600340) (lf 1777753) (lf 1777753)) (node (lf 68727329415253) (lf 9076536752677232869390) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 33537050976269) (lf 13087653934) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564857) (lf 8855256906177794457646) (lf 1564857) (lf 1564857)) (node (lf 1826911) (lf 1071957876786708536) (lf 1826911) (lf 1826911)) (node (lf 8523751521) (lf 747680006213517334) (lf 8523751521) (lf 8523751521)))) (node (node (node (lf 1105927) (lf 3391803) (lf 972885277557702724) (lf 1105927)) (node (lf 127555698196616) (lf 7379400270195359711248) (lf 127555698196616) (lf 127555698196616)) (node (lf 1663115) (lf 131954818023496) (lf 1663115) (lf 1663115)) (node (lf 16577798375) (lf 9076464691784659927048) (lf 16577798375) (lf 16577798375))) (node (node (lf 7527046286980976582794) (lf 3285391) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16308953267) (lf 7895981168451274506268) (lf 16308953267) (lf 16308953267)) (node (lf 64327135043605) (lf 1071941932593037320) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175194347) (lf 6125057699778824273932) (lf 16175194347) (lf 16175194347))) (node (node (lf 954848892909928580) (lf 954852741669879836) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1548467) (lf 9298167906335885885470) (lf 1548467) (lf 1548467)) (node (lf 123159866687688) (lf 1130538756333289492) (lf 123159866687688) (lf 123159866687688)) (node (lf 1135041812513980596) (lf 675621312663830548) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12819095703) (lf 12215148598) (lf 12819095703) (lf 12819095703)) (node (lf 97926681079912863791333380) (lf 9371909855430677545006) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1843297) (lf 138004279394374) (lf 1843297) (lf 1843297)) (node (lf 3178761) (lf 1107967979624726550) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208417415) (lf 3293511) (lf 9003056050843736145988) (lf 11208417415)) (node (lf 7315234829) (lf 8264916043329066860560) (lf 7315234829) (lf 7315234829)) (node (lf 112713566560397) (lf 138552156323916) (lf 112713566560397) (lf 112713566560397)) (node (lf 132506789388489) (lf 828737103596027912) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11745222795) (lf 3539325) (lf 11745222795) (lf 11745222795)) (node (lf 134702322573461) (lf 8855337961075482624028) (lf 134702322573461) (lf 134702322573461)) (node (lf 121510330671253) (lf 882790748511567884) (lf 121510330671253) (lf 121510330671253)) (node (lf 1974385) (lf 882782498147827724) (lf 1974385) (lf 1974385))) (node (node (lf 118209782210711) (lf 10603749406) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094074909) (lf 100067101294636) (lf 4094074909) (lf 4094074909)) (node (lf 1827027) (lf 1130538756467507222) (lf 1827027) (lf 1827027)) (node (lf 1144050111280365750) (lf 7969822183543728963604) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 303139) (lf 954875276826345539) (lf 303139) (lf 303139)) (node (lf 8412670172895966150788) (lf 8855355988668131672116) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892581) (lf 134150821412944) (lf 1892581) (lf 1892581)) (node (lf 3391763) (lf 882795691616272420) (lf 3391763) (lf 3391763))))) (node (node (node (node (lf 1597575) (lf 3260709) (lf 9002839861568947552294) (lf 1597575)) (node (lf 8412526040113556504708) (lf 1080987066810892384) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874309) (lf 8855337975369133785142) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852630117) (lf 5460866824533992112136) (lf 7852630117) (lf 7852630117))) (node (node (lf 13624270987) (lf 3539285) (lf 1062968266563715152) (lf 13624270987)) (node (lf 7449468943) (lf 112159850332176) (lf 7449468943) (lf 7449468943)) (node (lf 62127843418185) (lf 138554572243056) (lf 62127843418185) (lf 62127843418185)) (node (lf 110016382146554406048989228) (lf 1107960283043332104) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 9731940489) (lf 900827137522073616) (lf 9731940489) (lf 9731940489)) (node (lf 93696104730989123407855638) (lf 138548935098396) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415315) (lf 738668412469018638) (lf 135804250415315) (lf 135804250415315)) (node (lf 16175186152) (lf 6789077437138304417806) (lf 16175186152) (lf 16175186152))) (node (node (lf 1261056277933637652) (lf 1144008874291871788) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 8523341871) (lf 131952938975276) (lf 8523341871) (lf 8523341871)) (node (lf 8389369885) (lf 972868789379727398) (lf 8389369885) (lf 8389369885)) (node (lf 1139548160517701820) (lf 1107966880113098772) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 4630683653) (lf 3309873) (lf 8707746009480191049784) (lf 4630683653)) (node (lf 15637733541) (lf 1144046259834699888) (lf 15637733541) (lf 15637733541)) (node (lf 118760746287240) (lf 9371954895824997842998) (lf 118760746287240) (lf 118760746287240)) (node (lf 9003074085041038983332) (lf 639585918575034376) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 95118293049483) (lf 3195235) (lf 95118293049483) (lf 95118293049483)) (node (lf 167128854790160) (lf 139647641436176) (lf 167128854790160) (lf 167128854790160)) (node (lf 14430150867) (lf 882790748243132424) (lf 14430150867) (lf 14430150867)) (node (lf 130307497500845) (lf 7231790286609372577804) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 3557007381) (lf 1144003925214478352) (lf 3557007381) (lf 3557007381)) (node (lf 3825655861) (lf 109961766567966) (lf 3825655861) (lf 3825655861)) (node (lf 6510288983) (lf 882790749048438804) (lf 6510288983) (lf 6510288983)) (node (lf 68727329169461) (lf 78070694854670) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10478164998020038606860) (lf 1144009973803499566) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 581699) (lf 8855337970971087274030) (lf 581699) (lf 581699)) (node (lf 8523604055) (lf 138001863278660) (lf 8523604055) (lf 8523604055)) (node (lf 211114689167456) (lf 882787995034877974) (lf 211114689167456) (lf 211114689167456)))) (node (node (node (lf 4764803079) (lf 3277117) (lf 1107993268392083524) (lf 4764803079)) (node (lf 7181033515) (lf 85771570872336) (lf 7181033515) (lf 7181033515)) (node (lf 42336231399437) (lf 139651399532616) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577781927) (lf 675614715594063880) (lf 16577781927) (lf 16577781927))) (node (node (lf 25840603766799) (lf 3277173) (lf 25840603766799) (lf 25840603766799)) (node (lf 31339638579221) (lf 6715398554930970476572) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762974708232082422267924) (lf 1107970729612066824) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132507192058031) (lf 738667310071709708) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1237015) (lf 10940022812) (lf 1237015) (lf 1237015)) (node (lf 1564851) (lf 139648580960286) (lf 1564851) (lf 1564851)) (node (lf 761931) (lf 137998776188950) (lf 761931) (lf 761931)) (node (lf 2023543) (lf 9002686729286012026900) (lf 2023543) (lf 2023543))) (node (node (lf 8191210140077751713934) (lf 918844280247222307) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 125907840344261) (lf 131953073193006) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101321433) (lf 138004682096710) (lf 15101321433) (lf 15101321433)) (node (lf 3326217) (lf 9076861016248450646038) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4899086345) (lf 3457353) (lf 118753162035270) (lf 4899086345)) (node (lf 130303739125925) (lf 7379481334988652527632) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306960629901) (lf 117661971955796) (lf 130306960629901) (lf 130306960629901)) (node (lf 1080992019110461640) (lf 7969876220142187741192) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 6420178585566483398790) (lf 3506559) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 134702859460757) (lf 8265060165114212745244) (lf 134702859460757) (lf 134702859460757)) (node (lf 9003002018649834406036) (lf 85221547048972) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7584211049) (lf 972854491232124940) (lf 7584211049) (lf 7584211049))) (node (node (lf 963870386419851410) (lf 1144001175226966046) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 11658900734476825231388) (lf 8855337969871575646252) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 1728715) (lf 137999715713060) (lf 1728715) (lf 1728715)) (node (lf 2056315) (lf 882786896194338836) (lf 2056315) (lf 2056315))) (node (node (lf 1368227) (lf 13690830915) (lf 1368227) (lf 1368227)) (node (lf 12027664485213765386246) (lf 8855392017465150701620) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1876131) (lf 1062968269717995608) (lf 1876131) (lf 1876131)) (node (lf 3490073) (lf 90165322760228) (lf 3490073) (lf 3490073)))))))
set_option maxRecDepth 524288 in
private def p36146 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x55a916d129202148ae87d8870a453404426b8f68a44f1de43bd865b08e54896459882ca447182437a45258a4a14842c45221800a19aa90fc66b000f1004002d17f1185000e03b8fe71ffe194c0398f2d000600040028007053247e411281cb105e218443c84030a0e14240bf832d202514a60188f69025200d47fc84352012000c29481991fe2090c1968fe702f6072c0ea91f91e5914a60188f69025200d47fc9209005a360c6c081010386055c27584f707ba034c04d85890a52481290ec29b0449486e304875489a30ef431284d107b148663ef921790c221e420043ff877e0ffa299c7770dd2184a153c10102123cb48db82a723ba11f41c182888a6314c42bb8532a42b1c9c31c8612a42718e4278918aa19b0f14866521180b600d41eb808108b2061c0808109021e3da4796920d1dbd483e025920d838646da905c3190619233643088cd0ccd4826019802f1dbd481e3278515080548160ec91d2a27719143b287b30cda44ec1a0520391661f72900c04302321df28ffc061012600328bac1f722e947f63aa82d30d990c360fc830ca3f706040bf801301e2023a8fcc1f90532089407091f7905247d647287eea3e7004c007817aa3e3003c0be430d8c92019c1134309861a0d5c18451ef8b9614aa8f6c5d10dc21ea2883c3b3220d060e2b9856d075e1eb20bfc183003605fa8f5c44f09251d7609481548eb31cfc58446cd8eba17ec3ac46c98d9a17e4364483391b220ca8f4c4990922027c07f51e78c8e19aa8f2c86f2355478e31e821ea3c30ccc1968250a3bf13ac2c451dd812e03428edc7270ead0c9e39386390ead0c96193832506e147660588f08a3af0eac19a51d58c2200aa8e9c12902f947462fb85f90de9473e43088cca1df18d487751cd91d221bc20042798c8e1924813420983ee00e413c8208a39704a40ad51c98e42471e34186caa38b025c07f477d812e03523bcc7790c061df28e1c1ff2383197c11c51bf874a442a8dec3c50b42168c1fb484d91ce21328ddc2890522098c06951b9865a14b28dbc09701a546d60d981ad01a546ce2608732a36323ac46e51af8402098c015519180be46428d6c315044d46ae3298401877e10028d4c3bf00d6100a46fc627041a1d1440fc81f11ae237a8d3c05302ad46960ff865d0c25468e45e87d6a343171c249519f80da45c28cec4e52315206e040881b233723ac3ec519991ca20f28cbc669044a22f446148939166224a8cac8e91071464e8bf888ca3230efc200808110de23a43eb518f84c20ab2479c8f31133239c44c518d81fe124a8c5c3c5086e01241fa5189886a19fa8c3c1f721ee08328c2c3bd07ad460e1df83fca30320648bfc8e910dd45f62ba8587090545ee0fb8208a2f301bc04747298f161ca28bbc3bd0c36107c1eb47298e5216228bac2e30c3a00f410551738c36108c335517184c2027407f516f8ea21e728b6c12902ad036e2ea83b50f5d035e06b801101b545ae2d483dd090545a63c485cd0ee21eb28b3c1a70732059c0e851658e9a1d1c309479f8f120ea42e487ad0cb60e1c2d2879f0d060572239c5c922c511b6236855f08e5458e3c483a90f5d146e28d91618fa620428afcc9522bb1ecc64d515b8b5e1e7a0aec7870f3a1e7c39386330c2505660ac801302b9456602983f0a2af00343e4c7c90f8d455645c87fd91ce1ff28a9c62f07dd454637f914f8c8619b28a6c61d0411452e1d787aaa24f0ccc894400b80160004893514985ae0dc28a3c5a9090d45161678336a28307548a080fea287014c0ad5141804205f289fd0c1160202c456d513d825206023d8c7890f6144ee464885391ae214a89cc3c503fa01540155137897e162289ac63508f20fda470c5a90b11235647488d48f9b1f344704d2f9a6234bc2c45133a2562312898c63d00aa0fca897c8b310d544b60ea817b004203fa895c8eb103544a6393877a904704ac1b847d18fa2208a051c1b30145449e30d866b21e20f6256cc0af01622b62892c5a32247113c2414ba18f6e1ed45d05111842200aa406d111101944863c487aea23f1e2411c865d0cbe1ec288ec6f32229446e0ff8238a23304bc0bd5117825205ea88ac44f092d444e07e82b2a22323ec45a510f829e052c015510d86e21cbc3bd510b84c20aca884c33d0775441e3c485d10de61eba882c8690fcf23943f348d391ca234a64bc7270ea92e5e5cb8c970d722e6a5cbc6b50d822e5a881c5a3090544064728902a1ff16941c690fd8f0e1e7a87dc8eb10cd43e645a88a191f62282452c803116d1f4e3e988a4a1ef21ac4598820a1eb0e0c86d50f3908a239c40247ab8f121eaa878c86711d62312877c6830d8943b642288e711e543ae13082aea1d3195c33f50e784c21afc1098288a1cb18b43ab86030cfd438e2fb8776a1c31f5447a50df8cb61dda86ec20104060dc286dc261051943663c383910d821e82401c8f11005435e1078389050d210e4788842a1ab0f1c1e485889237247c48d802aa1a712f428d50d184c20e241b850cf834a167c0de50cd8c720fd2865c819117b23a441247c58f8a22f42fa483791b220da41ac8fb10694326094802aa18f12fc27f48ef91e223ba862c8fb1019205645d881491f323ec47c50c387120a223eac7d510111fc640188f10fe143068608b8b015e29ea860c0ad016a2a7a85fc4550921) (ReplayFast.packedGroup 6 0x404a944c65300d60efc1899257105e047c08e88611dbe3cb443c809323f205a4201528781ca47d44395225a44a08a2942c57f0af214aa941d281023a3cb2940c65300d607e41df8299012608948fc8827105e072c47588610f8e21e4201850723a605f47b48123006e003293fd1d707560d9c156525190ce23ac0359250a32b4654412527d86b20ab20eec043023e023a0ecd00b03ba07622f4c5e90bca49de1898226a4530f14027922883bb07747ff525589e613d492a8ff8854f18546c18d8124f907760878edf03ba40240cc8195031e3fc47b48fb10096070c1a4875c83bb043c76f81091e5a077430a81011b06360493b8ff104863f9c153901324fb148c7fc862520221c9c93c8f69030e3ec40ea927b8a4e0cb40bf527985fa13d43ad5277831a064c7d88f6903aa012c0e1812922da05f42a481f4a35b07e48d652758386034a92ec72f0eed48fe283877883bb07747ff52118d721c720eec1dd24223f9a91ec3bf0632481c92b923ba44a21da908d211054e404a906c30f2476495a153c1f90c9e017c08081091e5a49d443b88b3105a495c112830f06320a4c8968fb083bb484480981ff00be04046c18d810212043c7968edf012e49d443888eb10ce48f4016803500623fe47b483c5241a070c015847b08ee04b42c481dd054e471291ec3bf247a48fc92e52758c9e1002908d2111ffd48a623e83f2a42349d47f39211245149d692e81091e5a496c0c68fb10666149c938527388f611dc2c4527183aa05fa914d009020204240878f2d24523b7a937c5cb0b1149b62938180a423493432983bf00ba07e40808109021e48447968edf1fe249b492b822506260a4c7d881d523894986459830f24c149b641388eb10ce48fe0c681931f623da4094804b0386493c0ab52298ca601740fc92290526089491dd23f105d48a68e281d5247548460878edf02123cb4329805d03f2195c0808d831b0249342918ff924d20f5c1128293235621bc47487d724210f5e0878edf077e209c41788eb10c2219c43c83d707b2100c22c8507241a44a4914526b89ae4042908c3bf00ba44b47d891ab030e21c47b488eb0096219c9085269877e0174187832d24ae3ec4413882511d623a443387d72422061c0258f688a470f143178435009e0fcc1fa847b08ee13942c4852324bf177c2ab5259a4b23fc290bc64b0801483602581010212483479642398386012c06941d9a016076411c483fa42e20ba18ac05d062a089c41288e90fae20fc04052558c4a404291cc05f246914a6395837083b317947ff85290cb2195c7f3925503b114a67ff852924be076491e8fe68bcf17948c845299ffe179c92f9009247214a47fc5209844a20944748839058914a61e2805f0c2a17949348081031e00b49048fb108fa14a41f952698bca486291cc05f006a189404092392021497e2f292548bcf40343108ff9078a187c80886151b023ffc2f386030cb2195c7f381d9086a13c492583f522a61d543ad8f69009e16bc1c681c915f2050462645e780be40343108ff90c3e40442f385e524d2402492f87df10c221e491a901324731c9c91c525f810206640c78195005a48247f88fb11ed2070c17e875ca473179c2f287df0fba21844598879105a100c91c85070a16497c7f3526980be493421a84f101021f7c43088790806141c2aa48bf91d622fc2fa486b830e3ec23e6c7cd10d5499627c82fd0eb5494643891aaa35b19448d644eb877a00d41ec423989d6402c11c92511fcd49864169256a4a33ffc329805f0c56498c0168035241249347fc900903b20f1423e83f3031e14a47d8483fa49a496a299c507061e060211cd00b24ba496c805865903fe13ac7ff805f077e18ac92680810fb21f7447588b310ce20fc299830f04720a4c89e91891ff20f5c22c925105260c3c6c192650ef61ddc29183b30f5e1a0c930526784da1b1a932c60924c31b1c13682bea27b1bdc16245339ffe017c92680810fb223ac43383bf24a2493432c81ff0c56360c930823913b6308421a8ff907b214cc80884d71ed2063489e8fb08a671c9c3bd87770a66148c1d987aea4970f1492552638ca6464290dd21b0d8544f6293913ca4c30ccc92c525f8ef60ccc7d8525d84863fc292dc19920114906401880ea337466c43344eba01a402c7ff84eb2482402a92cc18d1f61492e029924aa4af07e43298226a48349349209251a026193c8c8524f899a13cc1ec8ff8a48349047f3805f249a02043ee88b3107e49447d8924f065606347f85255a49a4642929c8f1116e1772927c65903fe493a928c65903fe0ccc927c23905261c2c162524180be49349208080a49b00b401a80311ed23fe427983c50c5e492e21a83f4a49300c48c8524783aa3cb2922c299044948e61df81f90ca6089c201830f0a0e1dea275d009201a48e491d9009247a3f9c0ec9245065a06540f391171ed107667ff865303f2402402f9013246a21dc43788b311d220b43eb822701020c3c18c8195005a00d49048fb11ed23fe40e18129222e45b40c081d909d614aa922ca970cfa1c2c55b524390ee489411252418fbe48fe4308879235548f61219238a477063c7d85239a01206647f852378386012c8b65235877e193c2848402a4673f9c0fc827905321c1c11288cd919a20ba918c00f003e18e427883f4a45f070c007801b09e6)) (q (ReplayFast.packedGroup 6 0x3fe4317809907e60fd47b485a909ca1f7432086590caa3f9c80781f90536061c1128fb1105201cc4728f2d0fde042407280931dbe11dc43547dd9ffe000c2078ff908324024048801f001e402c317840707ea13941f985a901323da402b8d831b0219fc37b87dd04863f9c32981871f6201cc796829902120f5c41288e910720b0c435847708ea4a0c76f48d191d623423eec0910fba01dc92c4499889e162224ac4950af212628f2c62509ae1d0a291c1cb02f902467ff80032016024429190090832093473551ad91d21faa291d00b049a148a89ec7910d41148e735900b0006103c7fc80991ed2148c32c8fe7030e3ec4320805f03f21954807829b044a20a447287ef0c5e101c8f2804f1dbe043c89e81cb03aa3cb4070c09301c144f600184071cd6103c7fc900b0c5e148c32c8fe70caa403c04c8f69030e3ec48f280130c82017c0fc829b044a20bc43088792525148e80580031cd6103c7fc862f078a101c6c18d810a4644f40878edf009e46b289ece6b0a46402c0018407081e3fe431782431fce194c33f86f700be479489e8f2d0532130a904c459016d44f60098fe70ca60efc0ea91f302fa0c3c283913d24ad47961e28d831b0246b61f983f50b521394227886a91c74654161486b8a4a497c2c44523a016000c2078ff9013221ac7b440919ffe02447f885231fce4024805865300d60efc4718657202614248d6913d905e218443c840491c7148c7f3900900061064735840b1ff2402c31784070ca601ac0fc867f11c63cb414c8225104a23a441c913c91c7000c203900908163fe420c928f1cd5130e0fc9208812302447ff433189e2155204cc62f013102462918fe70ca601ac0fc83bf0006101c80587dd1cd6495419885fd0bfe18bc3158ff9201a130c7968299249a0894413882911d6239443387ef11c647947b48129008a00ac04880e4a497099c15651e58c5e3fe430a91e5007e0f6a471c4672495130e80583310c5640343178ff90bfe17f429187dd1cd649547f38ff10006101c2618129008a0764936802b0202046441380911dbe23ac01d827708ce1f9405c44c3a0160cc431690110c5e185492a85231fce3fc40358003080e3da48f282e70986404c8d68725105e1d0c43088e28987149c2aa85570b42140c261929583aa05f2198c5230fba39ac7f3865300d607e4001840706623cb414c8225105223943f7924d01ca024c92543318a461f747358003080e0cc408e81d8a4db01ac93643318a461f7473592551fce3fc40358003080e402c6c1928f0662404c8d6882f10c221e408e808f00260754329806b25270efc0be87af8a0e1012198c6570a4e19fc2aa85570b420cc4393872d0a050cc63bd8775066217243d7811d0dc64502947c04924d3047404752558a461f747358fe71fe2194c00184071f620c4c0c48f6903b20404949524fa0261454202513da27a4936082924b83ba3b7a922c049011d21562e890d48fbb01ec12745238fba148c80447dd8006402c20c87dc8a47000c80585230c5e3fe420787dd848a39aa291d00b1fe2000c1228e6b081e3fe40c98f69013313cc925408391f621541a940038132402c041824d00050a9e92a918b1ff1000e80580991ffe148c7f386531cd6020c15380731e5a015c08483d7104a23a43eb8081249a000c80443d783f24912153c5231fce015c7d88fff1cd61f7491e90130cae063c804924d030e3da403c865301060efc007801b021e3b7c15381c3245e055c7fc924f24d221941eb88e924ae21bc945c16d08051f767358fb1031e402492685231ffe3f9c02b80810ca60efc3ef87dd10c222cc43c882d080605b492b526b8b8e178a92dc4cd0aa94796317862d24d63fe2291c24301050c560e18ede81073ffc18a8ff100de3ec494580711fce01b4796806f1f623fc41df8057001e006c00c8d831b0210ec0c48f690106496c91e91e5202623a408288651dbe148c0e18ff902ae034c266925508b20f4a92dc083152d0c567f88fff1cd6496c7f88057001e496403b80731fce3cb492683bf03263da418a810323ca3b7c474923710ca493a18ac65303f249341df8081062a1f643ee901311d622cc2938867105a493c92b916d0aa60c3c0f2817ea51b18ac34187170d8d493e92a924ea44b1794200520d8626495a0ecc045011d026604c81d91cd6402c1268fff1fe24a3c7d883bf020209147f381f900d6194c912808f08764a34906840310ee22cc4169257044a0c3c14c9247222d48362838fe700d604a49068180a51b3fc49469008a44b194c03581f90202004400980431dbe041479681d501fe05ec8d58293061e489443b528f80d20efc08082451fce194c1899257105e218443c84030a16402421d928f011d4a4e0fc811f023a3b7c79680930532018c1149291a3ee0392947c04503123da2282c4f50ab11406280856f0a094a360cb8f68a5170644804528987060a1a04cc1d91cd6402c1268098a50709dc80652818ca601ac0fc83bf01260a648ff87cf0f961f1c43088b311d621e441687ed080608a40b780e0a4c30f141fa40999ffe3fc41228fe700d64a0c21d808b011a40240c881971f623da40948931126a00ac04c8edf25023cb40ea91ab222e498443b40999fce025c04c8f2d05322a141d282aca5073fc454b92891f62047c9418edea4db495c8d6830f24da) (q (ReplayFast.packedGroup 6 0x1f9647587e4801b23a40064681919e1a022fac8c10be915ae458856a90b722bc2b54859915615aa42bc8ad0ad50dfe42f837e86a721741a947f790b20d4a3fac85b06a51f8e42b8352824f1fd409347e18fee049a04ac7e101291f0e3f18094801b1f0c00647cb8f9600323e7c7cf00193cb603292169dbf01ac92b4d83883248e24e5c1fd23c5240e3c591b28413188c10448dd8f1247b2437c06b2355219e3c3915a90a30f148ac483d878a44d2412c3c522a504d60d881348e671e2c399426b840209aa3d4c7890f511eb63c487ac839306b40e4421f83fa087a1f8c3c507e10fde1e283f68d1b1e34346479d8f0e1e723cdc7870f351e663c3879885b7080c16d44cb8792132a0efc1af03bd1e863c387a087e70f141f943ef878a0fba3e3c3af22d1036e3c480da87fb0f1489843f58b5e4362184c06500d63c92070c36706c20cda001c3f5080e3ffc1df80030c8e038428383fd10ee22cc465885081c30fd47ff80e100d63f9c0328f2d0fde0c24037808d03aa4504115817e87eb1f1c2e585071ffe03840328f2d0fde0c24037800307ea402494f8809081a4a3c7fc48098c8e0efc91083fc87eb141c3f783091ffe03840328f2d00d63f9c0018647077e14dc20b83fd10ee22cc46591e722e6454430a8ff9201e0f1402482ab07ea47043e4c4bf0a551f1e1848fff01c201ac7f387ef00de019479691fb045604743f783091ffe03840328f2d00de4502148c32d22510a2e145835905211c6e372871a861303847d880691ffd0a9e372871e844f008406841258d061b0a070c0031ffe049480484170c8e0a9c092900901c2000c1138fb11ffe105c0fc8647077e48b2153c8e911862142113c0031ffe0494804841701c2062c0c88227247a3da47f886190c36404c80887dd1ff1049641281251ed104ee31a9228824b202420387ef00063ffc2068ff900920494037808f02020384909901106124a7c0fc8647077e077408e8edf1e5a00dc049829923f208940e5882724f623ac80987c70e4a003409d82a6824b038400181f91ffe191c1df87ef1f62049441e811d023e3cb476f8299006e08948ff87c9104d20f67d8812501c2000c3f78fff101210347fc8049080e4a7c11081f90c8e0efc047806d1e5a0a649198225201a209c31a922911d63b7c3e3803723fd209600187ef1ffe20242068ff900920f14203929f0c8e0efc6c184f30a0e0fd431a900d0e0e199c46188e910de1012404d29f10cd089e0fc8647077e479c46188e9104a21bc94582268613038411080030cc60942153c037078a1f9446e8743099a050490483f081c3038420387ef1fce01c40018fff081a3fe4024808f04823fc4323841720120a9c7b4811d1e5a047c76f8093006e484c80882e706124a7c1df89cb0e22199c46281ed11d62bac3e3813900190a9e3f78049011e04041e2929f000613cc1fa8635201a1c1c33388c711ca047c41e8edf04ee0b1a0a1c80906a622ec42e40e19fce03840a18f691ffe3fc4153900903223ec4094923510ee22cc465929900050a9e7b482a710cf000c9498ffe8fd704a494b43d985ba056a070c7ef1fce0904070414384821fba070c7ef00e23ffc0018ff10312065c7d89009253e050c8e083330a4e0a4c8f0817f23ce3fe40e581d5118610dc79688e903ba49343f580e11dbd050e7f89013032e402494f80031ffe191c1df87ef23ce4a6c46288c3118e175c47588e911ca219c43789030e22100c3e087bf22760514173814320220f6494e529f8fde000c30c861b20224a769098ff8a537000c7ff8647077e1fbc8f388c5118623ac474886710de100c28385530aae133421b8ff9007e0f62417c861105d4a663238850a46b1fbc0388003082e191c1df8403246a141c809929786660602949c647243d0a9e3f780030c2a186c1535283889e121a8cbc1f905361bfc8cb52478d0642fa41fc647107d48b6412886f044e0894201830f0532141c92351e18006198c29391e10cbe48b293bc0070cd149b60028668a45b00fc001861b0c8e0efc33588c511d6219c1ec84d7245949962e9925f889e1242923d24702fd225e4788896a0170efc80551dfa4461dd227bc4f723bd49661de83d8a4ab07e4113524383f2192493b42a383f2485c1519242a4a7191c90c524f820602028e0c07703fe0ccc8e0521d8c8e10028e7c0f70055402e28584029cd707e490e4d8389e615526c0c64907ad2416087808090d7494c44b47ef9ffe000c735841b0c8e1fbc428c7110cd91fbe02f800308361f7e32380068fbb1c9c31c92648f5f0a041b846418f22327a274d0f123cd12663ef91cf0cd111de8e787de862b13a42c4409180a60fd41f984f70931000e23b8e6b0006093480540039ffe024423b8e6b00e23f9c329806f1f62015c1df900b1fe24834417886110f2000c32b924e8007024423b8e6b00e23f9c0378fb11fe23ffc3298057077e4834417886110f2493c04880571ffe11dc735806f1f6201c47f3920d105e218448288790ca6402c001862d0c56404480683150f461c2c3c887ba862b17ec1df87af0ee9000e04884771cd6015c7ff806f1f6201c47f3920d104a23a4428806d1e5a0a641898653001e006c0018407201619fc37b83410986062416e81051ed20c540aa44778122015c007801f1ffe000c203900b1b06360420c840f2012) (ReplayFast.packedGroup 6 0x40260498fb29fd3018414c9009021a47b40498fe92022130a8f6d009021a3eca804c6490ca6400a7f9cfe508263faa7f6c5df23d523ee0c488fa9fd33b8c2098edc9f670a6480448f1800623c47d98f2f08223caa478c24511e13ece0018fb3049a23c27d9c003012204347d980611fe647b42088fe90ca622747f6882d10ee05a420251ed8322400253fcfef1f5e3f94189810d05322a2c93f8a7e9fff01947ff8faca3c718541f951e19f6a477e3238713000b1004002866ca3673eb40318fff1f5d46ae1898fe68137026c069519785aa04d28c4c5e5230945ce01d864703c248ac201486990ba21a2337c8c30cdb19bc2f2866ca2df18d494150cd89f243328b4c2d90269454e2ea81de9fe73fbc2088ff29f673ecc2088fae88a7114c0514d7f9afa35fc2c4511f9f6a104c7d750f18f9620b22f7c463230907ee0328ed71fc63b6404980e30fda47d487d8873036f48948c24091836e0914048808900de004c0c0830f02fa07ec02280430092000c2f78fe71e4a043476c8a8f0ba647aa2f7cf2b1dba041c2f741fb80de06dc04880430092004c001817d03963da4037824503f53da679584091e5107ee08681fb08123f8c3298fec9db721a4184c85d0e2612d2073c06510de21cc8fa829901cd06de0488043009200b400181d7036e3cc47958eb31e52191c0f090fb118a3da20dbc00300de02440248043002605f40e5818103ae02240228309021a174c47591eb00de0c3c0eb8fe700ca2a3c76c8333036e191c200887322fe47d446180e301263b6c7b4c71322753b6676b84631fc50c2676e8107152d0bfe878913a83af075c801841f1fed024603782ff0122000c122824d1fc23c9c7f786530532018c0868225105247d40728093011e047c76c42ff812201bc001808f0202047c17f830904823fd48ac8fee861307ec18491591e610c261848f691ffe454c7f542ff80de023c08f81010122000c88f901303f6104c1848feb05fe3b8a6c0c0631b01456e32482249ed33fc43898feb0ca63fb47b48fe6a283217425b513b8c3619a288fc24120333fd42098feea0273cc42098f2aa0233fc43899019081204ec7fe50078c8e1c4c2009193096d3fb60318299044a47dc0734fe790de48ec76f494d858a465411142ff8532024c329900883f73cac76e80931fca0a6403185ef01ca04a48fa818110520c3c11141e188c645da0ebc41308123ff2048c06f202207ec122808f023e024488f8101092a195486c88eb000617bc2ab83090bae177c0f4849323d605fc0be83c708aa0c3c01385551fce1bdc33c84b707e6184c4468503117a45fc3938edf0802193c7f6409182024364475894d0252474c90281af03ae0784249916d0eba0f1c2c28457005617fc86e809105fe13ea4a6c5ef201a065c43cc3091e5e3ffc7f4482f80ca3ffa288c82f10dd07ee19e806f04a207fc809913b00de000c808808f0202077424a833d04a223ac803914122b206de1df815f1e6236146c4901b1dc63dac032864f012600dc200887310f247d407280e3052e0a740e5817d02461f3c0fd89e70a22074440787e306e606dc0e4894ca2b31c3c8a9c6470cda230c463917f10ba100425a806508b23acc23184651e5245347995007a0063d9c7f88edd006e454425a888f10ba43ec46391771fee484c80386190cdd454622c846308ca3fdc802914d8c6a0fca89dd011067a01bc12881ff20261254001912d2276450619991c10de61de280cc7130e1a406289dd131202a44d60cb8f6aa263191c389866d118645fc200918300ca3cbc2848f36a25b40040cb8f66a23f474c0f48556a1b315dc2bf84928bdf3cac7f28f671dba07e414c8063006e024c07287ed23ea20a41118225061e17bc0c0812322ad404e094920509260f1c22b802aa0234044037808f03e6155a808c06f000623c424a88eb1ff2195431783f3089e023c08f8487201f1c5c33f500d86123c5c7ff8f62a01303948fb822491e323c4800841320293ffe43786531ff70a64417c879105e08927fccff9200210247fd4ff9883a10447fb48eb8ada23aa114d29104513fc638990029fcf19fc2aa855710c618b42d085029f63171c8f54f6983960c3c0bf48fb9ed6104c7b348f18852104480148eb8ae2124a048c3c5012123a6082928091cf018c8fc48e580e647ea46fc1f711bd2366324919691af196c8ef42a38c960a8a467c073225923060399140917707fc88f47eb80ee1faa459c0591b0122c602e83d68bd3019c2f448af878a4852456c06b247922ae1df9206913b01ac906489183ee4532444c78722dd1e7e3cf847290c718bc8c441bd834a06f20e6c1a70399074e0d381d28f2f1e043cb420d83ee0832103c1f7040d082e0fb820a837f06940df41c1834a07020dcc1a5037106ee0d281ba87a70ef41e943d5877a0f521edc3bd07b507460d381d0839f069c0e7422983f208a2111c1f90445100e1df8402844b07e411247a58f061e92202c3bf0809205e43188169017218c40547c391761f0a443c8bb1139218645d88888fff22ec3ff47cf90c21f3a3e5c8b30f9521de45988768fd322cc3f4488391b2221a43fc8d910fd1fce46c87f2908b239c422485791e2215a3f1c8f10fc51f8647887e090bf23c4441485991f62162093c8fb024d025647d8094909323ec424437f91ae0dfa42ec8e51121)))) (q (q (ReplayFast.packedGroup 6 0xb1e32e911a858b0bfc0f0429d89921cbc09a400b89de0c52002c00500163caa13dc4cd01130b740ac400b800a19bc0448407000609141208f310c8e1c4c33688c322fe002c797829d04f63c7214ec069201509ee7978407053a44c2005c089000a19bc001827b092a091479884371e52101c1208f270e2619b44648853118e4404461917f118a43ec0058f1d00d2477a005c65d02263acc3898647080e0b1425284010016133491b8f1709ae3cd48938f37230605143df876506810b1630d83d322ee133401f92371e2d09ee0028089000619bc795827b1e3a01a4203824523be3cc213dc0051e56346c68f866f044202242038003048a09040468f310e2619b446288c3118e43ec8bf919910ba0b7c79784371e52078424a86cf0e26191c8c18401096e12d400585b90b1e118422d84bd10b2216c4188837058a0b1c12d827b06960a9216fcf2b053a142479b429d9e4e1fac7f1429788c63b6c0f040058cde091400240e78e2a12d2002c66f04820012059c4590d8500160018089080e19bc0388f3301ce10dc002810d1ffa01947f880e31dc6010c08f8ff5225a02ca0dbc3a30775038e01d8463036d02ce001810d1ffa36246c28065080e23ac05980a501c63dac01f81b708b21184446901b0c9e100443988752332214c1628293052e0a7488d830f058e0d0417082df04f620cc3fa488d83123ed4199818102fe00840f180d2836f12d4447888d21f645fc0db40e3a35a46ac2ef84928167000c0868ffd00ca0efc7719123012600ec2318921153212d4059888d01c63ed27f8c71500053da6389866c81cf000c0868089011a039a7b3c0651e5a0a7c94340e781ce3ccc33790151fea06447da8ff5202a3d9c80d85098a122aba7b3d0150fd644d2073cf3301123d9c0018089080e039a7b3c0650006101c8a04f3381123ccc29b90111ed2101c0018ff1021a19b446288c721f621740f084b71dba175c021811f236646b47b351b38cda231487d861b007e49642668552a0070b5c4814f338112101c00190031e6640028d6c1c3235607d42e9849284d309a430951ab889e115c93a4665918a19922f8c5f1080145ce2be8587092545669158f2ca2a313e41fb5141a3be4052896c65d0929447e323861b243d441630086c2a033174c0ef5013870a0e043ae5011a00610ec800500d83c2118c43450098e26279c89d4fff817244148c24ff78a7e3232434c86909693da67b490009fdf168c2f14feb8b523f9622784809e4b175c0fa494d8b4a1e62291c8eb24d5048e42c880081c746b400680e30246148a337c089080e022c04680870cde10ec33e824d00062534792810d1f5f1c5455b494d80063ebc7938f2f1e5625340c88f1c929b2534797818102523f8e0cb8f169f5f043414c882f126a24c45428fef200244b40c88faf0252474c0c0802b075a492a337c0890cde101c7988feb105e400a7b4c4371fed3cce08680e68cdf022400184070cde3c947958ed98e26279c336466f8cde3f94002c71300ca191c002466f9b021c4c45e866e9517070c0ac4a7f88021bf493649e7918623ee8bf886e8aa3168c24044b9a2fe230c8f341d78d0622ba073c70f0bb6024653f84b68113000c04881d701ce022478e80711e5601a412282411e623c9c32387130cda231446188c721f645fc42e84030a163cbc0ee8eb302260784794804903123c5c279855107e2175c22c84b88113039c12280888fdb1c542f8d19309690226001809103ae039c4f382411516043447d8089023e3b642ab81e9189e05a459f40b380c21c54049810d077e05940b480e30fda46b48fa8839111a21cc25a8401058e17c405991569db33b648ac8ff49db306448ac90149daf18643354a8ba0063fc454541e180760782545c10d11f6022408f8edd22a212d453fc85d118e19b24f3cfaf00ca47820fdc3bb06ae0cd2073c1fb01ce3cac79280911e3a075c1268a8a83f7039c0eb809103f6000a43cc62524b112ce2ed84b283f7093453f83bf00ca3ffc4178fe1021a23ec08f8ed7012606240c8900d10f202647f18ed900761c540fd84b502c205a444789e722ad29fe1268faf1fca29fc086829900c209347f78313044620a48fa80e50126047c76e40e781ce024479281d71e62000c3898f2b0c923da4437811322fe3acc461913b0cd23ca430b813b1e653fce0b684029ed31c4c3248f1d11f60224795886f10e645fc42e88c3096a44ec334845923c63ca2545d1ab1e4d039e0eb8091000604348d9806111f6022408f8a8b1ed20ffc439917f10ba230c0738feb1dae191c8b987131fc63fb625a866908b2478a073cfe702ce039a7b4c0610a1621e47b48feb0c8e1c4c200855710e6175c8a04f699fce05bc0734a8ba0063f9476e8649201125361878fe691f72a440b6816915162994478c5d3075a077a0ebc09103ae3c7400188f120263da404c8f17049a062479341d7929a09144a688f10122000c0eb911f0092090447d85511fda0fc247dd01903ae13cc47d42298ca60a641144fe980923eb631783f29ec71b9424a494d9fd223c404880031f5a3d8c086894c9ec709347f28fe108123f8c04c81891ec5253600180911fd209347d68061129a3fbc3298ff2929b000c0488fad00c20c4c14c871512993eb67d78fad00ca194c0868ff385321c542614fe980063fcc0488fe9223d) (ReplayFast.packedGroup 6 0x116422290bd09ea0fda245c0611d5e017c85d8d1f2172190c735804f20fa186c93b8d1f091642e2735ce6b09293ace27988509cd7025c0308eaf00be42ec68f90b90c8639ac0188fab24ea116485886fd022a17c2735d0b100c23abc85d8d1f2172190c08a919094ff190c53f4d1f80c23abc68f8d89822a42c26c2d1cd1031347e0308eaf2132078485d90991a3e0c5481b4d1fa176426432580611d5e08fc80e80332321346e01a91908df70184757842b08421bec85b4a998c9a39aa173c06105ce3aba474c0611d5e00cc124901c8da70b9447446d18da217ac36947f580c23abc040909900c23abc20c840f0fe92a2e22c8a698c524612474c627041517be31485ee91cb192c0178111232120c61678338901323ec3eb47f5832641f485b80991f5519be04084efa346089217fc87708010b9e21090b083c310548584061a132078482980610c8e0b9a030c1e120a60184173c24d21710186337806100e201b481b8f531b0222f446187f480c313bc02181e120a601840478241023240dc8588f53082620ba030c66f00c2101c21b90b120fa1efc17382ff118513be0f09053048240dc12690b90c92091c80e8f13007209cc448912b118a19bc27747f5a1621efe38984130cd10a5e089829689df42c4389866908264262274c06309dd0bfe47d903685cf107c17f41e183c240dc41884e905cd14ce01c827322f513a603084e9203a189c314853289d313a412590b885cf13a485c81e1206e20247ef87bf104e44ac3fa84e921720184474907d2426026485e8fab05ce2392474c06100822484105917b1f560b741728273217a3c4c27a8a8a901313a485c81e1206e018484c806b10123d4c1eb8827225623a483e824b203a24840208fab0416011409482dd05ca056c27a90bc924300fc171820a91d313a485c80612426026485e8fab04960b9c80e88e5807a082a404c4e92172018484c843b03c240dc08e806b00de023c016804700864074789827322f6206445e917f1dbe0c3c47287eb8a0e10123dfc06706264952274c4e9213119be030861b0c3214ce83e9213217913a633784e889df024c0828fb289d30184274907d242642f430c843703c240dc03586490cd6230c45e85330f7d13a60f0903700d6192430d840d243d07860308245217207842038437213242c483e864705ff1c4c17f8f13223e01947a984e9047a40720f0c23d203a1fac1718fab00c20b9485e921320fa01c40ec8245217220cc858841f0cda231487d81e109dd1fae12290b9047a407430e9099203a091485c866f0c8e479c46288c3225645fc47445339b0214ca030c0610fd640723fac24b203914ce08e8f52812344ac332406180c204748588f530a6642dc0489099082220bc81b82450a7e42e430e88088123024403290988123018408087f50122248485c409180c2040485b84290e260242532c8cb0cd9248602480610c5e3fa493085a9089e047c2434875897e49ba3fac4070872426480390b88c9f16a49414533a0fa01043148061020242dc08e811f1ea642c4789841d04e6118c0498ffe89df047c78944d3808218a453482e310da1f441054061a16e42643f5901d00c200b40248045008641f47d58f130816134c139888c80c3018403784ef216e018484c87eb0c9e42e480e806f0a6618a443a45338c9e42e480e8a65124214cc83e812900823eac534886d0fa2082c17187f494cb193c85c901d05ba2992548c06b0ca639aa534c4d324b12996037808f048a10e481b907d0082082c47d88188a6701bc532882710e2091481b806b0ca63b7c299840294cb01bc87d8a6510eb21d483e4a658082496426684d302b63eaa490c06f10eb10e4047464fa03a191c20b861d0c9e21d4829866b118a230c87d912b22fe45d47d5812907b241f447482dd05ca056c27c90bc91d3082c00084008c9f00b40248045008641f47d58f1309a609cc32748758c3a105c3238241206e42c442dc71313ce19a23f5d099216e092c85c87eb047a40da3f5c4171db242c2327c423111912e603182990c92130a030c061213105860e181f480c33f7c0b08f5300c242dc285864f206e091485c823d0c8e105c80e84030c3a12e2327c0610ca63fec42d90b082c33f7c85b87eb203a0584203864f206e091485c861d213201a428586470972100a327c40721321fac80e86530c9e23ec12688c32172187443a416182c23c4c03688e78086023a42dc50b0822100a3f5c2470c9d05867ef90b702c23d4c42d806d0fd52236314917b21ee496242dd0b7080e3f7c42d90370322414c123824d203a42e401c82730c3a1924448912b118a21d633488338e2642c20b0cfdf216e024c0828161039620cc81b885b8482193a419c8e71063194c84c41619062101c0828fdf216e4264298850b032229a48298161106623a41209036906700e4123901c9063041406e90b7106214c47ef88330a822aba419ca9102d22992418c3a720311fd612690528fd7023c022818b1f551efe922924300de3f7a37dc09920f919be20990b08c9f0644829450980da023a277c407011d13a6020861d0cd2231487d912b230a45ec22c826d2401122e37d90ba87b3010492c820b099a0f62242c84b063d0f4e242857109150c56329806b0536144217fc61b09d20782170c64708261004439917f10ba230c7f642df8556)) (q (ReplayFast.packedGroup 6 0x3ed6107824e9f57116c26c4f538c6a4982799c5a50f393cc642688109db7169476d4f299016227a78ec20f06093c5e25f852c9e271ed4628448f8bf6123a76dc6b721f93b6614c831a9d5f196c3ba4e6f8e521d6a72cc7651919385609f81bc9b1343b4177492186160d9c14448e986c20a22273c4e70b111bf637e846a83830dd42ca80b5028e0702459c5e903351bf644188068bd3200c3fd44f9850e099436144f78c661d5c247c6090d85122e11582ac838f1fcc4094067838e019c03580691cb1019e0e38e6f00ce397a0e3c05b00ba017c7db40898c5214ca030c6fd09f2022424580611d5e3854709848f091a071c0168033006a00c480e907d1f5618c427b9260838f071c84c80611d5e42c420a85e911d1071e24580890dfa42640308eaf21621054246848f0bd213e470a8e130fb21f5c87d912b22fe21bc20090370bca07fc03a823f04864074829853300661b4c8bd820b1e2642f413682e3012e3eac02590cd20fa461422c80d9038e43542c4812d00551bf62f484f90112018475784070dfa0f1421a9099216e22cc3ec87d7225645fc437840107fe40dc2f2850b03fe01d411f82431fbe407482985330066082c78982e3012e013c8648faa916742c420385e900c23abc45988e9822a0202459c4f90dfa10d485b80611d5e23a476d487980e61fd609491388ebb194c11246fd80c23abc83e803509f219ec20385e90112122c709848f091a42c484c8115010246443ec85e50ca643ec895918524b240dc22c8463099a08fc1218f13203a414c04b917b04161b4c490826d05ba42f47d5875b00961ca40e380d88df714cc087881a8bd301847988eae89f301847578f31213242e432380611d5e106c37d802d006a41f40188fab005e3c4c20080611d5e42e420d864710ee232c2f4901d0c7a42e476b84f88df7018475790b90836191c90c8f1c8be301d416f45e980c23abc85c90990836191c0198d8923210f66019810f10363eca184c6490c3a0b9e389866883c307540c240b789ae21e2044c2e700c23abc7a98059011241f401a830901021f5c45e85f1206e0f5c05b82e700c23abc7a98059011241f401a830901021f6489590fb03c217c481b85e50c92496485c84cd0492407410582dd02b214cc0e18f1284f718243ad40b7a0a609ec17380611d5e3d4c02c808920fa00d418480810fb21f940f081b503863c4c04980b708c642c213dc2e700c23abc7a98059011241f401a830901021f6489590fb03c20f64028901d0c52496413d820a87b30b9c0308eaf1ea60164044907d006a0c2404087d9225643ec0f085e9031a3f7c094916d07b2133480e92590602189485e45e985ce01847578f5300b2022483e8035061202043eb88bd0fb243ec0f085f1206e05643ae84cd1fbe17a492c43098df63d4a173c08905ce41f2044c1e10be240dc0308eaf1ea6016404490b7013242e4184901d00663ca237dc0611e2e3aba184c5f1206e07840298089216e026485c84f300c23abc7a9863d1ed6498422c9099080e42c4437810b061221ca044c1e11ea6018475786fd217242c408586fb01111bf60308eaf1ea610bc78b80898dfa022478981e100a601847578f5300b202040c7819900663f7c8298ed9203913e685e830109f2087c1fb80cf02b11bf62f8903700c23abc7a987d7117a1bf445990b88dfb1f5c8bf81e10be240dc85886fb10de4262044c1e100a617c481b8f5300c23abc79990b90c923ed486690bd0c32022485b842f0dfa040e23b866a81133ccc85c81e100a63ed486690bd0c3201847578f530206024c017805909e649841f8863d08b2407404487d90fe902260308eaf005e1f9489580b7041606d40444fb5880e17c481b80611d5e3d4c79990b90c921bf43eb88bd11613cce7a980611d5e040c01781e10be240dc04c90b72132194c20c919088f7013c23d83f283c307847d54f2f8c7a3cba794c1091b0220b490187f59e5202020f0c0611d5e00c42f890371ea6016484c865302120f5c416920303c202022f8c5f121721fd412190528feb01847578f3300c23abc7da901d006617c485c8f5300b204243fa87d922561b4c85e8199032642dc7d5809909ea41f491b86290a663c4a1ecc62907b13ed62f8823f21713b8e1b88d1b8e560b6a419c5d10f5917c684c80611d5e3d4c0848ee3216e346c83e88330be1346e32380611d5e106c7a981091a353b8e0308eaf0836191c7a980590212486477145f180c23abc02c8f37203a191c20d8fb508b217c48584fb580c23abc7b584f324923eaa771c0611d5e020401981991dc640727d9c61d0a653dae31e805507ed29969018a649e6f191c20d80330c3a126279ac68b04d53cce0c68fde9e5718242fc875a9a3f187432186ff012214ca37ec02f00b2493a245cd1f217242ec37e848b2406232c79590bb1a3e453c85c46fd8dfa42c2245c0611d5e122c798c05f2131122e79580611d5e122c7898905805e2412797c05524c1126624c80809e57347c85c80611e523aba245cd1f21720184757848b1e5310b48584f2788b2461278ec0611d5e36240404f17821642c2771c23b20a5122e24590989db706648294ed9838604a4735c2f902a9122e85d8d1f2172190c0308eaf00be122c0808401232221cc0168033006a00c442e901d20fa3eac31e90b10dfa29fc25a82e10c32) (q (ReplayFast.packedGroup 6 0x45fc6ec886f047e3692310c10f0c41234e0448821225e21a42f78df090d310846f842079a1600b402a804900a60a7c6c58cd31aa2043c4348207005a376402f8081082a37c2103c7d9225645ec10386150c4e0b7470788d3032a37fa469c35b09e20fbc43386cc90d30124669810f00aa362c01683e707ca21a43ec87d7225645fc8bd82071f66189c16e8e011c1e10d46ec8dff1b061d6c3938e1290d3101c310c08100be376224cc1ad11a62e0a104c21906b60db414684990412188404585830aea012402284fd0b0e12246d8827710d2119c5bc8b8315aa352c20e8d4695ab06b4469c14115a921a62c185750092011427e82771b82478c5bc854517051886104835b06da0a3410c84990c4236c2350c093020a02e2310cccd04ee0d6c1b6828d0b0e15f42ba8487198e11942f185db170d08261ad836d051a086424c8db104ee00b42c385751bd2121c663870d08ca18848ff8cbf0c4621a45bc82091982207420988d3199e1a8441284f10f22336a434c623086a333c66086470f7e44cc104462184ee1194089870d0c4237dc20388689bef2de42048cc09bd336c42c38575009212246fb8049008a34fc13b91e31bd137de2ba85870092122413b8467171537a60d68ad5008a011c1ad8369027e2da41a483029b63161c2ba8ca90092011c244829f23c62e2a568c62d0cfd21a6434918489332b4467d8ad1043200b46d884991a0e33fc20a805f010246443ec85e50ca644ac678823f053e45ec6764db1822a33fa24cc05f0e0e185c20d864709312b466d891e11b62161c2ba848715a208641ad836d051a373c13b807b1bee2de46f484409bef10b46ea4de980a606b456a8b7907ca2e0c6f0c1411a8536c62c38575090e2b44087827704320d6c1b6828d1b6237843868b898e422e226f0c05f00f606c40d98ded0e0e3cdc20d800316f244e42204db180be043c23291e31bda01543838f3700052b4613b8219005a0d6c1b6828d0b0e06b42ba83691b6208140fb86230a6620646f484871bc20efc02f86fb081e10546de8df700a60c2c6a382e915a22da40558139001937866f486230a66207446982771b9e37843868465227947862328dce9bd337a413b835b06da0a342c38575090e2e2a6f4c623005a11948f180531bd2101c37d805f1b9d37a62328459104a13c46a381951bd136c613b821906b60db41468587036215d40d991e12272014412484891716119c6d881931a7d478613b835b06da0a342c3857523c2121c001870d171219f45bc84151af9466e8cd8080a40b44ac41d51ffa3fe01540248cb6a3ff32fc0238d7aa3f304540878cfea3ef0ca48f951e188ca000a8e6c477010134be0cc8d028433086417fc5870afa124214fc29f23c2342a14fc27304ee362a11ec23d053e0a646d3423d8b0e15f42ba85831a420a6c6974219a2e60bfc1ad836d051a08f42c38575090e06c40d9821904ee262c8f18465078a44e46cd8dcf0056000c329806b0bfe08241f98819080e473210cc1b1036606bc67f870d23ee33b413a898b23c60f1401586110bfe181c306899107e61b9410c808d01fd47de67d8cff036206cc0d781fd227200ac67b91e3081227ec4f186e50cfa03fc0468440a3db023433e8440931706c40d9898b131e00aa8f1d1e308ca118467b51e399fe119c6de42ff86b60db4146823d036206cc6d282ff0056478c6e38dd90ca6342c0fe8d8b04e606b44a280390bfe47b44c583f3015e101c4869191011a334a8f6c5870aea121a8f1c35b06da0a340fe8d8b1a1609cc2c38575079612248f6898a85ff0d6c1b6828d047a342c2c38575078a12246e382ff23ee362a17fcda51bb2194c1e28dc700760bfc700824b19a6043c207919085ff36946ec806b0ca60f146e3840d0c360bfc32988cb0f7e37c211ec587036215d40d981ff00560f1424491e31a16371c6ec803b23f2362c11e823f19a6380408791fd884e47ee3239190a3f30f146e391f784e6263c8f6c4631be1478e2ba8587078a12248f185750b0e0f142448275131e47b467b846119fd47b61e291eca3c70f148f18277131e47b623384651b79478e0d881ad19ee33ec6768621047608f411f8cf51952341c01a84270e0e191c33488c521f64964266819302ae33928f0c27519d9477e0b481ce911316ac1c68888a36702d40df42198cfa094c0fe802b0432184a352c6a50d62184a8d6c0fd1ec546ae3c686890b11460e2c98e14a2eb05c40ba802aa29f16ec3c181a50b26215a8a0c5310a6a12fc2ac5135897e152c27e43018602116a898c3c5078e1202896c6af0d46184a893c7490e9e184a876c6030bee1d6a866c59321930dec05681bea17b418c74b840f210139d620484211ce942ee077849491e7165c39f879711e642da85cc3930f3942de25e853d09b93f7e2d98fdea16347f4181445b8c76087a15ac56708b6136a158c2b506c20ac284cc0f30dca0aca83ec6b50901414e371901c81c308ac07082aea06f172480ec3b32241406e2d290fca02b1cfc1775011898e04d2805c38721f93ffe2e691629ffb115c051427b8c6609ec3634ffb8c06488a7fac72d09953fc62e891629fdb1e0c3c08c609fc708ac15748878c7618dc3d0456985de21044238083110e15a426e4fdf872643f2176c35104de0bb27dbc6b30d4e184a76dc3911db502ee06180bb0055) (ReplayFast.packedGroup 6 0xdb405c8287040e17f42c38575078a120c363800906c6086c37282ae843706cc0d78d468173161c2be8493011206cc0d891390b0e15d424181fd0012011c01580b9043633dc6788409023a194c03581b3035e03fc1498510843706cc0d881fd008e00ac2c3857d035e044c08e80ff09221b9438a892e8173002467d8db90226118c492811d1b2e0db41b182ad1a4a0a644d540899b9e366c67f80090b0e15f40d981af00d6194c0448101020a34a407f84910de21b9414980b900060894413882d225621dc7d9853310de37b430a84070cfd02e6329806b036206cc89c80b91b7902260448215801202a62c3857d023a124a044cd9b001206c40d981af015203fc1498089227236f4329806b01730894416824b10ee37b4206886e8113194c0358cff00120db40d8835b03660a1c0018273121a2444112802b104e012489580891b7902a66cd8cff00120db40d8835b06c606cc1568d2905322454489802b008e0a1c001827314e100260048cc71b9e017c10d91f919fe085405485870afa124405c92631b3608fc8fe8002817300246e78cc7042a02a4103836d03620d6c0d98407081e0f946de9139050d00261038215015218ac2c3836d03620d6c2be81b30012116405c91f90436124438b928d050e44e468f823f0932118c6dc85e7a4c6364a24cccfb24c633c210dc1b1036644f489c91e08173002422c82150152081c2c3836d03620d6c2be81b31952118c65f9139050e2bd2004c207042a02a42c381b10aea06cc10d8ca91982044c24c8cb72272120c65f82ff251a09b438a8409007612d4071888f00121f9405c44998436161c2be849106b60db41028287195209cc1038215015218ac0d881b30e2e1954946917d078a19fc1f0899100550f9631584988437081c10a80a90c560db40d8835b0366086c2038415084236e489c828707ca377424cc6830e2e195443486c487cb161c2be86cf0921086e8fc82150152086c67d805f036206cc1f28ced2272478467b83eb81021f6487d85e723090f9602f82070c560db41ad820500660a1c04087d90fae1f6c87d917f10ba29a467b83d51a1e1c5c9468db710de33c210dc2150152081c2c3836d06b615d401787ed040a17bc143821b090636e494688e51b91086e10d87ed06b60db4102828723f20fac4c58b7900a60f9424c89df1a850fae1e2835b06da08141438215015206c40d983eb0056261433e89918e2a26421f5c35b06da081414391f9035a014c1f083eb15a62dec6f089df805e017c8fe47ed842a02a4103858706da0d6c2be85750b061fb41438d7f00be00bc8fc862b11ca02046c787d70e2e4a348bf91fe8fdb00bc8fc821501521fb411f8d9700ba02045f687da8fdb47e43f689de97db217407349df80be06cc0d89139005e47e410a80a901021f6487d823f10de10048c48d9287ab1c0c25a421b84361f5c8bf88bd04e609b41038215015218ac1ea89df11ca2fb46c78717251a47fe8be8db710de35e26dbc3c50caa06c40d981ff00560f8433f4bed84da161c0d8857d0aea06cc89c848315eb4a3424849df84e609b42c381b10aea06cc6be913909064a346ee8a99047e365a1eac21507aa02a210dc273042a02a410d83d580be01746cb823f1af9086e01791f9010104f66c782491b6d02a62c381b1035a15d40d98d07199e37b46ea802f23f210541df805f23fe086c1398d8703fa44e424184411b862bd44ef89e3015200ac0288d4d027a1f64040413da1f6455c09e83d48437341c6678ded1baa47e48ff84150b0e06c40d685750366481c6c381fd2272120c2208af516f2278c01580510436353409f8beca40f017c20a802f23f947fe02f8415005e06c40d984631b8644e46c391fd8bce1bea2f7c4210bde0222697cd2f19e9468e04091a3153117be87b85ee9b0747dc6b34d2199e2369c6cb8d831a414786017803519ed47563259190a39b432c112486986b615d4434513d806600bc676513b80a20c0268fc4072276103c68f8dd4a277101c6e18d1f8caa19fa10ac2151a3e331c2098cc09a3f347c10a51339bee109c2168dbc9bef331c20f8cbe9bd344ac46286669a3f10b420d8dce85bf02d4538429788b2499a10ac29723f2085467f87131bd1085614b82df0e22085216fc29723f237dc16f43d9855635e216fc6630b0e15f42ba85831afe0f6468f805d00b2016c6ee8d971a4a357416f832904ad3d9e6dc8db11af5085601791f90cc6161c0d88575036644e42418441042a384e8fd8db8842b00bc10a8dcf0c8e017c709421583fa06c40d681b308c60b144f18af50c8e00ac10a805117da04fc6a14f378c121b2a6f4c1b1036633ec6f4864700be44e467b80351c27473489d4df7805e47ea6f4cced19f636c602f8f3691b301ac46c4d83812604147b342979952360c65f8297198d360e65481b1036644e465b8fb3225623146c14dad9b62197432d8dac9b63386432f8da69b0719b43898cc69a971a0c8d24d47823a03fa56ac6450cd52b460d881b30c1e4752469c6c510d32b443ce46218bc6176c51244898b0e15f432a8490853f18043654219905a21dc202420981ba45ca103c20906b60db41468219040e371c3108cd3008e0a7c2ba85870912342c6f88463171518861048219040e371c685802d021e188470091fd1bb118866e388691b8e234c6c586210fae))))) (q (q (q (ReplayFast.packedGroup 6 0x12d624c81ad036603641428002893311f46de44038b0e06b42be85750b0606cc6bf8db908fa0a1406c4401805a4642059c00922e601d4059898b080233c46cb8da711ca366a200c00922e601d4059898b080201cc20191e1005e00c467d8ceb1322343c67288d9031a186467a87dd1a25100e0048057043602043eb88bd22b60a6c00480570c92086c04087d7117a4954187917f06c601cc2be8ddd1ada22b42018e190a0e44843bc44018012015c10d8d071b42380c01791a2816700248b980750436262c0598dd51a0e36840179262816745cc24c898b01ce1a0c004807300ea015c00e801f04360d6c2ba89df0c8e464420091e1005e21cc31a8cff13222174389865b02ba02cc25a49df8012015c10d8dcf0e2629924c8cd0719d633c468b841b11591266004917300e6003c4c8802f19d6063424c8cf49323086c004805722e601d437b8a6513be26449318da094cb375467d8dcf005e10b4532808094af0d6c2ba89e782ba15f41b187ac93bf191c20d821b232126ae30d91849163194c45841d783ae381a4c5c98b0836264620a8dec931737542168dce921b1f348f24085810a24324c2c1190011246e00780430011243608f800891e7161c2be888e91c7161c2be8009111f01b424940e781ce37c2431c04502ad20b60b1915684130db41ad81ad0366034c06b804d0511081e9288a6881cf039c1038d0b04120db41ad8289023e2022073ccd3105a08246c5803310c634b4085805901021f6c42e81b3040e342c447804f035a0db41ad828901b21164073488f8412362c6e38629008215d42c3848110c634b41038d0b06b606b40d9888f0202238c669842100b2020440d87d904da43ec89580d924b2082c02584cd05ba354405b8e0f21fa1b32471c36d06b606b40d9804305120362447c209040e342c1b6835b10ef0a24404481b8c52010440d917a90d347348bd48638412081c685836d06b60a2408d88098b0e06b42ba81b301ae034402784808413081c6858587036215d40d9804d10d2369443182092272371c24091b51bb204048b9811919a600d49314209841221dc6b542098b0e15f4249806d19a608244348da51bb2218c1038d0b022a202402b80810062063c6a8922f1bfd21de6ec886310d23694039882f1a5908261038d0b009a15d42c38481236a082408d8d2c90c7218c6ec841304963802434c5870afa21a403a849290d3161c2be8493040e342c0d9804d0aea161c0d891390902216e08d91b4840f02941048d2d040e216c6d280750011081e1038863905a334a42dc20719a60174017811110b60202103c2091a5a0294103485b8fae45fc4378dd8905b10546ec47ed8b86074a103c06d040d185e30b86688fcb430452f42c58826401a071c35b06da038c1468ca919a609dc2c38575198e121c2328b8a81c7038c162870119ad0b1634182c50caa038c37b862b001208246558073196601d465c8cc1003a007c1b6835b0aea1f9412482870d8a19fc20388ad02ba337a3f2c073196601d465c8cc1197a0c4c7f384070c41038e1628009041232ac66080751972194c0398cb31952086c02b857d06c60da42c187e504e632dc1248cbd066a0c4c3f6871701c63334296850b18691fb665c8cd70536130a3f2c2c5001208246558073196601d465c8cc10436015c2be85830dfe335c38b80e3199a14b428580ef1559038e1628621080e038a37fc29b11c62a62310c62b0caa403a071ccc7058a00241048cab00e632cc03a8cb9198232a410d8057115a0c5466f8cd70cae1c5c43180e3197d0b1600482091956330403a8cb90ca601cc6598ca90436007466786210536335c6638713082622b41628cdf197e196c37f8683115e336c30c885a8dff333c66387131952161c1b6835b0aea0a34669848704ee11945c44621995601d46678255195601d465c80571982194c112882923321884669882722563ecc65b8637001e1bfc1368349043d1bfe65580751972015c6608653044a20a48cc87110585188613b8707058517be22f8858891306b40d781f48437086c24491f9195112660d881ad006244f47358ce48913086c089810f198d0f96329840484370024036821b19c6044c694421b820a043467f42158dfe27aa048c215012210342118dd2842b36e46e184171b8102466ea840b1bf902267d9861d01210026004808906b60d8c12083ba81730514479408980120db41b181b3035e45cc04482af1a8d02268b9821b06b60db405c8287011206cc0d7821501fe33ec24486e5022629e41f287131ba912262c3857d0aea160c67d82731afd0c266bc82991a39086e2c3857d0926086c1ad836d01720a1c0448009040e161c2ba830905fe0f9424484830932104c2048dc28933044c0d68499011604745478a57016a29ca24cc113036206cc24c802a8913044c0d881b3009200ac2448499893217bc139808d121917be08981b3035e361c389811d01fe1b944954499836206cc08e891a89130d6c1b48407082610447a98d871bfa13c427982731c0e353418582e913050f96103835b06da02e414380090c561224946871722fa10e433f43098b0e15f46788ced093245f41848d0708720f9424843098826279c1844499836215f42ba81b3093233dc31a804907e600ac21b86211a0512663298409062a343c94690091a0d086e8b9860b06b6) (ReplayFast.packedGroup 6 0x10046c944038b0e15f42ba85831afe35e4200c06b08050ffe0208650854701ac1514297880e081c00080e701c633042208297009e11f465c91b5105e10021f5c3eb00020ffc65c82071982038c20380e70882013c41781d70803046c65543ff87fe021c00443ff87fe039a1f5c0e707d601c400483ff8086047c0eb43eb840e00040718297999e330432381ff080e039c0d881ad036611041e28635009e11f401583f701b2015c279826d050a32bc65b803d1159081e07385870afa081c38b8490840f0004438843b086a32fc660840701ce18ac1ff8cb9040e1a0c1f58249196e010447d881910ca08f414b8a6887ff090c1f5c35b06c60eea1eacdbd021a348a18ac003021a347211ec0410c5245ea103ccc1198e335c65f8cb908120c520ebc1ad0366034409ec6b901a500060738001027a101c436413d8b0e15f4248813d01ce000410383eb047e35f432c81ff03ae18ac341871707aa36e41e2847d0c2608f436143d59b9e04541ea805711b10fae000835b06c60fac12483ba87d704f46cb805d1b9e045410381d701ce35f41ea8db908fa216c8b943d5806602043ec90fb035a06cc40d840114d1081e09e80090436373c1038057003a007c07380010c5633ec01780810fae22f48b980751b2e2a646ee86830e2e19541ff86c2840f11641ea800900ae086c09e800101ce33ec310802f01021f6c42e820687ab45f422c800900ae086c09e8001086a33ec6e9802f01021f6c42e84b2840f0f546ee413d800204f40178031040e478489e8ce501320924697420781ce075c09e8033006a161c2be82071af611f43e891b4840f039c00081d7027a00d40d681b3050a08fc06c80d108fa364c417811b1a4504f617f813d01ce0004315857d0d061c5c28886c30d8a116423e826d050a03241f591eb0fba179c08a8d9b040e12622f3c05f1036179a3eec1b3035e0aac03a80fe87d7017c03d87ef1af604541f5451183ae04f407385110b0e15f43e84511835a06cc06986c101a108f632a87170d06183c30883ff15a104f607380010012007c00e813d0d061c5c32a823d07ff14443418a56847b00240738001112204f48b9807300ea18ac341871700be086c04087d722fe1b0c02f926307fe45f46ac850b086a367a09ec05f043602043eb88bd001200043ee823d00ee46442f2864b1a1e35b437d818d02792246000887181ce21b631082fe847b348411e875c8fbb086c004807524c646443258da68a23161c2be85110de91f4608d84928ca3461487b917a8a2303ec249440188b21f72180c2930805075e17f800103ae1964007800901ce161c2be83010556124a0ebc1d7001e0024026804f005a039c000836d035a0d8c6c98d791b2e017c20782ff0caa0c046cd82ad01e60454040881b0fb209b487d8a8b01ad075e02e800f001200b4073800108020bfc32a83010526075c2018de51b9e194408a866e8807194c28841d781ce000417f87170caa005431580170d06003c00481d706b615d40ae4401801e00240278401081e10846e744019b7210546de4301802a005c315835b0aea1a0c38b86f513ce075e36180cd0d8902ce0a2814114a9001e09f81b8800301ec07380b30002101c09d9133000202cc07384070276370c2108dec800300042018da11baa001c0eb86530801001e00084031b42017405980071b8600d403d80e703ae0c040408d870fb218dc142821f21f6095417c82fb1a9a02dc70344b583fa01340154403800202cc0038dc3006a039c0d681b31baa017c2018d87050a013406c81d708b20faa201c05f000e370c180804b1a9a075c314805f006a039c0d7808103261f643eb8db521f644ac8bf9259016e082c2668e0705ba18cc3ad87271c1222ac6c14301800e370c3148035035a06cc0eb808110361f6413690fb1e4e03620ebc1151bd9001e07381b1035a06cc1e28635009e11f409d83f701b246d413682850202361c01980071b4207fc0158dd500ae01d403b80811a56359c3ec87d7225645fc8bd8f2d1156189c7018e091b5a075a003c033020201ec02e80810fb244ac8bd86271c0e13c42224001816601ec07382ff0fa200040168035006600c42018647096a0454389886d08fa3d9c69f82850602372c0038ed690db06b40d980d9050a35ec69d863502760fdc2798444896b12d407347d180f6039c0d681b310e222444c5810101a60344472826d050a21b43e887ee931722448fd8dce91cb11644d58498912321c408a88910fb2020402b805f11b30164472811b1a49224608a80e70b0e06b42be85750b0606cc87d912b11b2384c8bb845901b209b4142889123f635fa46cc11500f6039c2c381ad0afa15d42c181b30c6a11f409d83f701b21114278826d050a22446bf8d9100be191c30c808108ee1efa438c0e70d06003c027804d1316236422c80c510e243ec4d58db9093235ec08a87131b61262e026800f00f6161c2be85750b0609b40618871225622446bf91fb022a1fba438c8e50fb221c40408115243a373a472c1b3035e017c02e80591b2e349415580fe91b30134025804f035a06bc06b810111b21f64040805f00ba016c6a18d971aba064c8fb8db291b3039c89588d91a7e3d9c6bd86f70c3a082c36382e90c66372a46cd12b21f6186c92c91fb1a8635f40a2820a8fa31f4444848ad9b0a22423eec26d01b1)) (q (ReplayFast.packedGroup 6 0x36c62cc8db09b6b471400791b69b671ff40d14db1828206f26d6c7870966036c2ea865b17d9369e14281c882c30e241a481010776083c1a4838906be0d841d3816091d31adc3d7c8e907750bf63c383890b66216c7ef82fd05ea1ebc0e44da58d6e1c726d0c141216d367e1d283ba9b370ea41dd4d978cba1bd26c9c5d122421eb4373898a9b1f0e243a786bd0f35362e05781ba9b0f0df41f54d6d9ada20426c2c37d219d360e32c825695ab3edc56a86129aff12f42884d7d8b9a40726bdc10103e935e62068e889adb1ff40d04d6b8c5a1c826aed0c51a15356647b8796827b04f41434d51917640626a3c06f02f5350e33986129a7f45c48e2828c9a77172c2484d2f86ce0a1a556c5cb155934b600880fe9a57132c2c44d299e5242da516c7b3145922ce1be88b3219d349642488009a47010c1434d218ebe1e920b0c30302c2435a163c071058d2b4e1d98ad29a3f098467dc3b119f5347606582869a2f14f48694d1382ce0c7a687c545190126462d689909a17170c8b34d07819e16c4941481fa1b214b23a1c81f0e850f562ea83b507a9340e1b3830a99f71b948894cf78ebe1b3c3d24cf5841e0a2a569c6ef0dd22b4a678c6b905152ab6556852c99db1adc7ef4beda1aa05724e5c0a5037d0f561ea8bed139533ae35a886699cb1ae41444ce396260fac6364cdf8ba2335e370849099a7174c37280fd22293336233903a997f0d7c1814cbd8f1a09941b84a7f8b8629fa568c0cf15a122ee07c88ba99730e740e94cb781f6473a4c2c0df073a26120a6c5d10dc244820a4c149029a00aa657c5a913cd32ae1ee83d299531a0c14448bb81ea00aa1ead1c1117601d41ea4bed8be222ec03b81de971309641b84b7b86ce0d641824b79986605a459c4a2185a61cca486c90d016d287e50f8a210c252bd62cd859f15fd2b5622a868c95a70e2486890dd05a6184a568c5b10391262e3b7898a955b15fc24848098aea161c40484869517013c2234269a1ba09a41b84a7f81be074a539c16f03990f8e1f187530c7d29c62fd85f70ef529a61e3849085e70e241794a65809e0fda52bc72d0c25295606e815f20311ea62e887a893cf0f7424049df813a09aa179c28905e60dc24e5c5d5076a1ec24c8c1510391262e3b48612930b17040e9491b81be100a1d6c3ad06e124560b785c103a1244e2bf848091e7167c86448f18dae1b7430946d984c20a2230bc6d90dbe184a114c06b04510b1608682c48abf192430b42b58abe0ad2176c37505d923962098a7e8f7f191c3df48e3881a447a310c44f0c4112d62dc84b491b3186456a40858c4e021205cc379017122b62e091de91570ddc70a489187123c72446c07325291e16020888c87af018c1eb41278352049a340c7850d011f860d487e08f8706ac3e14095835602523eec37b0fb9223e2e38fee88f30df423c48718b464a0a437c04114d11d76035875c816f00fc05b486d80de474a328c06911550c562e9865085ef18dc18a412b85ee04aa0ebc63903ad21961c3901a90b716cc85c481b88723fa23f7c05513951f762ce91b28fb70ff409d8286829f053c0e447d18b2e05041be81bc8f5708ac8eb43eb8b3a0faa328c3b101fa077a310d16f0905187611786df21d5179e37180da8a3705dc47845118a360742285c5c102d2074225ac53921a5122e1d5848a896717541da87ac89331b8406d44798b3e06fa201c1670399100603a91c287ff1b0443343eb815e06fa1ecc3b30dc61eaa1eac3b522a50c560268285043d0c2623a84790b110c063198d4a85ff046c907412b8256346a14bc05d22b5075e0299150836716a4227887481c705a40b68b3c815306c40d984b4812318cc90d408585d2082a000d173000202440548cc1010a33340398cb30a1615f42c1852d0aea331c2f185db191102a604280010122333407181af015247141498cc703ae32e466084110801075e05487dd05fd02a600080910236038a048c0a91236039c1808009236a11f40eb82450121075e48d81b3035a0c0400480d104da039c8da847d08b2179c0eb8407035e0a5c8e282930806081c24c42978602002448d80e70bce075c20391b508fa06cc0d680d104da11641b681b106c60ab418a82970612244c48a802a852f075c20380e712360c0400491b508fa0a5a18ac3d5040e0c52180c08703ad0a5e0d981ad01a209b48da8459040e12ca0ebc91b11e6023a048d1b501ce06cc0d680d104da11642f381d7010a02441ec8d871b86081e31483fe810b0a5c0008085040e039c071813b1bee32fc30d8cc10c8e161c2be8cc70f7e230c8bf8491092621bc08d87dd1971081e1038001199e0a5e04285870afa223c0ee8008810b081c2c3857d080e0fac14b8437123602146ea85110602368424985870afa26143ee8490860314440d981af00d620bc6958985060203fa288c07100da36844178d2a810b1444042861c8bcf06b40d985e68c3b039c0d681b311c6179e14280d08a23238c20385870afa047c44783d8896736e46c9882f1a450f660d681b301a61164068826d0b0e06c42be85750b0606bc259802b0a22186c1ff8d7f0006191c3df8713118624bc18a91c511f60f6424845118b0e15f40d78db91b7a35ec32387130c3a19a449788c307aa23ec8e28d9305561242259c1af03fe45cc8e28293080618741ff84999b72) (q (ReplayFast.packedGroup 6 0xe1c8075299845603cc1565275800e2aca91cc2cb24690c861b8832105592fb60d68beca3cb05a46b643f5870a4792003c3f50752001c4194b79969a2de25f6c5b317d9001e93a8007070a48241fa83a907760d243af9107181a2d545ec8c3b073a48e448d5297881a1e1294ac39924714a4e1d48832a52318ec3ab528f868e0d2416d4d2d80da34b4047528b8c6e087a943c7ef043e18dc2405281865e0dc293fd2771bc949d60f180069a3b084468e4dad876a06b43c483931b590cbe1979274a4f738b478281951d8149de010801b01fd295e86a8a570b1149d60979266a4db2ff429e8c06a4cf1cbc16d4f3185960e6479852598b5643f292bc1a5034e2b22568c38f15a147860b391e0829f16b41c780cb029d494603b91189f670e6c7d94a7f873e29fa582c13f1609475e1cd85c302ce381e70381d087630ec48eb524f835a06ca926c1770629492e313917a8efb013c3be4d899b121d8a924c4c50b1149162d68874a487173c0d68d510386131c09a836b0b1148f60a290b6a47320444268d12a46f0e641d08c3ea46b096c1ba87e29a270b2c19f8d128ec70de43cb472b8bee18dc03843f5a01e001c7ef885b07261e1c3c78161246a1aac90487630c6606b41d2826121ba0fd41b8872b0c2608bc7b390eaa46b325415e8b98a4670cfc177515f8422457a1faca2b07ea48b61c88370a457084c1454d438cf2350a914c2870d0618dc36147cf86ee1f3c8bb5225a4822612911c6ab0d7a262a6bdc4510b11001e00391071af547ee19f831e8ec71d8c5ec484b9096200c4554d7b800e35ec5ec82bb23f5158609f8377034a45bc17585610fed488687988aaa43f0b2c0a1516f86ee04fc8b788aaa3f7126464a51cd809605528afc0cd050d40561bb917721e64052889c731098e0b6a003c007193533ee11583ab21d5338e2648732938f1e2c16c837087eb183c01482da85e3008400980d282d700840694007820207d45898161181a05848e6816b19f6001c1bb8ce3239a05ac67d8383035e0e94130878706e2457c1648801239e0ddc0d283a50f0630ec1cd91d6800f0e0c0d783a504c21e1c1b882c921ba439c36083f521b61b6439a872b014a08143ad8007138e444a003c37705e2001c42342f186ee04fc1784cfb84c233ec80751138b5206bc2e980fd089e46fc7b3878b2225470e19f82eaa2bf098407e848a9f6716fc7d9416b82d635ea582c1451609288e35c872087ff0e441ff473983fa07fc128416ba2be2c4c8e6873902d6473c5ec838306ee1d8c35b900b0f36162c39a813f1156201442291c305dd1f3e0a391508ec70aec64a473d84220334145416b82c205ac6064739a39a17d61c1920884bf010c069425d8bee1bd20b5cb13239a0e0c90483a707760cf48078377034a47ec1d391cd0706040464c8bd91876326c5138a230f02167c165813f1156200440288490106211412c825d04be0bbc175873d0e72081414482870d720a5418d831d02be05ac0b18763203217d48db802d0f9d486e35a8798a39b47345cc50f1877e43c290cc169033d485e33e872088b7094422d8254a42b1c9c3bb51cd820207d48e691ad057a3252907d0f3037148361c3879ca4130e8c8f24de18b5e1ad42278de0a40f056476051ff870e0eea8fec72721da1dda3fbc8450fed47ee6e78bb507362f728fcc143037147961a383baa1e301ac878875c99ef0e842e183a504560d1c8f2881511fe0eec1ab8359066e33dc15751e5868e0e842e187ed03a203740af87ab8f56122a8f0c3991092431418d81cd0442037415647ab86ce1eaa735ce6b10090276154809ca3bf19e4390445b808e116a8ebc8490106096418a80fd02be0ab4110831aa39f0cfc61d51cd97320adc5ec51c3859630ea8d9c25919f5468e16a8370916704fc45951898c620a2a003c7d5000d40560a39014a2fb167c455517786ee16640a381bc922b0e6448a516f900a21141754f3182de170418f8f3103a1457e0b08c0ca2b718b43ab515384b2020a8a8d0f305dd23d647a87d5115535662cf837d1ab211e289ec023002a034a89bcc3b19361d9464451339a16447e92087dc89371a1424d5115801e055a889c4c10b1143de012801701a1434e2e183a103a143461c687510b561e823f6c3a10fd9433e33884409a1f343c62850b9a3e6023a80ed1f322f1406e3729114a01f457c64c481f8b96207a804c0fd20112d360b681671699402637282b082c30d240b0500784ce3ff27f4c45510e91ec62e687b09f671d943d24f678dd61bc4309416182c23cd61c08d9e9e5b16a489b409d813a3cd26d6d0dd0b6606b47ef8dad0d06036a793c67d0e3d3c7626385889daf2044735c7fd033d3866181863b060d385622a86ca9b8f113c24b86d71b8d0eb616783ac9c2743144564d7f8b8214f46bf4e0f902a0d4a703c8110ffa066a701c8ff0f4938062a283cd09b2159c234407184a2095c038911a82c32f640b082b7173137fe1cc8bb490c321842374dfd87760e9c0fa4df7860a0d7c1dd4df18dc2458a6f2c07302f5378694184811bbb013c8ee4dd9a38a003c8ee4dd58b5212026e9c8050ffa06726e7c397073e30fa6e5c65f0eed35664058d589b930ea40a64dc7892e1b7430986a50c7212026e1c801073e431453f4dc18baa43526dcc56709b936de25e85118b8214422f4c5e90345) (ReplayFast.packedGroup 6 0xe5c4659203006a4c341658561056e344c18f815f02da0dbc2c2835d06ca15cc3c381fd174a291458f8b5d191e0844921828c8cd31ffc3e1882d033d18f622588610d01157e6e6866a88ef1e2c3c387f483c3017401786492636092454c81e11bea1c4c08a855f05f60be470b8d530c3200c433484772619157e02e8a991b0234c43249255061e1e243818e1b1bbe1c1c4828d1105ee38342af88c322fe46a40b68d6f00e618f2383c7d722fe48fc8d44703a62a1d7c330463d80ba0bdc04b8e0d2272157c09488cb1aa6480c018808083c300bc6c093150c92017492a931b0f161e1c32d870724a624140f087df0e06236431e887905ee4a4468a48798f161e1c9488e108c7b18f43c6878705f6083c7088d1508fa1b2a3efc02f263601743ef870683c30174482830f1a6a37ec68c8713022a02040188d5705f20bdc030855f118645fc8d4850702da07846bb4707a62a196c6c0878b0f0e349c6f38dd1241604546af87072406232c46c8de30feb0bec948470780e60174482808119fa00c404b87f51a891c0e383855e83570c3c938402f83564c6c124931d19a2368c02e878b0f1237bc08a92ef0e0638146eb8fe724c60c3c01a802f0062437c6e28d091a9e382c04b831910f235a2381c64d05361c0c26152ef8b0a4bba0d5d31b04924c7466881ab1bad329e0c38d4e83c301cc09481e0835710546f741a9835206ac65381f90f953fce324805d118622f48bf8ff31dbd1d562788754a63f18646fc531d848e4c6e1b2835d077549a60369268a63336740358dd0a62f047446753158f1a1e2c0fe83c50c7a184a6e6c61b0c323732865c65307ae432c11e531384ea45ea466c8cd1b013b8613a8ee0a18f18e48634aa19116202c3ee4a9d95422ae434d8a9c95431a6434b8aa0a30f195432e82528cd719243354ad3828239ac6d848e18f122b4a414c3a90f591fa60b39167067e3b5a3f3c44f11c11a863149186807300e413986a10fce1fa42f288210a651f9e1eb86a10fce20a2988c06b05362a64987d19505814c3602e8080a353194c8d4504d80064134632c2e91ee92e365c6869b18c931262e28f168aef15dc2f14a9598922a5424e8a9c989312ac2528c489bef0e046fb5187a30e0f6a547c4a9095e2a3a88ac01b22291ebe1c187aea6170d841dd530983764c1e45285dca60b0e1c3cd486b8b1a16e443590b6a18f16842a490c6a607361492081d0a60322ac920850aa5ff0e1c67552fd8b26297a8c1c6ed0ba212426c5c59d1b150b1603282c494e70e645394af58b222bd2042c03d0109401e1bb918299c703dc80342d985b2338a97dc36d00021a3c1ad828c806700cc00152f98b96124a97bc4410ab1271e0d889c6a5eb39fc20f8ea0a5e70dec0df52f186aa0ce2969c62f25a52d4e2dd85bd0b722d4a977c57b0925474e03b91d29973037c65c52ed821204140868e2ca5d7172c2964e1d822a044c70e52e98032003c06852e7809e0fca940c54718bd299623e8a649c874a0497281151c852b56309826515a94b969408f44a5c715fc2b884fea5c3008400980d4a5bf04b40ab52d183fa4b4296ec5b30f414b6e22083c507be184a4c8c57b0b0a12421c5c38b13214b662a38a9689db01fc0d042d385a613b296bc42720c10eb60d783aca5ab1adc8684925924a127448f52d3809e4982968c20105114b3e31b86caa59b3cbc1e952cb809e121a964c68f00014b1e13a82731e113bc60878ef0a58b044c71752b3a5662a5a961c62f24c14b060a0819ea57f164c2c7858d15f5389e71381131ced4af61ce8bbaa57738b495cce9908ce39f293ac56d24e94ade2d7848085a30b4495b4f378bf63cda95bc36b05a634aa95ac5b1090147068e0852aa54b07f49524ac3815e2b0a959c49d153d4ac61f980150c25384e70988b4818b031401552af8bfe1834365429f8bee0a7a956c04907e54aae3a98304a55316442c9858f160513b63a589028023004400780fe89cf13b42734ccd999a412a953c20f0d954a960ff824ea54741fc84e841b1d29478e8f180e692430e2449052a18c6a0fba532c63514c942c61c490b0a53f20340e84ac7816202b4563529b8a86151c62652818212043474a4d078d72341a93ac5710921403e2a18b4a9db316f40e94c698b22163c2c68c689bff14fc2a18c7e8a2f16e428b477b8c1e18143bd42a1873a069c1504c3f8c1e17f43ad4bdd835e4a040ef4b598cae17ec3bb484b8b5645943ce455b96b2441c93a81e703da156c60683a9067a0eec1c38c3f239d156e606927503ce2d642e883a90f5a441c76c855b070e2d54425839d1bfd212e589875f18760b2c689884917b9156e3af8b55201e2c5461e8bdb072e344c425884f0ab620548b3500f97b22d54589839d0ebe167c61d884b9096344a76cd10724120e1c61fcb5517b232641ce87c71626167c4558801218a142c6444b59981a326c5ac927503da0cf461f900f070e3b6416592a11a153b660f38b54987f0d1c61d4bdd9002210494f4b59a53649d48078c0d070e0eec1d2839503ce07b464a92a3162e2d645ee8c3f067e0b2c0b382b9173a0ffc638859d1156200486288491db20732951c1e703da2d5461d82cb070e342c19f92a1901e200c4218b13253f0ddc09f88ab05de162c39a879ca53b20048629166854343144248083039a0a8418d529ba412)))) (q (q (ReplayFast.packedGroup 6 0x141642d8fdf0d6e0e4c2d981ed0d3a072489d86050f7e367c1dd83a30a0a19f403845058f86141401c47c3923e262415b89a88f7f216c1c985b303da1a740e485fd0c1e49e401c83c513de19f421e477f8f12370239dc6b51fbd1cde0aa85028e0f0e4435b879a8ca316bc3284703a2ee3ca426e40c7818e120a37ec167067e3c7a369c5ab0d431adc80542eb8fee0baa34fc6b70db11a7600b802525fe33b406a4687872607220dbc343036d19ae1c0866a8d0316ac281466f8f0e06b42d990d48cd70b3c1a183068cd3278c25189ea8ccf007c1e380250ba2441c8c6465f82824c22328c3c7078a41f2274d26b09d2007c1e380250ada124c26886e503e61942274c1f30b8e007c1e38025092613a4883865183d603fa274c5c70bc61694261c4c3147213a4527463d803e005c8da80088bcb06b42d3832889d31ecc52244c394661ecc5254485890a27ec34d8994890b1a5434b898e87af1714296431f8a8e28a215fc3a5231d00e601c82bf0986102c211841d21010afe01c831f080e007c00b82bf0816107412586510c52023c12290270202047408f8f3f07ae3bf215fc31f080e007c00b808f090a0f1415f831f048a408408e811f1e7613a477a4485878a0afc18f82452042092c32884070bca121408083c5023a047c79d8ef507af0a6413986690a650afe01c831f078a104412290230ca600e41e28411063e0914811824b0ca2101c00f8017011e0f1418f8101023a047c79e8ef705320f5c1399195057d17ce311931289870f14261905908524152261c4170822418a1a0c5a5044b17142f14039863e0f1401c863d048a09343338225204a092c3288341078a0c7c01c863d048a0894812824d0cce101c014801f002e0c3c1898fc3011e079c0bd43419dbe276c41583a32412214c1fa8383070e0d044b1899b148a0b9413a82731ab108961e280390c7a101c30285fd0cfe00e42048225213e0c7c1e2863d048a40b4329806b049619440208629049a199c00b860f004a1bdc38b85f305362a6498884c3104e09b4139810122563c14369820b01aa428c16e86b522b5089601c831f078a18f41228409205a194c035824d0cce092c32886650cbe20647a288bd044a3b7c44e8293061e4c5c7e84667a07a1024824466584ea08f232fc275219500e618f80392052091484583c50cca415a01cc3c520ae199c800831f20fe197c08f803908c63bfa334d205057d199e1e29057063e092c8458665883e41fa32fc017080e007c047831e8ca30f147fc80028c8309cc787463d8c7a4184206909c8c7b104c204906c8be7428420490708bdb17342c445eb948a1ed42afcdc914950c7e18f855e8b0b010435045618c1618142fe860f0ac2287c5168a2a8ac315843db87b51471158651f87b9149d157e1e2855f1cfe3a2c2048e948abf0f142af84150842415a2afc3c520c2103c83f44eb8b4644c2268c5c714d10c7e18f83c509a100e608f811d1dfe00e47a044d5884e35e2268c4d11cf6104473e44d1883a102c744431f884a0c7a267c389041e340c86b447788ee361a242c01f002e023a23bc0af0df911361e291ec81e30f1c2e980f08897201444c84da81e303c4249437f878e280425185d119ae28ca194c7890b92435218fc3c50856106482a430d89ae0f6a17cc04315150b9e341868705650b862fb86010d8d0b361eb85eb0d3d0976341825d0d850a5e2d2920c852b317c3da8c5c83f31c1432041e18a9e178a0d5c4a518e506a62a58f6a82c7043c02e866e816f186c05b890d21f617b43324127a1f2177204ac78b0f12197c195877680ab004c0078329030100c60fc90f0805f00bc11d931a805f4c740178095197600c46ca84271b32049c46290fb00a9049e30d91e680ab0254017931d197600c46ca8427263611dc6d58163099a232c9018035016e34f402882f902b2056c0948d5b00b6070c040810f19e500c604a8d9900aa4c7404a8cbb263600bc124805f006211146ce8713022a0b82018cd9d08ee36ac30c841b00be4c5402a88e50f7e04546d488c31196196c8bf92031b5e19440408d5b006234f417c84f323950256017931d012a4c6c3248127118622f46c08cad03c245fc0d48ce1241632d4661806b0fd606aa0f0cedf198506a60d4830f065a0c3465a41a98f161e2486f8cc315223362093c095263a4c6c0178649024e199c30c847719b9049e3898cca812b00bc04a81270836017441f4127812a22f4461802f0c924c6c3c587870fea049c98f842d1ed1058e30d842709d5049e6e8842d05cd02560178095085a106c6e84095a6361e2c3c387f500ba00bc0f08d810c92495418782970526157c4659203024e00d404a930d1a6604046f188cf1fe635ca093c1e1118623ec6dd409580ba4c6c01781e10abe232c9018905118a43ec46888c91b9a0a5c14a8d810c9249541cb81f9067a1dfc1de8035135613ac05b84d5099e134498681a9022a0aec15b8095117e0b3439287370e761a74093844d22ae058c3f08484824f19a4237835311160dfc40581ba812b4c6c01781e10abe232c9018035261a045446290fb09a201746e684eb099e135405b89ab077a24148d88297052a2a646c0864924aa07e419e85f3089618f4334868f0d22213c3a082cb063e482c0cf87f9012a049c8ab431f840a00bc14b931b052a0cf4324805d24aa) (ReplayFast.packedGroup 6 0x1bdc00b83c500be007c20384590052040408f811b0882016484290671e963a6c15c8065006a02043ec87d721f622f4437875d000608fc8184059878a035411f800300b203c473e8e4122b221ba078c64b0066464202cc3c520aa3a2479f886f008201648cd40d5878a035482a8e89204e3cfc01a864d00c64c3414d84ee81ab0f1406a80f11c820a8c73840f1806a475206ad02305463cf200fc01f13dd00e601480d4803f005c01c805f0052007c06ac11b0929007e00f8039002e0bd4514860b0c0a17f41e383c5125e23142d88385256a234c452401f802e00e402f801f03b9017e1e383c5090619bc1e9403985ea28a43fa8017004b4bfc1bf401785ea28a4014860b0bfa0f1c2e98017121a124424a80f10ba2172c06e802500be1b2c2828557007226244f189f512e2254488f87ec80bf0bd451485d3002e0094014871c804b18f43344017878a121406a9065210600942e98017049a3a6420789ee802f0f1424280d520ca058c00180410c52420c01285d3042a091474c840f00be1bec00b84e91e11085624280d5078a41940b180030c5200a48579083205e01ac10a8a99104e44ac29985e51e11085612781638052121406a90af2106192c1e29065004a174c11f824b205e3a6414d840f006a26a40b180170562046c78440d585ea182c2fe86cb0ba627bc01c84850002134444e85570b960f22012c60b0bfa009427586c6804b12142e98029078a420c8579065214e10342758214802f278c4c48017004a03548ec891e890b1a3c014871d0d1e00a42af84848bcb480424a45d38c1617f42e986c705ea00a42af86668ba719f4275455fa4ea402a274c11b002e0094274812089d700a438f44e983da0362268c7870f120bd41bf8a28865300bc13a8002863f104c2168e7a85eb1344014c029145207c40148a2905ea168c19484eb0d720f141e3848303e643da17aca010ba60c7c0148a2909d2182c2fe8017078a00942f085df03e6034c2af86cb23c6435417a80b5015e244217ac3c505ea34342308cf88ba70c7c0148a2909d2005c01285e10bbe07cc06989090abe25a430585fd078a1b2c4a391e30d3602c468690d48abf007c00490d5089b0d741b7802f050d0c7e0148a2909d2177c2f08329003e005c01287871db6435406c8008856b12f40a082b510b10bd62748cff1a0217842ef90d480530c7c2eb82f503ea0bd42af87b5063e113419485d70052007c1e380250a0a24f44be885501fe26f424980df0b96232217ac3290bd61b940f183a7035e174c18f85d70652182c014860f004a1e1c1c390d50b560bd435b8dfd04d64a3c1b842f5870e1e1c18f85e50bae0ca400b930505ea46ec6fe82fb10f10bd618f85d70c16009413583711bfa0bd461f431f83ce0ca43fa837f065217942af85bb089a1f842eb83c50a0a258c4bc884f0a6e0c7c2a189ef141a10f42d587172015213e2ee882d116a274486281b722ce276a3f0c5d7109e14143f0444d8bca113450084a51269243649284a50956278a226c5e50652280424e844d13dd24160ad81c88abf157c19441b7870206da434c0af0cbf150c32f48558dca0ca23bfc5bb1059194613a82068bcb0ca4261c6510bd50dfe52587b514890ca61e383c509861e241bf83290b5e4adc347885486530ca4333437f89860ca42f2837f1451031e1e383c5018d1dee08d80088d0344a43d6466f8c1617f448686c6890b121451c899d0d322812333c5611451179626186670ba21794514866f0ac31a042b08a388d031ee451946678cce03c426186f309860ca43bd8a290a6e1a044b189790b2616f42ee46818ba20f1c24980dd116a43144db8979073a3b62333c93509861bcc4db82bb146515863dc8a448653130c3bd83290bc21dfa194c5c9078e124c00f8667023617840048328898728cc26186050c161bd414985fd078e15842e385a309d6124c34782ab000243543c386c504da1c5401783c51b3a4c646df8dd10006194c020862910d1158651487b70d020404261856112aa0af44d146818c0a182c37a83c7126a03cc24985c7145215f63db8a4a898715f4261463d895212744fd457d8c16181431e857d0ada1bd43c3860b0bfa00a430783a5070e402c363826106e24a3c1dd463d8c0a182c37a83c7092603cc3c3863d21aa1694337890503e90f261e383c50792002c2738680933700bc1b7835d051125561e383c50b62033c2414905878e174c07e84928ef72554080899b078a241421e843f048a093452583c70792199c2e883a90966124c1dd81d506ae4bac19a877a933713a451487b7146525564aa8904931f0d241dd4955878a10fc0468934925f182c2fe83c7078a43dc24183d3121b16bc3624561878e0f142b085af07fe43dc24140c78b62031a482c03913dd23ee0c98f5a91cb164c41648d986ee2b4a464c17d143605a479048c5918a24bc25589ea918b12bc254891e91872a542518a8e914b0f1445290bd081a22fe20d8e7c914b0f1482a84d521012276203855900712156000885490f30e4438386b724b230fa3bfc1af0efd21862a185dd114a36c2429c40f1e7d213e2c8858f140920fe0a287e8905b17744529006905720342ee47ff873a4c023fbc16d15a51fd61e38cde8fd7029497947e18b26163c4aa47df9466266c15e89348f871bd424a47bf876e0dc234eccbf0775)) (q (ReplayFast.packedGroup 6 0x48d44cb422586fe203c1d18d0b13ad0366013801502aa17fc0ff861103fa008c14c8f71203e24f43ab92ff01b23f841398ee88383050c0e041859aba200200bc997002e0dfc1d483a3074a0e9c1ca89cd148e25d44eb89b306ea1e0c0d382cb04b648d4041880f100229fc49881ed12be1f7415c89fd25fe28ba00bc37f132e005c9578a41002e0ea41d183a5074e25d40d389d70f021cdc30886070eee1cd41ca81ff003a009c4e68a4713660b2c91a880f078a28941128185142a05bc3b28a7305323ee2112c5a906ca0d8c25f823f0b8a0c2200bc3a9074624d439b836506c6005c5208965044a28924b2c88f10e23f942e383d389ca49ca112c3a90789005e49a82250e6e1cd430686070bfe184400b83d3144a08fc52086110c0e1ddc4fe869b00c2291c4eb8765142924d639b85a1090328941e9c3c51481089639b8735044a0f744f383d30afe140c0e18480844b1cdc30886070eee29044fe869b00c2291c4eb8765142a152c3da8225144910e62a7926a86ff0dfc21c8789126a0f14512493588721e1c52043c58f6a291a1bfc997126a10e400a802312d207cc0f880d106fe1a3c4b28931139a07f44af80ad1ab20f1467749658f0e274c49c8965015a04fc674493588720d744c744d386921ce221cc01504020074101802308720e1c4a2837100020024347886701b110e64cb84d30872080400e820306e206b44c4800888730e141c084d3087226242ff861103fa1d5c4be82771269262600a8023023e034249ac2751dcd134e26984390bfe0804308820306e20eec1a48757126a25f63c88a40926b009c0d6801502aa07f46aa8d9104ea24f239bc9351481120600a80270b520f74240857f0e6d24d64be89cc8873000486e84391269260e38884b892fb1cfc504493589a60e141c085ff0c220ee43ab893491eb167c47a8796926b257c5208739139a24d44be8a24926b18342ff8015003a07f44b481f3011e19f409f86c5126925f639c89310c0e17fc046867f0f6a053452349359ef23ea41728f6c8873000486e843909a707fc0fe83b9049d10e621c83b90e7110e61c28381126a093400a80230202034430685ff003a009c0fe808f02aa101c33e843b08721b1477d8ee51de63c3c2698ec692f30804101838325a24b241b846c18d820e449684971874e0e1c86e496b8c1a17fc10081fd227a1b0c147413d8706005410081fd004604f49684957827e255a4adc96512b61ecc4b54969802a009c0f88154925724ac06f89ae92c71d944974955859640524a8c5a10449252e0a081451295251e00a802301a20ffc89e4945835a1e1c1c990dc927b260c09f89448b931724829433586aa0cd249ac95f015a265a497c2cb23f515e6351892f224215b42bc90fd06b21a32497c35506c243f42b8868c924b184c8a541dd8eda07720b1c3ab04c20acc0d6838f06e20b5416b8163017e032c015491f84564512488d2ed1c3a39040878eb6921b01cc4754909953a29d453c869514f923c64788e611f76064c7ac48f191e239340c68f7491e306240c38e7691c3058454940198032003c06948d38b9647aa464ce6b1b0923162de85930a8e20b245dc7810b2e215a452c59d028206ec1e68807100a220c44c856788d6159c26d489d8b2a3802442c76d0ece13ea43cc5bd19711f7e85b87df0a15058e130816290df09848858163855a436c0b1828690ab098405f80f71ff920a62e48828909f441c5db484b9dae0742413c38d0f391fd63d6875522411c0e2cc81470e051f860b48d7e8fbf226440847d98dda1b9c27d428384fe0a0c1b847d78cae1cbc27d47b1a1b247ba3cfc4130962464c90e47558cb643f4341815c8df716f494f85dc892f174422a86e7092d1a960278a6507ee18e43d04017802e4ac234ec01715a919be00b884a8293005c0a44669802e488a333c0171ecd193600b8dc68c97005c4784645802e3542321c0171b2518f600b8cb68c53005c45d4617802e2382134c01704d1184e00b898a8c1f005c6a54301802e0c02305c0171f6d181600b86168bfb005c8ba45eb802e44b22f2c0170d49174e00b91268afb005c88740bb802e02ea2b0c017235d157e00b91a48a67005c8b24505802e1e7a0aec01702b913ee00b86128057005c01544ef87021a72275c11d03aa34b2274c1f503aa14d2268c04907e1130e32286431c35039608680e4890b12142618b690d2a2dba261c69b0d2e2fda242cbfb16e61a6460a43c9802e4a946a143c78f161e1c31c8754878b0ba46744329865237ca1bfc02f078a0dfc6c643c584ea09cc686437f84ee33ba17ac6570ee90a8e0229178847f12fc2a484fa837705040dd4215802e0a341448097222107761d487b0818b0d9c1ac8302817b005c05e80c482c7005c31b8d4a8153005c054800881e3004c8f84029805203c478284611df103c6232846720c100a684f8f0f08c641ba00fc8991109005e00b82f5145200a47f8801e80b30e8c02c40d586864512063c3a923fd00961d290ea802f0bd45148025002e00a46d2405f86f636c202cc343106100e61d0850a804b17ac2b0401f8afa28ca00bc01705ea28a4261801f005226547f882f51452007c3db89a2803f00a400b83c70922174400f82f514520094519401f802e0bd4514801f095e00e406389348073005c37b805f007224ba00fc6f70fbe) (q (ReplayFast.packedGroup 6 0x11a44a3c01f09b1247624f84a71239250e2d285e2927b1cdc4518518925f220c23849258b3e0ef41e1814108961f4245dc89509b122167948db08feb0ef41e18884839b07ac0e689768f4f07ac0f889428abb04f44a041cd839a169449241cd839a290c21c8a17141617040d383c3078214f445d855c839b1fd452187810b8a178c2b7858b25d6057c0e683a10b8624e20e6c7f50f4e0f240e68a108f4f17142f188eb0ade47bc2b88d3b125e1b9c3d3811d0c5210fc3178444839b1fd42e285e311d603742b792eb02be169c52189610fa2200486281cd073a26d48838a489273069c1e183c10ad6205c0e8455d91461572498c907197225243799036925f49ac88387c70ade25ca083c1a707860f042b588171016074c08381be9257167c2cd8952924b1fd493548e187860efc0b785191152205c48a47f58a9a14dc50b87f510de04f452448858282136a437c5c10aba22a440b80388feb15342a787f5142e14dc2e0886f110a283c2cf88af83e22562442c1a707860f0445d859903e2259a437c5c10aba22a440b81a70e6e0d3c28547f58a9a1fd42e08a168feb228c29b8a170abb0f0c1df81690a31138e2e78f1689bf137c2ae84e28fb3058455a42d584c20d5c16a828921b6013400e47558b5a07f4281474391563494497473787820f0c42b46c18b4a1e8234fcc0d19021cfc64c42918c5a195c393832d12a20a443ad92150b5618f20b5c04b02d6055a070c3ab068e038234ec6b921e91a161d483870b5e1912337c8e117dd19a63348c550f723182334c7b70f66314a333c5c724bd126e341849a84470a64031822284170ba43a1820a8c9b18cc3428026802b0054437464b802a25a2322c0150fe9190e00a892a8c7b005449c4629802a24f2309c0151249184600a87d88c1700544424605802a1d520b1c01502c5085600a8214817b005405e45ff802a1a722fec01525b517ae00a8a568bcb00543374149802a05222e9c015129515f600a86688af700543334533802a1932294c0150c95141600a864489f700543214481802a18f223fc0150c510dfe00a8612847f00543054225802a1812103c0150bf9080e00a85ea840300542f241ff802a174a0fec0150af902ee00a80ba83b70054457415d802a14ca09ec0150a0900ae00a815c804f005427d401d802a00aa00bc5290f39005600b826d12ea0e0c9688027003a07cc4a3813d12d60dfc22c847f08fa101c0fe81db077615ec1a485e30a9e00520fec01707064b444ba8027003a07cc4a3813d12d611fc1bf868f00021b044ad81eb014a48240ff81fd074a0edc11f8251049e1a7c21d84790bc620042db90c51261007600b838325a21a3c00086c112ea07fc100820303fa0074240811f06060edc1274027802e0e0c968868f00021b040f681f1003b007424040158bfe18443ab8015004e05540fe82250e6e3dbc1038f8892eb08040fe9289002d24c64ba916713ad07862d081e0803b0074498498b84261b624c4c5a124d50bee38f86830e41011e12a804704a10bde17d82f693030b54808497d89821f9a4bcc56f235a25ce47588cf0a5925c61c992dc8303004c007818092d306c405d92fa90df0eac13082ad046a1e1c1c8886f017606c48d1486f87221e1c1d5826125f64524437430d9eee061c73c4283805e0a0a0ddc599037500fe01f830c89ab107c26a496587564a6221cc5a10871257e02e8a988faf080c3eb49578706367a06ac3a301a9254631691da92971e1c5f6432187560c8234ec64b0d390b461b482d08e5718ac39542fd835a0bf21fac3a307e925161cc8d128c870ebc321493fa2e606ca49ec5cd110a1eb249cc5cd12570e1c1d487f4923f0b5c39948f3897e152c97548e98f0e493a464c5cb20351bf60648cf08d830804101878907520dc234fc13d12720aec51a43038f0e48b211fc9b9135e1ecc4df41db92f2005a011c3910d3d00763c3801712f208fc00b8391123e04040fe802311920edc1d283a311d223cc36081db000e08e4181893d02020aec013801d02f631044b9892b0dfa272249ec3a5137e1edc4d7423f8752005c1c8823f123e040449e41db803a008c0ed80fe927b25140fa492b925625ca49ac37707d5247e0f88101128e23ce10081fd070e0a1c00b48c9835e1e1c4b84389827e2322181c20303fa0e2418147c3a44a23ca39cc4bd0e051a1e1a2891e8c1b1d7c8f746078b7a459a11fc1af047d134e2d7921a879315244a843c5815a06e21dac43f049a10f21bfc6070bfe07fc00a801d03fa023c33f8252847f1e241da90dc844b252c4ab89c481b316cc3434017802e0d241bf80170752005400e84d3254a0364112867d011e07cc240422586fe005c2ff92a509a60e941d483a70c1a181c00e80230dea19fc04680ff09290366952801709a607f41bf835504060c0c18283a90c0e0e941d3860d002a007401380230ea2055c0f680ff011e19f43e1401786fe0e9c4ba822506fe0ea41d289bf133e005c11f82b9147603641db860d0c221ce408e83c881b30ea41d289bf133e0ae451d89d50746277419f8167004e00741d3817b076e07b406c8f1e847f26fc15b893e844b005c1bf83a5044a26041d183a5134e26943c181a702ce08fc40790d2847f0e8c1d289a7067e0b2c1ba839510860bb43f1422586fe0e8c11289d7072a27343c181a70596) (ReplayFast.packedGroup 6 0x41c52489ff077e202c3ee8da5133115e62bc8ff10c03292443781cc8af318043048147039a4bfc1018579260a402c39a85710b561a34132888b0f3216ec440488b8de60732440c107039a164c0d283bd07860f043cc878310b222ec5054799820e07342c983bd0786281c50889a109b23ca43ee438b870e179200fc1cd003e176c2fc85f7020e164c1de83c1028e0e1c2f28a0b069e4c1434786bd0d7626641c589fe869f041c0e685930e6a07fc1a789ce828f227c445401f803e227c00f85f90bee0e1c28b85e503fe051c505401f8bf217dc44583870bca282c00f930503fe051e0a389ce803f17e444585f7070e17945058799020e1af435d899913fe02d40a0801e8f3322043cc888b839a290c3dc8a308f3322040e683871462128c3cc89fe91030734440849d113e1abc445489f913e290a440c89f1102290a44fc1cd0f6a3724524488b93da19dc39048818bf217dc08383c3070e4bfc28b85e50e6a07fc4fb870313851e662d786bb21f9145e357930488d316ac0ae8798877f041c0e68593034a0f0c1e087830b7615aa1c5caa108d1049e08381cd0b260f0c1df81270a2d05be0e685b907860efc0b74147839a041c8bb8147100a22641c5487f816a24bc403487b889e45aa1a7c34f113e202c8bb47378daa15e2270c4bf0baa14d21a7c107077a0f0c0a384e0820f041c1a78a268abb113c69d451d8b9e081c0ef416f82de24548b0851c869f25841a7855d0de51a9673e81091e7915762ae8a43069e157443d87370b761e0c1de83c3078223a44ff858f0bb63f7c34781e308d225dc352888090f714fc50b47378a7e290c524887b142d1bce2a18a0a8abb1ed42ae85bd0f0216440d38737101e1ee437988791492372488389b08ea3285c29c8a0a869f0d3c0e687b50ea11fd62d684bf0fe91d461a781cd12c2290c0f189770ea24bfc437c7b714611d464ff81a70b761e0c1e183c10b1e216445a85dd094a1bce0f6893287170ef41e1858d09b505461198026827712fc2d6886f0ea243440a8838b0276140a1a7c9610de60d3c5218a490b6618f243dc5ad0c79077636d81dc90df16cc25f875102a21fd62a584fe869f0d3c50b47a78b66075a379ca49039a1ee46e48a308d4b069c42c434f92c20d3c0b4855c869f07341a789610abb078c4bb44778b56190a218c5d50d090d3e1df83c30b7214644548817034e07441a7893d0b16163c2c8843088d71744342443183a20e7486981cf149203740eb89bb1406174488e41d78ba2190a0e6c107144d048e1c985b30d4a036402981d707ee18d44b8401f877a0f0c1e0801e820f048c08381cd07860efc0f88431143a27cc0f581f312fe25042e081690a82146445388a910fe205c4b481cf130a128425680dd1382281c51e85c7203510c60f5897710521d7c09e8107039a0f0c2188a19132e05a4288839d220e26ea218c1f308e6041c21889291b921bcc50982bb135910c60f988290ebe17043c081a707860efc1e081690a3a228c4548857102e167c4984123820e07344f68a1712e621bc0f58976820f07cc218846b0b3a069409181070a9214dc1de83c30782249c0f581411216136c44a889f10161f446d8893b069a25442ae446b8862048c08385490a6e0ef41e181f31246249c2cc814109b6227c40587d100be24ec1ff890e803f1654235801f09b510c609181f103e6241a091c1070a9214dc09184310fea21ec4fb896910fa225c23b87a690f71fd421881070a9214dc43d896910fa217c45783bd078202bc2ce846a90f721ec44d81f108ee258243dc7f50862041c29b89748feb10c409181070a9214dc0e689e113ca1fd443d89f08feb16540838537077a0f0c1e08865052e1a3c39a89488863048c08081cd08621fd44f0891d13d11fd625084ad13f110c60e681070a92048c21886f70fea222c2508a0303e23b6c4a9898d08ee3ca402f488b8246041c29b81cd077a0f0c1e089e113e2252c2ca8865052e02c43478735128e11c23fac1cd020e152409184310a6e1fd443dc92503e2253a3fac1cd020e152409184310a6e128449287a783e2254a218c95b13ed048e08385491416041c29b8431124a10c40838537039a11dc44d889f10fe202c52189ed25fe25a41ff805f024511de2cc81070a6e1fd2218c1f112c1048e4c984ad130d041e4ca85c5039a0f0c1e0892d03e210c42f181f30792162c2d281eb08ee0694083890b1282249c49d85c30f06048c3e84107894225bc4f889f31fda170c1d0837d020d11de4b5894e886324b44ca83c3078210c40f581f3120e242c4a081a50b3a170c1d0878310b224e44008167115624640db8916886324b44ca85c503d611644a1892b086225b423b8a4c8863116449583bd07860f043c18431034a02bc23588811116216440585c308f225ea218c783039a0ef41e183bf07821e9c4a781a70b8601fc42c887b086226242a28958925b265422c81cd027a07cc0f8892b125a24744998a4308ee2582496c1cd12ba259c6e4892c92cf12846e489e892bb04f422c892b1b9228dc496895d08ef0ef41e08476925724ac4b3859d140524f61e183bf127924fe0d9893f133b03bc3bd4997943215044f84995911e27fa4bac87f12d125ce2a08a1692d712844834969877a0efc03f843092b712844f249518b8621624a5c1cd13d227c476d89869293)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27463c586ad1335273e32a8d3a939b1ab4657449b80ea01b412a43e787ce46ec31a849a87cf013c1f384f88bef17dc882491d87060e9c80c817105b624724e4c1d503e9271607e81f493870e94130838321ea26c417386c293833c840828ed0904706c441144f989f20a2a4dfc20f16f6435a4dec01911cd26ae2e592f9092a15fc6cb89ab0a6926ee5dd8183175d20ae2de882b10f126e65e287b5178526de0e188f0936b3e5c74a81871fa1126e24d86c2936746ac37a415ba4ee00440ad49b1851a18dc14349af8b02444c1b849ad8b22163c5e549aba2f209524d4c4c5222632f401349a7859604fc91949a5885e108c73e48618b2621824d1c5470df526862a186088c23036c25987670c21267e21e8049088926662e69052932f114c24049138ade244a4cac5cb132714a492f43e3843a19dc1f1498d808646ea4c4c65708891f262e587c892cf0e442b784c50f3a259c87e49878c6219fa4c2c04d236d25ee0ba897a92ff01248a6496d92da2a9a4bdc47f0181114e0d88f1c8183114c060801c92ef02cc52c813f150d25d6222843f0c5e0fda4b9c073222d25c686c853492df1aac795897092a7254c5a541ab895e06aa0bcc17902e600724b6cabd0e7e2a22193d135064e1fd245fc543154d1ab635f86ad004d114e229801c840f42f426a88bf20a9028e0ba82070ac2028a4b5c47f098e4baa482c56f098e2412229c56108a525a6130838e924b1314399438f871e347205fc0bf1249259e35e875a92c31adc86d495d8a86321a4adcc7718ba0f34642495984c20a1a4a9c73f1669254655e87b9156d253e5ae87b916b5252e55f89498f6a2af24a3cb5f12831ed45ae4931953e128c55b491d8ac20dc2322c64515821ee455d46458f6a1edc55c4325864a37242eb88a30d4216ac498838702560ffc48e8aaf162231ac48384a50c8a17742dd8c90864b04ac79283251271241e1a48dfc864b0e9c0d788a3070e1e1c25980db0cb6241c130832512ad20a68038c0a8c8b22dc4018935181516de11282ae8257228c32285b310b61a8497f81f103c606b41c38787241220a46cf834902564b842db893c8257191445183871052367c1a483a5241216cc42d86a103e2078c0d6878701b204ac1b885b784b2372464485b716a2302c5c98c371922069c8b3837505960e643c18e0e927b0edc1a48ee29053228c32285b30d4220a455741d783ae24e249dc65504a919160f88aaf0c8a0ea449c80068c8b07c445185b30c8a322449ccc8d0f6e3242499cf05020a3d12322c3870ba21912498cdff191124be6ee8fe4925b1d3c3a48203125714a4494c6710e3d249e7868ef709ae3b020a4c74903fe14a48678495240201b424880d908ae0522299c44f0e5214ca492c0cb003924762c9858f15f9246635e86ab004d245e1d58fe2921f162439884ca85f30be48db45b78b6e414c5a9490b9b86361a481c903016202bc56b4903970a02b457e48e98f72001a45dc7791205228e2398c8e913f1b9448d871e803f1e2c8a4400d9032007c00647c5803e1f123e5c01f0f951366052887088e7228c23983c109b222ec4874227844e05f226cc3c11622243c2398aaf09b220a648e8b9289b307ac55783830d7237245a88871014a11e44009209218a13623f3c4e50fcd11ce485889f0782243c5578b1103d6168c3c4847310521bb437388e916a2245c27d83df1fca1afc6468bd505722e4a48bc44f0b8e168c53885eb0436029423c8801218a2f5448c8c3691d30f044878aaf162207ac44785c70b4615545a888e909f618841f48fe50d7e245a474c4730dce1bb44148789089e171c2d18a710bd6086c0528479100243144748bd3123230d2491c8711ea6449248bcdd923d5243e635890f07822c4448b8aaf1b0e200486281eb0b920e94372871f0e3a18ac5a8891b0d960b9c06e87ed1921246e4ab82430049245e6358aaf1b0e200486281eb1b9224745a8891b122d247615b8bd4923717d426cc4d918722f5c48cc3991235245e5b18a7f1729243e483890ba20e227a483caaf191a23a615d8bd491c3165c39f876291771b94333488190e222048924325864a44323f8c7f1022d229605784a10a8a2292457c3991153059c453c1412605228e0f883c0913f32343d98c9091171fb40e3c1c7022d22060088f5290df1ae40678caa90b31ae46554833819e21ea3ccc7b519211d466049007161d0ef61de8c928e33490480343c18e322abc1e080068e330f04379cc8f0d1b1ee4646460982ce1bea1e0c3c11b923242300c6e50049136653f8d0b17650f0e10790d7038613ba1e0c3bd19110efe0b38c36877b1ed4647434f80b2474c06a42d5847e0b520e6d29d0fb9060e94a916682df1c1c35b8d8f0e9214a42ff86710e31051e302852a824f18e41f741078ba211da00fc107039a164c1e083c3003e29242dd81a50f06216444a83bf1016051c30092ff13fe0ef43ee89990d421c1c2d5873514161bcc26c401f82de007c3708a30803f0ea40b78147003e073409389770b7a18443018609071618a45058751142e0d3c470920d13b20dfc0c14127875205bc0a3801f039a175421884b308ee27fc3af888b0946049c3098a16824f07342dc81268c271b9c31445798ebe20ca0b7c01f0af21a3430083a901b61ea431486130ebe25dc50b816f13b11a366e4814725fe) (ReplayFast.packedGroup 6 0xa461d4861284f3022406585d70706241c9048dfd0b9607d41db81df04f2195412482910d0618ac30886f4852319540af828904ca1bd43d6875f05221e6c502427985b600641c1920904f20f5614289e085b7172c12f8457092509e617880190706241c9048dfd13fe266c13c81f5076e0bf47fd891d05b6013465e8d9704a50bf630883d513ad09e602189d88113032c2eb82fd04f21c5c044427987060a341458361042213b2044c2fd0dee0e0c2eb80cb1bfa24440fa83b70482091c27c80a313a60124001882f1d6e3d1c79f8f3d04f210340444791815e3bda17ec5d70706032c6fe82fd0caa09244fc828706c2099431486f489f30e0c123808b050e0d84276c0a303e90bf606585d70706241c9048dfd0b9609b448881f5076e090412381df01460a1c145815f0092022c13288c3000609fc35e86291ff623ac3ce8a0f0eb509fe12e92a90f5a1d7c501412f8746007a065c12f0dba33b46e481e30b961b3c1c1920904fe032c4a382fd0cfa19e438b83f30bfe13144e984ed041e09241dd81c503860e5432884f90eaf175c8a0852b02be14dc37d46518b22163c63b44ed870648244e981e3128e02942e586cf0f5e0cf41a481c50386131400184ed09f31d7c393850306a113b62de85d7228214ac0af853709f226b44dc85dd22aa13b227cc0df038e20ac7a48f3d00fe163c32842fd825e09fc17e84f5850a1c8217ec1e3025e33b413f838324121b742e589ff00e20d24390823f05021e2c26284f505fa131406584f900360b6404786cd0a961ec227cc5cb1a8e14d227ac0710692094c88d83b7003601dc4f342fd8e5e1efa13fc12f13fe09fc38b891104960a2a13fc1e319da37244a385bd0706482436e86cf0e4208fc359891100f613d413f820f048e0eec1af839505fa1d7c3ab84a50bb623ac0e4813709f2204440a87fd11fe06743d2816718551d5e7fe89110d9e0d442d681c903fa015c043806f0fb627040b38bb901be3d1c79f88e31e7913d648882c700f616f43678383050e09441b3833d06920bf43af84f5094a176c47581c9026e068c3fc90c509f321e48b38bb089eb0a1c131891104da000c1a8814f0b5a283c0e483f3010e07f21a8c5bd18d20c7441585dd116a26ec47c83a10f490c764ae87b50a86321217ec78b124a1b342d69245039213d4942412f83c627fc1c1831d025e195490486f50f1a1a0c22a8fdf248a09f63ab894e825f0c747fd91d103c6172c4ff83832412437c17e80cb06a209744cd894f0b7a13e4107827d0eae12fc2d69245025e46ac94282470a9626aa3abc1ab0ead04be7fd85cb097e16b48d58d97025e09523abc5bd18d2281c2a185dd105622d45dc8d5d17c504be2e58383076e0dc44d7928f025e14d227cc31d04ba3fec1c1920921be47440f185cb0f5e0a2419e834904ca1d5c37a81c3230e01ec3d890d90a6e14d40af901d03421fd43fe8c69117206ac2ee4351870648240f185cb10b63f7c142860f04a2094c1a4875b0f6243642a5901d0a690bf62e589111ff60e0c90490df23a2078c163835110b6036417e820f0eb613d450542fd81b2216c143825106c20bf493c8a0a86a347441c1825d09f20a34123930a863b0e0c2e586ed07521eb437385d30c521d7c1dd87c703c60d2410989dd063a19ec87289f90c56070c001894f1426037c7a68f491e360aec3c882e918290c760f187c70b960ea43d6875f07061bb437385d307760d244ee862904260cf4367894f12660294509839d10f2037c0e3881310220aec03d8837109a31041298221054a0d4418e4a138b7a2ee40c18bac838f21e406f81c692671f1c49982c7122124ce1d486e70c52084c14586350706172c3d683bb06921bb42e981e30f8e1d7c4ee833d04da094c03d89329423150c37d4933929e16f40018a0f18d224cc475843d039214dc09b85dd1b6622e2507c4cd105e3cfc79e92971e8d20be0828eeb1dfa3bdc783840d105d24ce2eb929b0ab224ca4eec4af094a2d1462089dd0b7a060a434d2bf194231cc58c8869190528365f087b917bd282e298852b23e612fc4824a09a1fa1e6c2d590ec940f32143dc8c82940b4aa4501ca050f722f7c6208c1314062c62502cbe1163e310c60c8a03872e1d0a172c2e518c9265e2e5848d132d0b5611a82d501520dc20b1c2bf046a058a4c2c26107062612060c2bf045a0302500c073223127fe000821b04131a3c10442d78b960e941308383135e16244fe80fb091a120416b802493fb172c8df82bf0de2494492e853485af271c4fe42d585ae08dc16a49fda232372c29a49fb8f0e16ac43a45ed8f1217b22c6c58f0b1a319a434c5bb10d114762c9865e814740640b8851d08ae028a4fcc62b231127de1b381350ac127d679c81051ddd27ce0848f4c93e3195c94249ef8bf6438a189cf39021239da111c29906264c3c11149ed8422348a4f2c8cf135e27924f5c54b0b69261e4c3914093d3341c0fa4777898a1dda4b5c73d12d5279e1b889e5a4ce14d2062c20f018a435a4c3c40104aa195c4c3491f898a247a4f1cbdd135e14aa4c0c1731301247e3b5891e930f09544c3824e93c3094c8c3911a93bb2fec3dc8bf693b7467c143498d848e263414549d9848e46ea4ebc21304a5274e25284ab1895261687a8985051119a62eb866913a5275674a810f1e09274e62c87b518b5)) (q (ReplayFast.packedGroup 6 0xd24130848b237e1bac32e91070b9627fc19e83a503c60c540af82830f0e0e2c4f18537035621a43db8b21190e236460d428380ce441c1c1895706920afc120823b0506078c0d582430b9619441f384430a6e152c1a842838706019c15f89570476256436c89ff04c2122c1d28349135e08b412091bf0cba441c2eb88c30fb60d9c0fa8855017e070c0e289c712320c0414187550ab10d9e03382bf12ae09041c1823b0db209843ed88c312b2090c245910713fe078c17888eb25de081c49e879d0529071e36a827881f31ae490b406786ce0e0c90480670bae03e40e3927f11e607d41c18ad1019e056c274c3492616435a0e3c55d0b960e0c90483ff074e078c48388cf11e6056436681c7052213a429a90df1ff60a7435c873d08fd13a60d7855d098e26a423f865508f7022c1e1c3e10881071e1ef86bf042619ec31f40f986ce019c2eb80f92422071c4f440f986ce019c2e583832412175c1e1927f1a5a261c1a48d2d24ee00442e5848903ea2b44067815b01f200bc0d943c380ce0d9c2eb9265038f078c4e485cb038e450432d89d0838f113c2e584891e5a15641c19209119e071c14886bf12d50d9e469806684fb31e46528d871641050e5ad87b716bd03d613e8be280cf175c07a81f50706019c044c34926160f0a033c06701123c9c0a1427d8f6a2f820a1c089070648242eb80f503ea019c7ff836724fe172c479827d10b6259c8fe8534811303d41b38383241249fc06e80671ffe175c0fa814319da19444e9871f0e3a19cc11f84c525d614dc044428389fa0c74972414380ce3ffc1c1920913a6175c07a81f513fe050c3c38fdf10b60d9c93f801124ee34b42e58d1b130e0edc49e8283050203e20a1c94f0ca219a42a3882b141903d60f185d70706241c904836703aa03d41d385cf00ce3ffc79389d308f64aa41ea814304b20e0c483920913fe0eec38f871d049219cc143823f05e21e2c4f2837088f73ffc35087070da615bc2ac91fd0a5d0ed63da861086cf019c24a40f9850e158403a914104a6195c4fc867e81eb078c27483a700ce1a0c80c80f504be03e41c183bb0bae241c123828706ce0ed404588f308fe056480843b58706175c48380671ffe06ac0478045076a11ec3db85bb182631cc58c858f105911ee0d585ed163a31d423d8c168d07175c4e484948c271ddc29845b5983645bc59044e980ce078c24a81d500ce3ffc0d58383074e0eec2e789ff0bae241c2da84e904920ff41038c570f6e17b615d8be28b6b48247ff8d3b11e62ab485f9275132215fc95f85370a6a10048fe81a90f3a19ec3eb8b89028513a67ff92090bae4504200825316b243a21dac53715590d4630887b910d10b0633c802684bb1a0c32a87170de902264a385bd1056177445a90c50fda459c5dd406793fe022424685cb01ba1b3c1c185d72412019c03682c101160ed412e86dd0cfa1c8435b823f0f1613142c485b524ee05ec8b891c509d223cc29a90d7048e1d7c1dd8947072a16f41a881d3094a205447f87a518f116d62e581e313d625e2274d171238a0a1a12ec06d0706482424685cb1ff6437c12e83bb1bfa4c5c1b08365074e0f0c9228535238a241212ec38324123fec86f848d0b96091c1a4850109da097437a89fb21da259c42d84e8876b01b41c19209091a172c1d487ad05220eec98b88f30a0218d41da851f0bda184c35e85b48c270e0c0f181c522e226c2280c06d070634fc0f1898c85830224033806d070648242e585d71a5a023c0f18043042227b40228049120e272414582592282196c1608dc90d6e071c90a92a90a02274c29b81438c221ed45908be3034a050a308cb1f18321dfc65241438f021ed460d8c451642401c1658379072e050a160c5d70b9602241c180671a5a078c4e491410cb601b404789ed04b2084427680430516241c016920904da230c37a80030f460a4430a86bd22f620748cc9101058111ee057813f1d810b0623d8b19034a0b0223dc7b905762f82160c2c10f7631046098b19072e1e041be921f200d019e0448383241217c44ff848d0bae019c1dd8dfd04aa233c1b0836507520e9c1e1924502b6071c33e81ab11e1071e46786110ab21314975406781120e0c90485f100ce06a432a82490cf60a44276867d0de906a622284410352094a033c089070648242f889ff091a172c13685070bae184c12481c70e2e19e4294899b0516131417f8589119e11ec03392eb13a6156400184cd0f0a3a6473e86a5230219923c2c07f0f0a3dfc0c38fc0838f184c1248655069202241c192090be2172c1368507118619fc001861523a227e4315862d07521eb405282ff05121e6c467875f06ce4044409894f0e5e071c509481380ce11fc016917b103245fc352872f80fe18a2352ce8907ca39c2314cc570f723172309c089070648242f889ff0b96175c12982130522184c3908529076e233c141872f2281184e2eb8ffb0c23172c86f88cf22810bce5e0882b167d0b6e4cd838305e60eea13cc3a90c5108f63da8c768197150c63340898bae0e0c0658dfd04da4824044801904f21bdc6e486dd22360b6c33e8717049209348dd804f13a6000c475900b07aa4b942ac84cd0d4a08f43c2881d23320b043088e7105323902308c10910a50f562a3829485b70e0c90480cb011209e400c872105b60f52276c2651951) (q (ReplayFast.packedGroup 6 0x18462dd87b50f462c7c36c831d190a18440a082d70ff2200444a87dd115606ec5d28c19014a118c0db84df18861cd40b3819f067a26fa36cc7b5163e172c2dd87a3097e1cbc308849d052a152c36c472f897e172c2dd87b50f4614dc1ea86d9a5d647bc16b815f0ebe200486988ab102a306447f81b70f4a1b3c85d92750e3e34ec85f91170ce24b8c0ed91348c23184437d81b702ce310a36ac8e504f2147459a8b2d014a1adc67a46bf8e6a4c1235ecc790f8e30a2355c1ed16011a960f38b468d0f037447546839b922c82334c543171d197e0588ac28c7f071c35991de81771a545f04079824201e405d461d95be1f745b0460b90ea14a44f8871e8c030e743ab45ed8b5612fc87e91ef0d461814494802a8ba729743ee8a7885bf2cac3ee8aca85230a4405780b1159d0a4616f8a52835318f447582910b9a458c3e385f1023a06a2297c543179e2e3c15c8c828a03113c4e641ab835624c21f1c6b307c513f60d6924485230a447f844f986ee269a239c78f08e513de3c5897c87cf0e6c1f340678202019a276c39112c1138637b88e8864b028c19244a984c2122a24bc3ab0d0d00fe312803e888704044ff44018a7e21aa1f3c16d12c50e3e1c985d285031d1c3a6828086cf312c2548c72839f12540e7865b0f610d46050826a86031cdc1c682d503fe15bc3cd86af0406182c51042d787420b5a17ec13f26050bde2e5897082933f7c35186af0b661a8442d85cb0276048c0a442d78b96431447c81d303a203740af849521b21b3c6908534850723ac14142d5871a07fc3ce42bf9882268464142838b96125486c86050a690a06294849484ff363c30542798b1e02d432f4263871a1d3c3cd41c186f6069416581c0843f087c028804d01b102fe2e589fb1cdd02de88d86dd0929028e05180b70bae0e0c1d283bb0dca347c01280bf03e902de05180b7220e051a11dc26105a908b60bb877109c10826000820925f507262e591c125d5028e05181c90da602dc6e4894a839307240efc5d7011107260e480a3016e175c0ef81f519da252a0efc5d70392028c05b85cf12961adc4b392170ab2077c0bb852c83bf02dc2eb80a30392252c35b8707242e15644b385cf23fa14aa0e4cdc9014505d63db8ab6829f01241fb40a3816e028c0a3cab70f6e2afa051c5d70706051c6fe80a3016e07d44a883a90b96448437387ad0c161d9c3b6838324120ffc48c85010f3618b417e41478b96028c1c192090bae06b40f1927f029e12fc2d688f3018234b44c381471fbe216c1c585350d7a1d1c32b8f17080249e412982f70391051e0a3822c829f051c05183832412078c93f85d70112172c05b864512ce25bc2d9885b0a6a43b401540a38706175c0a78dfd076e053c2eb81f50706122405180891bfa08ec90480b70c8a1e1c24a85cb03be05c40ba83831ff624749478211011632f48c386f48477234c2e5838324121e241d487ad22421b9c13c81f50cf62f7417e826304be13e20a7c0a3028e172c1c1814f097e152c2d6852b045a181424a422d816e19120a7c5d7011202dc322885b21da073a0a3c5cb016e0e0c1d487ad22421db4373814681831e347f440a3816e028c1ff895081130e0c04489068147175c24480a30706172c06083bb1bfa0d841d4838f045a23ac86c82808183172c2eb8489014602dc1db8241049a03040fa823b04fe12fc0a785ad045a0a0624a865b136509fe96c88c30bae15647a2902d1306427211dc5cb016e0e0c3d684970eda051e2e989508183175c4618349067a172c05b92d900f60e0c90481e303be4bf44c680c102be051c0d087fd117217742dd8abe828f057c890847704fd028e2eb83830912028c1dd83a90b96125447590d923a23fec4d991ab0abe24ea051c5d7014607d41c185cb047612fc2d682811fbe216c35e86ab02ba1d1c24a8147230e49e46d34281816e254211dc5cb0bae028c0fa8349091202dc96c88c3070648242ac8deb12a216cc42d89670b1218f48fe92848147175c05b88c325b20d240f180c1076e173c0ef81710912028c4a8838324121e1c2d5900b0f3a0a0449e40a3870602dc0518211050e09944a8838b230e1252060c55902b20302116c08f00de45020e7d1730b96125447590d91365033e55d84a3154503064bb8f96816f0e0c0338957074a175c05b80c103ea180405fc61d04c208ec11689590db202fc4e3823e8183019c68f80b7816e019c4ab83a504c20e0c2eb915f018203f40fa8ad1019e25640178823090103061c1826122be439c1d291bf057e030432e823b138e13b401341c5a4761d7205bc067050603f407d910713fe255c1d282610706175c904834903ea25a424089c705ae073c1238241049a023c36c8959004a101c27b82ff038a15ec3fa89970c6a06ac6a48def1b7e37e450381450e2202da0e7c06713fe441c14183832412255c1a483a501fa175c0fa896905ae098424089c7135e03742e581ab0ca2253c2de8351060200946e591ef0a6a14dc0af85dd101a073a1a8c067220e06ac4ff8283070648244ab834901fa175c0fa896906a20b5e13083a501fa1e1c2d982d706050d4607e83a504c20e0c2eb872f07aa332c74a83710ab216b416b43018be215ec0d4c67b03510a0e033910713fe255c1d282610706122c1a489af050627f4977837085070e0c03382bf12ae) (ReplayFast.packedGroup 6 0x11dc36a839d039a0afc24e84a303522bda15fcaf313422c220e6c283073a16f43e386d500f2175c15f849d09460b6c1328609039a06a45bf46098352307a16dc63d0c762e7c34387dc857f173423b863f04ca0e743e382bf057214bc13fc60916ed09962e683a90f5a1db43b3863d0aea09fc48c826505b518fe3e385cd08ee175c31d839d0b7a0afc15c852f11ca2dc231dc5cd07521eb43b687670c7a15bc8b187c708ee2464982875b0c7618b431c828b023e278497b890d25d50a0e033828303ce2d7a141c6d500f2019c31f839d070e0a0c44481b712ba31140b386fb09463282141c39d0b7a306c4558801218a074c0e880dd02be0a0a36ac0790daa145e2e69163038e1abc6b585168dab079c03386d516bd1afe34786be8dab019c31f85bd00f2019c36a879b036e1ec662281cd174d1e6e2de87730f362dd40e68bea8f3716f445588010f0b43143bfd16718891dce1c392088dab01e403386a10e0e1adc36a87579b1e1d24294871c8eab30143a7c14110951b561ce8c1b0b7a22ac343c801218a1a1c0e9407980f21b5436ccc770f7231ca36ac07900ce372463c42f782be4c0a03cc07905ee195e0f3894e8bdb2e943dc8b9e85ef019c03c824f0b9a0ea43d6875f0f8e0bdc2a3c381131d0bde2de82f709fb30640c18c4285ef16f43dc8c410306304a127cca10f72329203cc079011b3724046414983ce2cb2046c1e7128d01e60338079011a07b46e4812f8b7a31140e68b20811b0e742de85d70f8e06dc0f68c1b164204bc3ee831d10022394862849d03a6074414a80dd02be125440f82f70ed614a433b87210c6a023497b407980ce01e427e824f029207b42a385cd1be1151e2de8b21188a459c4078803194a1f44643424f87022e9c0e4c3491b3505266e4839d188a059c0a482950a9612fc0e4820f0692023412744fd80f213f460d8547063a17b431fc1ed164117b62de813f0fd231122a3c1ed025d13f62de85cd07521eb4274875f16ee060c5b8412f964204bc60d44e98b9a18fc8b14079873a16f43e381b703da2c8460d812f115604fc18e8159100220144c090c50ffa074c0e880dd02be0bdc5d383a307060eec19e81a300f60cac03c412f873a16f44558801218a07440af88f325020a5424e88e480cf04bc0518067073f2a7c15b8b8a825f019c3db8c73025e079c1c38067168e0e7c2ed84e918ce13f45c592091852342c407880300be1aaa27ecc670b7633b435b8b01028213f46148d0b101e200c3f481bb17f2029467a44fd8b7606dc5fc874f200d13a60f38b47070e16ec4448bf903da2c0409f87e909c74824614439f80ce04bc0f38b470b760e7c63385430db10e7e0f38b47070e22245fc81ed160223144728c4b0a6e17b2097c7b518ee019e033812f01461edc3d18147062f0adc5cf42d58f6e1ed464f412f80ce0e7c3db87b50f46327c1c381e724122d6c6208d0b02ce203c401814918ae023416a8c83025e1f7445581bb173e304c05284e885ab12fc2d5854b23de1e744c49214829312744d1412f83da2c6204ec54311c9019e03381e300ce0e7c2dd8507013a33b40f68317025e151c25282b70cd220aa097cfdf0d5e1a8c42d85b319da0e140d68a6b117e04bc16a84e30df6052495944e382be059c54683a306861dcc418412f954e02fc3ad8a8908ae051413587e9025e2a3218bcfdf0d4633b43c385cb027613f41c586dd062e138c2a3c2b71659138e25282b710560cbe2a38f2717010c5e25f8a6b15120704942854b25661d5a0e0c75f0ee6060c546409d8f6a02740e081ed12910a961cf8783247102760f6832480cf0274033816f094a16ec18b8657054a0cbc15b8ada865f129428e82b7171d0a961c38787074e06bc44485ab13f60a9487e844906e21a3c237885f116e177429b84e3065e4a1232bc0670f6a070218bc1011e49070615b8ba482df02c40578ada813b0e7c3d187830bae05bc4a580a314f6297c3c3838704b61f741bd81a50faa0d4c16481c114d606bc1d385cf06e2027424a84930dae0d4204ec09d217e277a152c5ab13f603041a841c1839607d20b7c39f0b761e0c0f3816f12822b341c381a50c16403c5a586d5093a2cfc3aa8b2d04b61f741bd88010faa0d4c47c8835038206dc32b8b3d11d649d406e86cf054a0c5c3d241c1965a096c5a58387159a2cd40e08777a4122cf23aac6b7242d182e1c385ab21fa1e7435186af0e8e057429482818ce61c7a0b7c1e7073e16ec308838702de0a0458485430db2127457c860b036e2bcc685881511fe195c2b792750d9e1b7436b87a503fe1d7c28b8a21004d195e87e892d0f39182e584838715d605143f48601a4122bca140c7870b9612fc2d590fd0f3a1a3c35186af0e8e057400085290c161c7c2a5865715f21274300416f8b760a040b786d90e5e067e0cf87dd0e9f0b5c400419f870e2e3c0a082d70ff2200444a88ab03762dc423181b709be2ddc39a81670f3a1e6c0ce819f11d649d438b807b067a17c412a472f8e0e1adc39a871d0dba1b5c0ff82d7100222544558c01028206ec23184de82df16ec2a1929b05ae200480387dd180205bc33446d98b76177416b88b485030e1c3c385cb073e16ec25f88890da616ac87e879d0d1e1a8c357874702ba0a0400085290c16037438f854b03a6195c4078601100612743ee88ab16cd)))) (q (q (ReplayFast.packedGroup 6 0x3048838c788183030403c813b8f6e31ca060c0c100ce01e430e8a9f033e274a060c067133201e463c82870146019c03c85bb0f6a31dc09d81e301822c0463390c10a3904ee03380790f6a31dc14380a30bae07d442d8fdf0d461abc170813b0b190b8603c87b518ee175c143806703ea3f7c35786a3168e0e8442d80a305c230a409d816701961bea170c5d706060a1e033899900f2079c63c81ed05b616ec3da8c77168e0e8467b8c2922ce059c40786fb1006032c444811a827704ec10f80d882372c044558bf880f3046c252807903ce0a1c49842d583ce12944a5411b80ce01e40f1910703ce028c14381af0b1e051c12782d502362c844ae8367190d046e2dd87b702360a4216ac38713f616ac22a900b05c21792153c58f0ac629ea143c079235a019a060c1af0b5603041439008813b18d431c930480f3027403385d700f20a9c2e683b3133235f43d6894f0dd21bbc1c781f4854f01e40a1806700f2027405182678bae251c24481f5165a2d7c42d87351fbe1a8c35783871b3e0cf42d98787074a163c3c1920906922cf459a821f07360b2c1ba80d9201e2d2c3ad8145002e09642b4407980ce441c03c41c18692367a0a4c5d71742052203cc26700ce070404e80a30bae093c1c38d9f0692110c0fa85b300f109fe5d387b7173d093e16a824e84cf070403384a50b7a0274051858f0bae0a9c1c381f51b3e3f7c42d86af0d4609fc18e8349043e03644ae85dd0f0a22d206cc3a502ba0a1c36f867304a60ac4157806d2402099c0fe80d884ff0704033809d054e09fc05885d703ea216c39a8fdf0d461abc34783871b3e129405183a1063a0d2410f832f0eb647f4262839f0a6e47ba1cfc5bd0b1e177437d88b702ce217c44b8c31073e2fa2197c15d050e1b7c3398253056201ec06e888a84ff028c5d385d703ea3f7c351885b094a028c2c783a1063a2ddc13f816702ba1bec36f832e863b175c181c3f503e90a9e03381c1094a02742c78f25070a367c1fa82a7188a059c1cc86fb033e0f52153c4a50b7a163c3da83a11886059c37d8537063a12fc1a4860d09f909ee5d387b51749070604e814700ce02740e08067033e4aca0e0c58f0bae252c0fa8fdf0d4616f455f83a119ee2a340b386fb117e22241c5828715121b7c33981c10cc101e642d8fdf0c6601e413d4287845e0e2a132ca51016a2982074c0e901da007211dc02f047506a63ee8b9e813b07b4033809d0aca06a48838b5e83531e8c0a1409d80ce02742b28291220e2c820cfc67d054d027631d8067033e06a42ed809d0b7a019c3b991070f61046e5cf82791905027603385db0b7a163c08d809d0d0e0a1c8b3826511124314650895d116a128c2ee409d8b7a401c40090c522ce311462085cd08ee128c04e8c30850f163c60d8c1317d2173423b84a302ce0e645088c00823709841d2838707760cf43e381b7002a03b408d877b050e0c0c10282c90b69176e1d2838707760cf42c787b70bb633dc62045db9a16059c407881110061ff44558c131112320c2a192c0835306a4883824e833f16f44cc819f0bb6008c308c38724121ec22edc9991949067e2de858f0c22008c35e86bf111219a42ed819e8cd30e842de858f04fe1f7413c88011aba30c213fc66904fd1afe2c786a5100216f416b46bd8046163c0db86a510024314355c7ed01ba3d8a352c8ab0fba2dc2011c3871b3e008c35b82490e4118461d0858f0c211a1e622826517d118fe45587dd164513b600a811b09d90bf60b3839905f918ee03391070c3a1e3c3da824e8c3b019c2b2c0f31ec514be2de85dd11ca22d460d90c5036e1dfa176c3431e690afe1d2826121310a463db8b1883531edc64f406780ce2f2417685cd00ce163c30e863d08ee16cc31f81a9014614bc148856515c60afc5e745658946129454141a980ce0bb431f861d0c7a16cc2e684770f8e175c31d81a90a5e15940f38b308acb163c2de85650bb906a631f861d05da019c24e84a303522efa31dc2650c7518fe6e482ec8c3b0bb40338dc91419159645a88b7218a200c8b3861c873f11bc0a28db885db019c5e4858f00ce182407a839f01460e1c5f18a8516ca16ec252863f15c6078c42d8b310e6a0e841768bad11122f3c2a186fb02ce1592176c3a1034e1e0c1ba92091772342c165833f101e20541a9884305d918fe25283870fba09e44028bcf108a22242d58bad0f3a1cd490484f9177118265ef87b717c50e7e03381e703da03d41c38be315c62cc41cf8b650fba20048628d0b0acb48245dc439f874216ec3698bcf0a861cbc37d88e502ce2eb40db8bb880f30304363406780ce163c03c80a317160adc2c78a9e85b7163c2c98b0080f3019c2c785930d55019e03c80a300ce0e7a141cdc90db1019e03c806705060b6c15b863d0b66173423b80a30ac719a45c78adb06cf129405782bf828214740dd85650ac6201c402888311320afa16dc07900ce0a0c05182b71b9217b2141c2831b920ae455b42bf88de1afc26e4283814629ea033c06700f20afc15b8282857f019c03c8abe8507028c5d341cd8d36328a0a4cba909c22e8a03cc06700f205240e685170d7a0e5c35285cd08ee059c06586fb03520d9a0e6c06718f205260e6828300f21b542eb82bf05720b6c132814885b718ec0a442bf83ce2d6a0e6c2830b9a01e431e85b30f8e) (ReplayFast.packedGroup 6 0x200c4ab88ad03ea037411a89c313962bca067c07905da058c0ba8389094a033a1c4c067049e04bc7ef885b0c661b1c1cf8b530b1e177445a90c50286142c4568395073a0374173860882eb01e41768067025e0e7c2c7840103da06aa0b1c079049e0bb4033839f16a6163c0978163094a05d4067c1ed019d05d60f6817482c710042ee88b5218a050c3c3850b115a459c1ce80dd188a058c30442ed80ce01e4127839f16a60e2449c845d094632840a184a305d911762c7845d0bba22dc4018b210fba09fa22ec58f0803050c1f1c16907421bea1c4c0790286019c03c824f073e0e24033824f094624e41768ca087b304fc73542ed8072203c1d0858f16320bb498083bd99062224609439f8a7e24e21c4cb531272050c2c781690bba1bec45a88b706960e741d08399218a200c45680dd188a2c8430483eb002a051a179c39d0e9d01e66e48078856b0e1c39b90530dc60f642b6828100550ace5d688ab15c5099e0b687651a2d04be0f6812a811322640d282b480f301e40f1808900f2099c033812f072607b4159812a81b33f7c35180d910b50ace29f858f16be2afc0b4838884cf022403c806716a604bc42d87351fbe1abc34783930b1e07b4095853f056622243a4839f094a177445a88b7218a217c44b803904ce2d2c44e82f30a523c9a1cfc53f0f06163c5358aa7034e05a41d08039097a1bec40788170ad6225c7d542b38a7e019c5a9812f0b1e0acc25285dd077a22d2159c53f0b1e29ac5448169074200e437d880f2566225c91e83b5154d01e603c806701120acc64881e70b7214fc2c78ba716422afc3ee84a5260d0ace03c8067011204bc1598067025e175c1c381e7120e019c09783870a7e16ec1cf853f0b76163c52f8aeb094a177445a884907ce18021cfc0d700ce04bc2c785d70d4a430440188b70bba12949598a89076a04fc2a981591d850ace2dd8b9316220e1c0f3837b0fba2abc40284a510c2211463f85ab111248243ce8c0b186e1cd427c407980ce022409782b300f204bc5a9839f16410ed61c38400873f18445af407980ce01e2156c0b10fc901e629f8b53025e175c1da8889036e154c15680e30ef201e47ed80390eca0e7c40743b5870e14fc2c783b50bba12741f18acd15d62be401c88110ffa21341f38af307460eec19e8287028a2c24200c5ab20161e7435786a30e8e24ac0ae43e3870e163c3528801077b43144248039166a0f9c3bb43b5916a22dc86288030072117a159cc91070e2e4c5a88b110fba20048628d0b241230da097c27b018214fc09785b903c60aca16acb1f0f6a2c82159c58f05aa0acc59042d58b1e1ed458f82b38fba200c45b82d50bb904be13d80c116a604bc1c2894702d214fc2c782b303da252c1c4c4a50df60e649048c44856705a429f858f07421172097c94705660e240db812e87131ed401c911f163d0ace29f858f05662c840978c1b115604fc1d187ff11ca201407a84a50ffa252c1439099067a0c761ac83ba85671ed41d08b1f26023062060c7990779022606083890566079c35b8fdf0bae019c35085ab1bfe1c1c39a8089063a129452f8aa70e722a2218ec5b90b1e17741d98b09063a2baa1d9c8b7112e200c45a88ab065e30021c4c1e706490ace2c7806703ce228c4a581e30b7214fc25285dd116e200c13e853f0bae02241da40c38b1e3e847c084610bb90306060806707121a842d580670bae154c6ff83b316be1adc7ef86a10b561c1c0338b530b1e175c0b483e302fe3f640fa80230566431445a85dd08ca11843908ed31f8618b406183f687c705a435085ab0d6e3f7c1c881f509da0e8c0db83bb067a0f8c5868ae515de0e740a2884a87c705a41f1834b073a2b4c5e843e382d24c043aa43b38e0e1cd435085ab0d6e3f7c1d98b4b159a12f4381875716690ece38387350d4216ac35b8fdf0072203c40a88ff0e3a1b3c7d983e3036e0eca1f1c039101e225c2c783e3161248f457543e38072203c1d0858f26020bb460043898d6e1a842d5870716a63f7c2eb85531bfe1cd45888c7f02821c7436b86dd03fe10046058159100a23947d0889908c2137a060c06701810afe19f83888567459c95e850a81832d4c2c7894707c60ef429f80c1163e0acc1f180c1163e251c25d83bc8183251c1f183bd02d214fc5a9858f01821274252894b057e0a544a383bd01ea0e743ff850b102a23fc60c81b7194a310c7d986cf1e4d030637d88e5073a0e841cc80c1188d0f8e4a38b530b1e1e643da853f07c61a0c29782b3874a09840f686e50566252c06e84a51c261772297cb53128e1e643da83e30d0612ee0b4853f0b1e03d41ce845d8df612940f6894a87c71e643da853f0b1e14bc252894b07c60afc5f143e38b1e1ed43cc853f0a5e127414a837d02d21e040d3839d0ffe142c9818c1b101e05040db880311de321c3bc81bf07c6119422e879710ae1cd425d8a21125617fa28ec889164d13f61a48fb4864305b40b48a62855b0e04904817e846b0e0c13082ad064208d4325432f834a12f46d881bb02820cba22fcacd11562cd2200c82916210f5659088ab18350ece96a839f95e60bb4618438f8706241a197c4db069a17ba18ec14508010bb644b88030a7e163c25e81410376453c170c45f09b50a1e29f9218818330741768be480f32d7c0718b3d0eca3f6a033c06700f2)) (q (ReplayFast.packedGroup 6 0x2f64582825b072e34dc1a942f38ee630ea176cbfd180e49b43fb42df962e1f7463842ad992a079c5cc8b5505be156c15681ed1876342c40788031112320402f8b12855b0ab464d42df836e156a16dc05f0fba318a16bcc3b122a3222156cb990572441c5ec421f872616cc443821e854f29c42f541dd83ba0c02141d241197109e62d084fe84c71cfc381423d8b860b5a117c7490405082695088250e4106ae165839b0761046e14b88650c660e1c2d2878703e60e941308209002e24642bd822f0049032e831909d084a3a5a044c0791602022429f806700f2030c11a823d01b2098c06585d50c86162c1c385d7185205b413c890717f1032e2ea8477023631ac0658bf90b7206ac47241ff8a7e05a40ff42639e4a08f603380c3046a079c03c80d9160231ac13191070a7e2d1c0b4859304f22fe444485b908be2d1c2c9823d073231cc38a86fa84f3082c614426380ce01e463580c3046a079c5a3853f1602164c13181b717f1098e0b4845f03fd08f659b8bb105e6308a11ac0790506030a105c33f03ff0f64455413b8c4e082a091c16d02d22cda08dc789071a0eb406d834309661a2c3b7837f03fe098c31b8b7a820f041c573814515f5041e09f814117e503666e480c380f231e406180790275030e083811b0726030c2c580790b1a1e74350888903da2e2c54f874d056e087c06c8bc882371944061c0c300f231e2061c10700f2019c2eb80c30b660e4c3ce90fd0d46046c097888903fe078c29f81230aa62d1c0f683e3153e12ac62586710879046e08381e30186041c2d9811b0a7e0e4c3ce873500f22d1c0f68bf907c600e454f84ab101e312c44b923d076a319a08dc10700ce04ba061c0790185041e16d80890236041a0c0c2791001046e03c8c7900ce175c03c80c31112154c580853f18ce05040db8779185205b43b28fdb1f4a06048b64107811201e4061838718f2046c5fc880110920f9c27140c3847a31e2044c06718d601e600a81e30112128c03380150186041c0f38079046a035c2ea84770bae37fc2a982a7055a3c1213cc8a11a2d022603380150186041c0f38079046a035c2ea84770bae3fdc2a9808914be129456c8f048113175c2a98ff705be16e404484a5054e0dec20040898b72163c5528a790ba602d413c8801100a341404442df8b1e2abc1b38c7c846b079c259875f0baa11dc06d8387035e163c19285b90a7e08d425185dd116a228416f8b09096a05b430042df916e225c40188b507660cbc6c78617154e0a4615d8bce846b2c640f383250a7e175423b858f046a0d9c641423583ce2ada083c06700f20e7c00a81070b1e24e413f80cf0b721f7440188b70bba12940f38146820f019c03c80c3073e00542c781e7064a16e408384a30f6e177445b88030b1e175c1c783d4820f0e7c083416390020224402410783ce0c942dc858f028e12942ee88b5116e200c44b80cf11560cbc1de40cf85222c82061c01503c6005403c858f00ce030c25187b9020e033c2dc853f0bba22dc40185ed0fba2c7a083c7b90946163c2eb81e7078216e429f85dd116e200c1c181e70b1e175c58f88ab120e3062061c01500f2019c06180cf0b7214fc2c785ed16321f7440188b70bba12940f38950819f079c45140c3802a01e40f380c30bae019c00a81e7078214fc2dc858f0bba22dc2eb801503ce0e0c03c858f120e0e2200ac0cf002a1e9c03c80cf002a253c08384a503da2542083c067046a04ba061c4a512a10056067807902c6019c00a80c3020e2b34251858f05be16e429f85dd116a22dc40188970c7e1f74197851c85bf2ca415c9107165d041e1c383a9169e0b7c40088a10ba211dc3d68b490ebe12d40b692091675030e03380150b1e16f4061853f02d2041c25185dd0df622dc1a5839910060e1c300858f0fba1a946d882b2820f019c00a80c302d214fc2de810708ba06dc176880f100606a222ec45d08bf0cf406344018b1e177445b8803080236c43ee82b391122e3a061c067002a32345c982b9220e2f5200ac58f002a2d442dc853f16b6128c2ee88b5116e200c44b80c311122b341978b4a818714fc2c785b90bba22dc401845e802b175c063833d0b1e16f4061853f02d2127425185dd0df622d445b834b073a0e648628803115a037400a82b311122bcc5698c3085672bcc4728be8802b0d0c00a82b2893b031c06181690a7e0cf4083834908b9041e1d485d1220e11dc3d68ae3020e2c1a22ec45d1002201486287fd0a160a1c1ce813f220e2eaa22ec1690a7e0ea42c788ab0ba2441c23b87ad17562ffc083c75f073a36da00ac01503e9030e2c780c30946041a1cac7190c0d041e2de8b11020e30dc303839902ce203c37d88031bfe222441441079622031c1a18c0b11ca041c6ff40c3818e3fdc58785bd067a0ea42eb85d1220e11dc3d68bd30aa631f41ce81411096059c61b834309f615f43a88159013a200c45b80c282c701e4067816300ce0e5437944018b1e177445b880311ca1f745b743958bda253c11a84a3220e28341ce850b101e200c3ee8b18846b05a429f858f046a1bea176d1670a160e7442741638706019c37983a90f12163c4a7816309460eec176880f06920e264018b191156304a176c50b046b0e740bad1071419058e4a781690a7e16e42c785d70df617741a5839d073222d445b8a0d218a) (q (ReplayFast.packedGroup 6 0x1cfc64f4015811a07b400a8287019e0ec42c984010f6e0ed45f14401850e02340f680cf002a0ec42c98bdf076b1ffc0f38142850f07b41438015011a07b40eb8a0d075a164c3ff8656875b0eb4609428788d60222105c1c103ae164c29f820a83bb0d5c978408d83da100404641498e8e080a046c08d03da14fc6e482d50b2603541cf88ab027e082c4008805029243143fe81e7128e22b414380dd067a367c1ac848a811b00540f6808925fe117404681ed01124bfc1da81ed01124bfc0ee87ff1b920b52046c1ed01124bfc046445d9b920e7a200d2ff0111082e0b6820a84c712f413142c985922c821f4c7b922b90f8e2cc8da0855b14dc15643d98e2e246a1ead29b1a1d0f061c38d9e802b0b7400a4327877224f209dc5ad064d005e3c58016807b00f409d4393a58e000a1c7d2ff013b02741f7437f86fe09dc770437f8c82405a1b3c85f112e159a188c53919050c2634b8c7a817f113c05f42eda27e1f92164c76515e50a9e3478001061109ee32f8ac7164909c63728d3a83bf139418441dd8b22164c58f41d796321ee458f41c198821ee462140ed81da1dea077c37b15a503ae2278cae81b3105484540d585ba01e400a40c98cea19ec01340a38c2614b203cc3810381017e47d8e62802b06dc00a83b3072601e41ce850b101e23bc40181690a7e0e0428385d702fe017c11a80a3049e1de40a480d50b52077c0f682d50b2603242ab8fdb0eca329423c837d1b0a029409b92830d1e1ae43cb827b0e6a09c416483968193164c12780c910f61fac13d40d5849e08d41ce850b10221f4c407880301d6077465287d105aa07b46838366814737241d48789046a141c03c80a30b5203542e8844f1fe21bb437387ad14e217ac4ce917281ab0ea43c482350bae12242e8844f1fe21bb437382a70f59028e1d4839d140e15e43f0405f87260054283817f076601e41ce850b10221ff4407880302d2069c29f83810bae1e1c44485531ac6359406c80d501861de41bf886707fe3f6c12d86a9056e051c0f680cf0b26017c1bd92f30fc6029416480ef1f7a06841db807b01460dc2077c3111861035623587a7011101e603c89471b92253a03cc07925fe11ac0a1407980f22d1a051c9df02410056051801501b2372406040c98192216200ac39301aa116400a40d581461bcc63585af03ad028e03383c1014607b41d980d525fe06dc6e482d5029203bc2c98607101e200c17680a501924bcc13d42ed8b96193c3478001127e0bb44c842f38d621c82077c1b700ce4bfc0f685bd05aa03ac07782f304f6017c40090c522ce052662287b5188503be0f692ff05aa0e742de88d301ba074c407880300be03e413d40eb990a1ed464340d587660e741c0839302920354444824e81ab0e041ce814900ce113c2e583810bae093c3c385af11a6402c3ce845301de03ac35d8749017a00748918d3b07c2181430785590a6203548f941498b96019c0f683a90d0a1f1c1ea8a070a8616f40a487b9163222a46204149963e310c0a085bd02ce442442540a38766052405183b286cf09ec15b894a8147019c6e492ff1296019c6e492ff01460cba0a4c38f01460d9c32282b702910d9e033838f06ce0dfa1c7c0670b9a1a14051838e87830e4c1e0806725fe0e4c6e4894687830f044a743d58f1224fa1e0c0670b5e18f40a143bd812e0072179c2f30649036697f80d887670e4c1d980d925fe0ed66e480f487670ecc00a8bc88767283423586088727079c1c943ad8f7230621c9c3931512078c1d685d50726175c04484990d0a30642708c12875b0e4c1d683b198361edc60943ad872609441cfcc1b0f6a3062128d2ff0185011e128804725150e4e0f38392830306046d8439786920c1a1c9c1e30702175c4834217842e4aaa1c7c951071b0adc2f643898eca2a321bfc38d07fe33ac13f4367856e051a0efc1df12950cd6192832e83bf077c197c2b704f50c06176925e85e7032435c92cd0df90bb636e844f09ee14a410083e91ba90bae0448dad0185010e02191dc85bf1cec0614271834e0e643c08915101e200c3f1827108f10b6e165839705d50b5e22785a9228e43bc89140c7818e0ab615689a501950ab620e842908563a020c2ce972546105c74440c7a5ea3a52029c05307e5008e01180c70722083c1a483bb1bee1ebc1b0874921ae246408f8d831f69008e0c280c70046156a0c2c2ad0ab6303406382d70d42162c35b8391239e326c3c18bd91b9e0b6c61d82cb03090b6e0f68b1285af1a842b683910d6e282438384e907521a02156c0c7072248220dec00f02a9061609f8377034a45bc0de82051002454c14440c7855a031c1c68ceb0309099e02f81410b3234a20c2c185173107762df8266830b031c44481e7036e07b40ee8b55030a30ea0eec0c7055a0b5c0ee8c9a85af031c0f681b703ce22245aa8b1305b6490416b4185830a2c4a15ac7c511b61d12140c3570669031e0638b98830b061416d40c785e60ab497f838703ce1dcc0f680c70b561e7439a8281056a2ba45998bf52266304215ac2b5162613e44208847218a1f5468587dd16850ad658b82df21e613e2140c5ab20161a8c1c3879d02ba1b6c14040c783da4bfc0f380c719362c4c16d8801218a342c5aa40c783da05640f3925725fe031c15a833d0a2e2c4c5a6817f06f60b6c17687d50596) (ReplayFast.packedGroup 6 0x15ae31c86c08ad3081c2b4842108123a322b4ce81082a41622b3cc13028a2c1a2b2c5a5104d150e2e183a11ada0742270c39d0fc10f565cf8ba70f662e921c6c16106eb078c189436d827e483c2a1435b8b4624bc43841998b463f9202fc35b00be06640cb8e4486b7396c7de81951ea90c265ad8b5d0d2a2d1a0e6c1cd0d320c220e6c1cd18e90a96484886509620e3434c84e081db06c407682a509010c6e0b4816d16750a9600780a8844335c40fc8d66843f1a3c2ba835b0f42333c0fc8cda81530024054836d06b600043478876800f02fc10f82cb02ce0e6419f91671022213418d8221101e16cc1c2808d000e43f43ce86af0732069c165845d04fe0cbc3a3878306ea0a943f181d304b20e942db421f8596059c1cc833f22ce2044426831b044213340a2883f1c0e01ec1ea85b3011a001c33e821f04a5158e19f82cb0e7e36222adc38319c9150e165813f238514fe06a80be8a7318bc31a87208a670d5c69740238b8205a44534015802a008a297c0150d3d14b600a866e8a3b00543cf4517802a2de2280c0150ab513fe00a923689ef00546e742c5802a0b12276c015172d13a600a8c3289c700545ed44e1802a2ac225dc015193112de00a8c6e896b005458a44b3802a31b2258c015153512be00a87bc8957005425b44a9802a1f02252c0151769128e00a8af0893b00545f3448b802a309a244c015187511de00a8c3c88d70054616445f802a2f3222ec015190110c600a8b908803005464443c5802a322a1dac01515910ece00a8b388763005459943ad802a2db21d5c01517e90e7e00a8bfc872b0054607438d802a29da1c4c01517350cd600a8b86865f00545cc4325802a2bfa189c01516250c4600a8a5a85d7005425842df802a2ad216ac015178d0b2600a8ae0855b005464a4295802a2d5a144c01518e10a1e00a8c9c84ff005464d425f802a2e72128c01518a9093e00a8bbc844b00545be421586f60f12051c0a30dba2ab2074c445042a110200fc01f19f603a41c1824e842b153c7b542118d6648aa00fc3f50706007a079c0970232097a074c6e519f5007e254809719f609841d580f3003e0a244c5804d044a034c4e380e8803f1a3c3598001003d03ce67d84a904560984079809700320bc48db825f042a0844092862b04a5093e130922921b508ee40a85c31c0508de3158124846b1e2c3c6802681971b3455e896d152e29ec5538a9f079a1a6c83d40c7818e0ab411a80cb084241b211ac42d25ad082e00a8c5083ff0c4c08681151c75075e4a98b5c83a700545ec4161802a2d52003c015000d051e2e38588800f1a840034143802a1f6206dc0151819035600a8160819f2e3434b86951705030e1c48abe8183005489b40bf802a2aca046c015000d0226227926e80cf0d1c3d5401f84c20eac00f822504c20eac00f90eb046e08ec11f8288802b035404680150112019c59a80db0761005604480670762441c05f808d00ce00541d980c107fe0c945fc84a50b1e14fc41540c1817e019c1d98879101e200c04483b1011a030486687a715d503060338b70817f019c00a8a88811b022403383ac8113372412880d51b920e7c033c06701120304067808d00ce022406080cf035a093c1c380c30b5e1e7443386bb05ba16f4904845d0306050c3db80bf1cb1050e0338089049e030c1ff827f002a051c15e8ca08183019c044824f070e030c2d7879d0e6a401c402884509f2482422e408d83c6050a033c06701120b7c0e940678182005404688a303ae019a046c08d0a0e074c1c280c1074a0eec044853f0dca1c7c79385d7052a155c255807f049a3a520ebc6e50ab9074e04480c3018200542eb8cd303e905d66f085328183022406080c281eb0b2458840c181124bfc060817501e9030668380c082eb05d497f8089065d070697488e681834bfc0ba8089002a0b5407a833525fe022406084ab052a03e419741758112030c97f808d811200544a540898112023406dc43105d50236883808c818314fc2dc88e4811b02240f18dc9002a2544506808d056e17b41058324811b02240f18dc903ae00544a884b301b6196c3e38769114608d429f85b911ca12ac314808d0a020e32046c01512a214fc0eb85b911ca12bc16e8159050d022604487a7002a3c92044c3a91b9200544a8894f01120c9411a808d0bb212ac31485d1220e1eb4506875f073a1ffc3f081d71066281a046c015064a14fc11a85bd11ca075c56881370fd20fd40e040899b9217b40ba8015056e254200ac01501aa023406083ad076207b404486850b9a302a060c08d0182093c061838703da16bc90480cf0f3a11741bb9007027e1cd4165833f22a1030606081d30c7a16bc03341d38182079c1c3920903da0c441da8395080103061d481ed011a07fc22f81d70b9a070480387ad10021d7c42489450cad023606a846b1b9209446e481d3002a023406041d39b920054060806703da0b548038801218a03d40f389470b7a0e740e942f38cf20bca235cdc9073e4bfc03380151815117e12787c703fd117662287b71881100600a8c36876b00545884311802a2d420ffc0150d1a005464741d383a60374469408d80ce03cc464401583da023400a8311019e093c1d28593070e0eec0f3833d01aa050c0ff83b08623441c00a42878a0e175c2a9831105ba1b34503813f1f46))))) (q (q (q (ReplayFast.packedGroup 6 0x82c1b684590372315c136806718ba167c19a82ef18be43244858801178243141d286e50fda1c7c38e80dd0c560b9c3654067869a2be41778c5f04160cd40f58b3f0b4a06e462b86a117024bfc62587dd100243143f690d314fe342c06e815f1782019c61041b9866a082c1a98c5d03e22be41ba83ff17020dec05681b9100243141bb41b9837206ec09f831e86ef082c1ba81eb167e0bbc62f844f0fda00e406e92f9189d0dd6105833506a6317415d8bc102360af45c0436d83d62cfa1a9c2ef0f66317a19ac335152d0bbe1778dc918ad0d360f8820a85df0cd454b82bb05dd0cd60f9820a863f2fc44448c4c85df441c5e042e183e22be216fc53d0282374c6d8427b8ade15da132c27b04ca299a16dc16f15f602b45c142d5845a3b0a162cf591eba3d5c1628f148593119c2328f7e851b0b1c22d428990061ae426c8478850f0fcc86383f084df1bdc280425fa2ee4384470425b8b3a225c4018db1028214f425e834d05c2215a0d3c259034e075a12cc24f0a5e096439f81f1163e0ddc6d88801218a096c5f085c9194a342c67b8c4284b729fc6e48ca484b314bc12c81f116110966642824f0a5e167c4558801218a37246438259179e07ac35581d684b33724643852f049e32142cf88ab1002431453f81eb03ad093e29781f115d6093c2978c190f2a30040d38db103ae20048628dc903e6306c54487ed14fe03747b18bac849f3064609824f15121ecc60d910705762eb2127c1f30a5d069e0f5852e8287304c64f873f190502c606a80da800f001c15680b108ee0a540f3849905be0ab40a183950596078c25a8377027e069414385930736069c271824f06a61f540dc8d8b014a02b425b869d0711093e1568143072a0b7c0d391b309c5069e143839b0b260cfc16581e3096a0ddc09f82ad034e0e241c1824f04b2096c0dc880110920f9c08b83c484b70e2405280af051a13b425b424f86ee0b2c2c982870736069c1c481a506a60b6c3ea82050372362c0528cf1096d069e0d280ad04b647e20a1c1e7028502c62d782ad000e02c467687070d421cd42c581a7049e0ed411283b0849f16cc1ba86a10b161c1c39a92ff044a093c1d54225a44213e20d3c2ad016233b4350858b0da61c1c39a92ff000e16cc1d9848b093a128c2358935027e201444c90b7022e13a2058c0b1000e0e32058c015036a07d424482ad0b664bfc05883ad066a24d440088491b92045c12f83e7086102c62d9822506f6005415692ff036a02c406b81a5070e0b2c19f813f06da06e440287d5108a0bbc39a93050f3a16ac0ac8ce7056e09bc1a9839b095e240488088d5118e069c14485e705a9069e3688ec9251a3b1476084a10cd9001e15682c9097614fc0d385c30f46072c0fa8489000e036a0d3cdc904fd020e1cc81a7010609648f041858622271206cc185063e03642178e8a824715e40918c2486b32d7c3d98b5c84d308d4134432587d20ab2188d20906b22592164c01509750b060f6831284a3249416c817c828f168c2278146816302c425880b5062102c605880ad064908b6116819503163882116ceb9031e387a109c13f028a2c220d5cc13027e159a0d1c673058105de81d9043081e39da0b8cf7f03123f0208bc1e30b5216b40d181710a3605dc06e8375042608b447981170356023208bc37d0202045c29683ab00fe0fac05784a10fe1045e8be88070fe6045c7898250822f01fc25980af0942045a109c5ad01b616b40ac837502e205dc0d185a9042645f440588f7027e167c3c7852f0d9a02343b18f5f0d1e06443908fa30cfa1562109c5ad02b20dd40b881a30f1e04fc29786cd068e3dea0b8c1cb071a05c42598225034605c424485a922fa201442284f9067e2bd41d3878f0426082c2d4808d093216b48d681d30a5e13dc25f88f30a96057c8f7875f0e85084e057917d100e1fcc250807f022e295445941718b52023411281a319a606ac0b882c9094a163c22f41af8d62264a0d5c5cf035e0c020b8c5a9056e0cbc1d385ad035e1ae44cd873d036605c428281590036131c4fb8212834716a40d584b503460e7c19241ab834606ac25942138706271c2ad8213132905c60b8897a835706ac1ff84ba8357068c2d481ab015a16320d5c1a30b5206ac2c6c389066a0e7e97f808c835716a42c685a9035602342d48cd325fe0adc27141ab86f606940d185ad18e612dc1d5813f0372200424c82890f0616b41d585a9056e0b5492683c109160cf40d541a38b5202340d18224849f1adc08086d3073e229490b852c844b16b406d41a386ea16d42db84bb08b216a408080d706ee0fac40287fd100e1fcc05781a3027e46b42d48101074e0e1c6fe833d044a057c4e4819b00f62442112c5a90b5a406406e811700fe08944799206834712642d4810106ee0fac40287fd027e173c1c381151bfa0cf40cd81a302be14dc0514225844a0adc12745b78b5216d4926877309c60adc1c445b58bea16a41ba84bb06ee0fac40288450e0e1cd427c84888b67005405f45af802a14fa2d6c0d50b53079c05f45938f061e0414345918f662ada2c7c33f12a9163637b808c8ad3323c1e48c8489ab1a24243442f863e104c750431f830a036421484111d190366216842b01b106160c292a3085e106484042078ad2081c26a831e8afb40fc82584631de515e609181671681) (ReplayFast.packedGroup 6 0x151c318862f0c5618b433d8003006606e400580410ace17cc40c88bd22fe0174156867b0cf218bc2a3824d048618c400181b9001618b402080330c56159c2f98819117a45fc02e8821225e103c7c684d7007e0f6c046815280bb39f481190551efe017476f830f080a141c53884b50e4a496c01e41538ab6054c05f42ad8372002c3188547049a000c315862d1d323a74726827505d2135c2c2855b02a612620dcc547049a18bc33d807d80fa418473e841920a901f603e8425081e41fa03ece8908163a52005c6310a8e093431780330006090c31586790cf6159c2f98819117a002c15685570a0e01f42ad80bf00fe0aec194407d8ace17cc40c917f1cfa415403e8404801714ec2b084cd0c62151c001824d0c5e00cc33d862b0ace17cc40c88bd0cf206e412183db1b7a39f4811905512be22c42338f3d0b8e123400543db8c62151c001824d0c5e00cc33d862b0ace17cc410912f0c2a054c1ed45618c62151c001824d0c5e00cc33d862b0ace17cc40c917f0ab215842aa45678ad641922b0c507048609342a3862f0cf615847448e7100d610122b0c5070cf619e43158547049a18bc121807d080a420c82a81530e1631ca29dc62f0c563fac315862f0cf606642ac451ba046103c81344678a36419a194ce890eba39c20dcc7890f0e266c19483d482a7151c2ad867b08b20934315856b08ce159c0a981f101ad054e33d8547049a156c31584590ad6119c2b3815303e200620a9c1f10cf6151c1268631000618ac2ad84590ad6119c2b3862d0c5e010433c8153037214ec3858c1282a70bc449090c302d6054c2b0455b8cf6151c315855b049a1c2c2b5453b8a760ba42078e4c8ad7420c2078e988acf38b42078efc8acb19e400a455b8cf207cc15645478cf619e4315862f002a06642a38431072a07cc54f45478cf619e4315862f002a0664639844103e62ada2a2c545081210547414545a0b610847474405880a194c738840f2045150672884131c9514ee7c682e9210d14b63e38c408a37103c210908489633a8c20a908c85cf103c7e542b385662dc2020c2e7210e3a7420790688067000c01980411cf90b9e173905d082a3a12173c4210961040e2be810305cd1416585813f0a03300c0a08aec86ef0ddc56d43b5876a2a9a27bc56d0ade13da27cd1ef065a4baa27bd1b90a550ebe1d7814d002913b6217807f034113a6964880889c71c2c00042838506432226cc54d111d0d561aa927c85c70b8c7ce405f8386017a186c481028e0c3433344d38a724b9a1d6c3ad1cc112fe15e82bb16c912de74384091d2512d68359089081e3a7a258ce9108123a72257c11513e508be11783f0895b171c8f5809b234112ae4888121017d0866329821887af09ec1eb44a5838606e2251cea92156105484a44a183d602fa113c0f125d2089a24fc7e70aa912766ec8880893314fc06d43518a9a148a00bc72906a2005a245c347188511e610787ae868315341a041db8cb6076a235d0c5115a03747d843678512019c1b3887c88bf31cc5ef8ca116b62c644858c9e88b7104c2069068880f101c2554447880e4612219c4070cd90bae20382ea80cf10cc0334425884a019a211c42300cd11062508066886312b403344218842019a20fc41f00cd0f461e88066879f0f3c033407d80fa019a215c42b00cd10be2a08066885b14ec033441b8836019a20cc41900cd105e20b8066882b105403344138826019a208c41100cd103e2078066881b1034033440b8816019a204c40900cd0fee1fd806687f30fe40334429885a019a213c42900cd0a9634782a4837f0d240df41758e7605d20d7c5cb035d107620f900c8087046402142378e2e08da1f8c5650b5d058e2ca8162864f0d1c19343eb846a17aa164cf9b05923b02029c62f00a506f600d81bc87d304f445143cd832e00a21e2c41d00cd0ed62a280668767402c4514015802a0ab2166c1ed0a7d0b0e13a862305320b0c41d883911a222f416643b184c20e0c1d2837080ff01fc03343678b2a0d9a186c4c90af5017e02f830c875b043471c43ab87560c7e18f8e2687570eac08a810f24f50eae1d6819707550eb672683898226387a02fc38900bd0eae96289d4874f39340868e36843301ac10c408180920202186c05f061a062c0c78e46873f26d41cf818b032a39821cfcf971eb2063c72640c7818e111c033434582820514575834501e90e5624f8066871b320c0a08b18871306240c8818d1c9d05de0bb8066820711946664081a29a15ac1f94035806a186c213810301010dee31a918a84df1cac0924015802a0ea42a3826e864b07b405f40158dee023405f8015064a12ea1bbc13f02822daa1bac53907ed030e0618aae86db1ac4100823524910d4e1a98edd04ea3c0a1a9c27304ee40121a6c8ab027e17a219ac489067e036a18fc115021e3bba0bbc1771cea39cc20a903885df27d408681131d69036622280d900cd0b9e2be8eed08c23bba103c441040e019a170c08d017d0a261e680668417139448941bf841e37da0dcc2f1239905d676d86b51012134c2d285c702e9019e10582e100ce31740dc8c57066a0bbc62f820b037e2e040f58b3f113e2f0453f890b101e0a2462541bf866a02b40338c5d06fa167c0dc8c5705de317c10585c705ce312c0f58b3f037e200486287ed14fe037480d8bc085cf)) (q (ReplayFast.packedGroup 6 0x9ee13d8006850f0a1c003432fa342001a0a3c147000d0c961ad8006863f15a400343139286001a074c0e9000d046e08d80068623248c003430f8cce001a183cfb1000d07860f0800686070f2400342fd8872001a14bc297000d0b867f7800685a7223c00342cd90e2001a160c865000d0a8676d8006852b489c0034285a37a001a09ec13d000d09fe2e28006847b152400342318a9e001a10bc54d000d07fe2e3800683eb168400341e583ca001a0f5c1eb000d07ce2f1800683e3178400341ef8b4e001a0f6c5a5000d07a62d1800683c7177c00341df800e19742d1860f09aa009a0e9c1f3000d072e0ef8f528233001c2d1912302323ec20e1c0071f62072c84b9089083e10a482f81c31d25072e0e5841303661034934804920d5072e856841508123aac83c81c3809249a20d9c41308363a7a0cdcca50eca310a0c2c1e9000d060e0f7800682c31e1c3668cdd1962084c127415b88824aea09dd26b000d04ae7e08fcb081a3f4a090c6f10cc1036e152837f153d02fe286818b1cad02968928006811b07c40034083801619fa00ac3810615001e00a815b0dc2020c05f82c101b60d2409d86f7000e036c090808d02b61b7423c823f0e9606fa046c6f70276001c04180bf01b60e04046816109fe12240ad85b3065e0d240f683bb06260d7c1b183650242085c294812b09663cdc34d80a50e4104ae0d985290ef20b4a090c489011a058413f85c3115e117206dc13b011a058424486f7000e036c09581210625056e37b813b000e020c05f808d0e3a1c7c3478dc902c2122427f80a501b60b04090c43105f902960b38083017e07b418980a5026e10c498140a58b3e0df41c0834907760d7c277830704961cd46ac8797014a23b409090c501ba0f6a09dc1b7010602fc0ad81ed0626167c06d831103a6023409d81610ffe100209dc3af02b6020c05f81ed0626036c8be8801027608f413f415b810616cc25d413b811a0582095c0830649045e29c92ac81ab113c2e5836c811b16a4041c08d02020c0c04140b18dca245a046c08d1b9204040e5818503c6045c06a831308e6167c05888ab1002212413f83e70911035604686f7000e0c3c0c2813b02020e140fa40c18812397a041c08d1b9203540ad80db0306058404686f7000e03540ad80db020207d424482cb0ebe0304095837900be0cd40b380830ff2066c0d081450a6e1f2422e408382ce1e0415081d3074a020a0c1c48902c210c40c140c181aa036c19a850701820584798848882b7023437b800703c602c4189917d04fe1224400884907ce045c200413b852a061423b40a386b22d6a02fc13b0146078c1fa817f00be070c255405f8146078c1fa817f00be04540878ed080bf04ec0f880a300f6078c0af818d0a2e063c1a3805f1de104ee1fa81f103c60404051813b0a2e05fc03f807b0212043c08a80150cfa3c847688721040e11f43be413b83e2028c03f81e302760d1c28b817f02b60404170807b0cfa094c087811509ea3b420adc0a303c60d1c0bf81f10a2e090c2238109022a3c842f8871e827707c4051855303e20b3408080a300fe01ec1c281e3027621bc33e8255046207fc0c98335003e056c0a588c108cd07fe12b810103fe0c7c24d82850e364712118c07b0202063428b81ff063e007c11891c48297052c0e1888d1221056e03d810f022a26dc768413b83e20052051c13b03e20e14080853f014614bc36684ae8147056c051413b814604ec0adc54b00fd04ee09d81f1014615640cf8446827707c406a80a30ab201ec08081e30022056c09d82e10cfa0dd4103413b8b620fd4568844f0aba4a1c2f882530cfa0b82051c3f503e212840f880a300fe035403d838503c612fc25591f31bca131c8f78445087e18bc09d83f6897f01fc0f880d500f6078c4b992eb11e6131c8a1843e895701ec08a839e894301ec2558e43038612660ca84678212045478d40a391a604040f184471b92172c2ae86e524fe028a223c1f101190e160f8838502021e3c90482e10dee001a218c5c304fd027e04f809722050e5631a814e86ff0e541528ab680530dfc0148b8a880b10ac20883c51cf509664b6825903ad100e00590e8836b06d43d98ab7153e101420180be880b02fc3d185c3151a22bc17e8d0b154e2a2440788150792200c47f8aaf0ef21f747d982d314f61b3c38e871f0d4e068a0dac7b3156e128453583a1017e06dc54f859d036a2a24980813f155e0f24553896d0d9a056412f891f1f3a1a3c230871d0e423e243178528880707ac53543e5a22a07621edc39908050d5676d82ec84b7061c76941e784ee388a0d2c54d24d506160c2832f03c6079c1a383831bf906160f380bf03c60d1c15b81d3030a08ac1aa8dfc833b1e1c42d8fdf0e8e1934273403b8a7a16640a084bd0b7e06940b483a100724c043f087df101e20443b08803112e1ff43e981bb09b6067428c825b0c4a00ec20784470f9a1d02011c3a100450ca629e8aa6862f15142b3417d80320bc40be42af848a0aba156c2ad062e424c20490a6862f107c2069082855b41d482d841320c90a96218844118e5002e33c862d0c5618c42a3800b0aca18bc0cc894d03e61ebc0f880d707260f5488382ad00ba0a92156c0d705da3c220dcc69518cd054e2338e9a80d7146c738405d897e0c5c5ef403f80d60f92005c243049a) (q (ReplayFast.packedGroup 6 0x100e20183f30f51101658f875915d50fbe58f83d38f662c821e3cc870f6632121e2cc290eca31e2096c12d25be469c02580a4877f07ac0bf436186c20efc79e840f1e7d0efe20a84211e750d867208e3f081238f218ec36106390d4e26284c10aa906a60d48c72863707fc2c443178e1e0c2e2148433118e21742148115080d0c061ae83c706150b560ee825b853e3cdc3ba423b81c60efc5a841c7838e3fc20c7c3a1047600e205fc18f017d08b611682d504b638ba072c0e508e610441e28ef485eb1104144879085cf128c173841b08263a72173ce910852421a172c6cd04b20102171d1b7075d0b0e0ff830084f309e417a41638a7a058a117c22f07d109e6260872704f10a6614c84150852375a14cccd10826330a04ccca71ad101a60348098831b12f40a081bb0b32112a0c4cd7b004d05de0bb80c1031a06244788e4b0812392208cc11911ce02920e1c31b186a059c5a7412b82560a640e18fbe80d301a47e684291f950ac6171904c8547161c2ba92c325962092060c0c11f820b9c73040c1818210542108fbe8533107c2048fcc823b03c408e42498356083434b8376841b083428042418e223e62106c2dd028a14120e1c45d0255060e0c18abe80cb01940e18f91082a3e620f1c1ff0921070e03283ef08523e320c9c4752541024e04984048183030472e4185a5fe1a8406b418394be06d455e409b89ca07d42c483d3013504e674b81131c6102ae37280108133398473284131cbd01a620a841b1fa500de0e18317006e2094961804f059900de0348037082a106484f823d062e070c04c8f9b1be6039c0f1820b030e3f541668fad03d603c2034c1d3062e070c01b9083085612c404c8f931bb6039c0f1820b21063c0c08880690492064a034c28b06a629ea01bce8f1d32104425881e302720c5c0e18e8f1d32104425880991ca63354073820b1c6606140c18037041a0ff47d688251cda0a2c278823d04e63ab40788b8b15b6189c1748e6700d202aa106c0e7062e070c66a8e8f1d321044258820b03e24a0a105c04f1f5a4b0c105927282733a6409c831703863a3c20884b119aa039c106804f2586082c0f19272841b0b3409cc31703863a3c74c84110962026472983fd1f5a2094736802d009e07d4278823d1c660ecc75683fb0c4e0ba40898a9f0156023452f40ab83ee04e405a80ab0f96208410641c383863a3c74c84131d4d070e0e18429082a424a0e1d0a70836420a0d9ca6f14da06d452841938326411208fc43709a1018e06d86f700c63afc7588ebd1d760f1408682c305323b0c54f8ec7047a0a2438b82b080c71bdc0898a9f08ca118c7c28f731eca3c6438b806304e61bfc7c340938126104c20f8f7c81273e442048f8280cb1504726406180c2019421c841f0826417a032c06103220194848841321490196032809303861342049c06500920184279809324d2047c20986471e9e06cc8278189023a3f5a0d9d2132166186412090330e22233208fc065009249a403084f30126484c844909b1e861c3c30c811f1f9e0624823824120561924466411f809204760e9917881273e542098f9e80cb01840d98e9308524222030d09700c23aac20a90ac80c3018484b806520f2102421c40659c1638240c890b5009225fc0f181ca80c3425c856840920f2012403285091ea242b403087090e42043455b4065a12e42b42049079032242d40328fa703863aca032c10105463f74856818920a2047408f82411ea23c4481a809300c90a8e0c890b5215a102483c804900c245e438681f1023e1c847888465250631ca0c8c1910546425c20890ac8547105c2139088832f2d2c19e8349068e30046188b09190e04fc8eb41918a6e064429b82d2832b11ac412419185ca11dc0c881950832104474f41959d2606542128f9500a6417a0c8c81b049a11e420590470322065c7e782a31f2911e68208191032e3f241518f8a88ef424423b8ea5103641cc20490a488ef424420a90a488c312d425b8421082a417a1f7c41b08263932172c3ef05ca206c08e830687df0b9406c862f05a611ac1f74229a2da0c0c43640e59e0a3be42048efe80cb019414c822901ca05b48fa8873007d0b0e23082c285cb0b9403e44739dfa102c77b446b83ea04ea015c1ed00550fce32a8082853714e41f94031853600c2223c44708d6107c204909488d741742099076880b10147cc445d88263f1222dcecd1da210247674447a156116c84340338066492c0014439a11242b4206906a88470ba446f44059f1a10347bf43cd879a0b2204fc423013d0b9608e835880fb01f4202807d05ca39fc2048e8a885b10b482b8f8f09ae423a172c07d082a108482b42b185622a02171c2e505c500a61458028884710e42138422887310e420883c520b110e6831840b2101108e04f841708464152218c431010615fc4e7443184fe100c2954401819211121fbc3f71e1a043c74e43f7822a044c71a409f813e418482b841320d9027e04f907f081a427204fc409083e422a003c09f000d0d561aa80068333066400343e9a1fe001a0d2c1a5000d0f9e624800687af0f5c00343418682001a1e4c46b000d0ebe256800686a30d440034385893a001a186c30d000d0dfe26c800681030204003417582ea001a1b2c551000d09e613c800686b73ccc00343598a46001a19ac3e9000d) (ReplayFast.packedGroup 6 0x21602a84550346209431792e709e20ff41e581d300ca1c5c03485330e663fc42fa877880d31a3c54f844914f6023452f87dd0b3a21fa032c0c7051629ea02ac0d9040e155427284f103ea015414c8413082a333c0a381ff0b1211541fe825304ae1c7c29c829b0abe1b9400789e10656400a02ac0d90aaa081c279806509ca021474b8def1bda051c1fe818704ae094c03480550535021606c8555040e139420d86471996331c042814707f9021606c8555040e13c4173861909e6019437b80031bd20212073c2730845032610c8ede818f00dc1c9841504ea079a05ec96d1ca9026697f88a2812f0054183409583d2016e00a928280870ee43df40098362002405e80a8806b04c40998338804b0cf42458c85174a2f841659177074a098440081eb23c2075a00ac09703a602340f5804301ae0bc407980d305fe36d420c83830236013c02689850bee123c064802501ce031c0f8895723ee03ac31981230b020dac04a8503002a058404c84c3024a016c0c38d491a82045401a41259a7210440d5412381da4a3c1d840eb81da0e94947826881cf010c09140c9846e081a021c1eb011a074c073830f019201b402191c50de20492064c30f01ce11f410386550e2e0324041407d887e01f2073c44f03fe12440f581d3011a0c940cc804f02d6471403a807300da266c075836306d20e0c0cc804f05a648bc073862f086a4b0c91883f3060648240a688bb0a51039e0738199058207a40ff872102ee4a4c37381db043e08840c38d5503f235320bbc04f23a205dc46b8303034a49820bbc1eb06c60da42c185350676138c0e18d6719660c2c6b040eb83a602341928199009e05ac0ff8147013603ac39692931ff60324390409b809e02340e9827b0136155428f820b0e42498494991d081d7051c0f581d3011a0c940cc804f02d649dc0f480eb034a132a0b5c0ed133612041d88133028d04961d281eb03a60e0c06691710d5a271c24040c983fe048c0f482e1089e10d41b2924709221a3c31580c90e2e1954000878b0e520fac2c4829725261cc436283b104b9048e0f5808d03a607fc06b8db50832046c4c2862b046e42fc361410f8dee1c443808f0707e63c2a080c1ed0f1e0bf40d28b3117c62b8c5e7803b17a902fe10b83d680bf05ac02f8101017e31cc205810f07520e0c12683ba8203040405f8c73021e0e0c205929307520eec0f58b47011a049419a812302d20cb4208412587060ea41dd8c7306060d2408381590e2a0902091c1eb077e048c208410f817e31cc084c2bd1715017e0b580bf18e6049402f87150e161c0474c82371d35017e0928101017e31cc02f817d1fe208dc38a870b021e042478481771e9105f605f840b18e505de00c80d703d626148e24125817e31cc38a870b0e021c4485390a9024a18d410340bf831e07ac05f816b83a62a7a05fc1770cee19c41088dc90202110c05f8419011a05f4116816b02020eac0c583b707720efc03988c1064606dc19682fd04d21b34128422d8202085c0d2827b075615c40c584f904e2233a0c5c39f022608b20bec0bf011a05dc0be8217060605640db897307ad05f60bb82fd011a3724123416b8462091a05fc177042209e405f89110202023417e816a817f04040bb82110316228c488808d02fa0b541188e43080e02fc1d6427982ee08440c58911020237243bc81b704f208c404684a5020e119c1d342799b9205dc108818b0ef206dc0808911011a129413c824683172444080808d042e0c0c0b5801905e2390c20383a70316041c1d681b702f508460bb8211031e10ec1ac418f83d6063c17282d5811a0b52172c2fd02ed063e3af871f0d9e074c0f58dc918ee31e45a383a10b861e940c788fd011a228c4018b0106061f4463342d582ee319c5a38dc918f2170c1d08c77048e2c0410b853102820bda108c1d30421091e63b8b0118ce31e45a3802318d508460bb82fd042207ac046815910c601e493b4211811a03cc03680a9153e05dc90b868f072a0314108824705aa31dc58081a705da356216ac38303d6276a108c177011a041c33e871f091a0bec90b8dc903d60aac2fa821112ae233c0ff86dd087a07c410b83eb1146048c1e28f60855707ac2468f37008e17c4155920924ee07fc21e835d03e2085c69540c58692031416a417782ee0b940e9850902aa1c7c0f580aa82ab09340f5815485cb074c0bb80b10606082404689bd00c60d2418e90d707ca0b561c083bb06be13bc70c824b23921c7a031c08d137a2a7c0ac810705aa024c125824500c50b5676081051e350abe54f807f1c9a044c70f81eb083105de0588303041202346e481eb03a631dc5808c6705ca31e45a381b70b8622bc61440b181621c7c0bb820707fa094c12b842703f70d1c2f8417781621c846e4897f03d6047409581230bea0d1c16a920882ab0c740aa40b18162092c0e981eb049a0c740aa808d137a091440d8495023a1c5c3d781fb074605da0fdc7af011a07ec0bbc12305da116a0aacd2d074a1b9415740b183a607ac0058427011a02c414d80ab00221c740f183d91c2902c62128347036e0c7405888c124ee05dc0088154884b05fc212442783a62a7c0f5891109a6023406b817d0bea109609180c08833023406b889f1b69105e7a38f3d081a3cfa208c7150e223f4a205cc790f6631da203c4991c85)))) (q (q (ReplayFast.packedGroup 6 0xbac44988cb010e11f404d808d025a02c44bb80bc81630e041cb409b886604e2043c0610e410216103844f03fe124c04a844f03fe0c3c37383df230607a4347800107d64a4a030c02700520b4c21a80970149014e0ff8015092500a62aa82d2804f00c4013837f00520004660868f082606641518cce80530dfc18781e903fe051c0f9878b0532013c32a802907e5009e01382d3089e07fc24980fb001e13142c18581042e0c4402781cb0b06160418781ff0135013e10b8053061d009e26284c7061e009c10b804f00a7081c32a8052809f074c26384c5004e085c0f4844f061e07fc249804f0c420c442bd81eb0021009e187844f03fe124c0f480d900fa1954317804f004d00c601882d2804f009c92384868063332c66381470062113c0f485250262113c0ff888d092500c622781ff092600540184053889e0d9410381af010500c61698ccb198e051c22781e90c42014c283851f098a34ec74481df1ce200c4064405383a6398416981e90c42113c2418ccb198e051c0ff855507c2124c744830d00a607ac93b405383a6331c7fa84cb1d3e1ca428a8052807b08ec0e9817f0ef23f5c0428aaf007a01847348307010e02c400a80a48163074c1ee83291fb610d418b8fdc810f07fc6bb8d75032210847ed849f1f9101863bc817f010a00f418381d30ef205fc6bb8d75010a00f40a3844f03d22abc00a80a50c4246740248fdb0a1245ac194403d83a605fc3bc8fd7010e3f743898ab70e3e023437280611f9200f476a801500323c8c05b84b91f7101863728539014e0bf403040a7829e0dd47b5800f13c102167eb8113021a0212043c1d30ef205fc7eb80b101b6029c043808b011a044c1718ed4816319f40028fce814f074c7d74099878a31aa043ce6902160444042cf23002a3b52040c1d3151a059c535407583a629ec0e98a5f01de2a9a036cb1f02823212035d0b10d9901a616281a1042608343fd88031b0e2baa033cb09179e2d2c643890b190901960578b08809f013c1de401d8116021c00e403f838a00fa02ac00106d9014613f85810f16437c29a404d8dba08ba025c30f028e0fcc1a98528807b1c4c089841c8067479445640319d3e398418c8e70805b22141f14029904a4b4c06a928280271c9c14a400b805a002a006c00d144602340e080a4801b00340f5811d02560014009808d1379004e0b4816d011a004c02f800b04ca17d419080af1589004e1c3920901c50036002812f11462abc04c89bd05420e1c481808100173bf4780841f1de900160e9800b001a001409788a3155e26f4150838703d6240c040920902fe08ec22d4005801a002c0e9842f002600142aa809f04960d6403688e7027649d438b8028800b002c0e9800500621c5c0aa84948063003400281ff248e004c0058dc903d6047438f812b0dba14541c580610ef217d412d4005801a002c0e9808d137a004c37b8721049a092c122867305161c7436b86e108d205540f5811d000a00c402f844102de4b1c7758eb708b6088c1774031851629ec0d9839302d2102422d82771f8d00b6783840d1ded004e0058117001b002c0e981ff23d601b428480490231002e02a800b03d207fc92f844f23d61c5c00a8486801701540e9803d00fa15540058673002600342bf83530a52078a009c1f511460ecc0a48052801b00f402a81d3001a06b42c380a903c6006438b91e304362a7a006c1ff00aa00f403e800b0ce608d42aa81f503a6162422a81a3001a0574393846111ba004c06183f50305004e0468055007a118428a80c108aa068c39181d3002612340ea88c101c205fa009c07f007a01541fc81d30dee0d8424a8911021a1c5c1d7804d016239f40018037079e19940fb8819103a1f1488086910951003601e807d0aaa07d40ff8055001619cc11a858908aa115c1fc81d30a0600340168031037a00644448033002500c603f81ff007a01f42aa80550ce6074c0ce82390162056c22087171cfa38b40a9814b12220f4405380c100ea0594018806a805b0234020845503461c8c266800b037a0064444802d006706fc365402d85ba2a7c01b8cf50c3e29ec0168693126e0ad2016ca9f1c2a29ec34d8036801b00f403e855503ea140c0ff8055001619cc11a858908ae074c0fe800d01a6007409480c102d200b46e481eb052e06ca016c03d03a601fc01684411c5a02bc0f58acc805b021402f401380fe00f40ad93050161003601e807d0aaa07d4281804103fe01540058673046a162422a83fb002600b4028804b00ce019403f800d02b602c2006c07f00161b2c488826d00be223422080c1000638b4019816503ee029c0064065807a01540e980650e2e125444680c102d237240f581b280cf00f403e855503ea140c02581ff00aa002c33982350b1211540e982a108d2021454f8a7b14be01a405a840f00cd021603f83551c52019e2048e2c807b01540e988250c5e3eb400780670ce608d405484e50079019e0ca8054807b015441281f503a613c402981ff007a1622029c297114500f62248055104a18bc97384f10a6e3eb40168013099a0ff402983cb0cc611540d18723010a0fdc03f8911091a223438e80671c2a1e3c06380e7007a0e22073c1131c45031e0018e2d01ce3932033c07f04da0a8402f844100ce000c7308e4d198a332443e82e911be144c287879310ad) (ReplayFast.packedGroup 6 0x19f438f802b242e1e1c347800105f6003c0f8800913be123400b838706e1001e00280f90cfa00ac00c82070082007400383068083074c01080050cfa11ec02080d1014901060e981e524ee0c1a00cc1ff000a003c21b80190cfa03e438f804104a6095c0fd91ea808307fc3f791eb008201642f84041800a19f41a482548057067c0024019800a485c179868f000219f417d871f001e07c40ff865b089e0faa00bc1ff06d6243a007c1ff03e6001490b800d800a19f421e899f00dd002605f800583a607fc00b800f03d20b841798005060600242fa9209068e0e8c0db84e906ae0d74366891f001a0a040ee82330a3e0622006c1e90a4e149419b845102a100260048005060600340ff807f001207ac00283031696003c17981c70a0e0b8429b8017011a0c7c58481971862321c2cf8167057e342c1cd85c31802203c9818803026e4324277820f171d00360e98aa6800b003c002800d060d00160ff81d3000a003c2fa84e905c20b0c2aa400583a6372400b88a3000a07ac0bf805501c601fc72f400f83a602340f5800f01ae17d400c80410606372402a401983a6005c046800f01ae17d40f582f1003205ec02f89bd00fe1104730802b01c6228a015c1d3011a003c06b85f503d600241818b4b02ce30c2007c01700560c0c002800f0096017c2208efd020a3cfa02ac1d300a9012e6e4804a80ab030c01e404b83a6023400b8182801f074c0158017060600140468dc9001a003c0c1400d83a605542848049001900ae0e981eb008200ac02581550a1202ac38f404b808201fc0048017011a017c22080651c5901060e98017011a00245548a59036a3724555402b83a6082400b808d1222017c1f28441018a00ac020400b8016041420b404183a6005c36681eb04b2111a015c1d3002e1b34046891107ca0024125824d000602e4600401783fe074c160868f00020a5c0f686a3002e068c39484570626182c2aa84c5070e19cc01587170a0e14dc97f808d030a0a840f580090a6a12540af815500e603fc14983c1067a090c03a807f001e0b6c01f8e24802f07fc160868f00020e1c90486a30d5e0a5c05a82a103da1c7c29486e5040e1d2400b83b70519003e03f8e89022638aa004c04b001e0024339806103e2010422781ff06ca1a3c02a404183fe074c03081f10a6e012c00780090ce60234266805700c601ac0f190bf0e3a11242bf81a30d1e0104150822f052e0e1c0ac8727241214d40af88cf07820cf403a807f03421fec42f807d020e0aba03ec595051205bc238404183fe074c004800f009601840f8805700c6023433c806b03c615fc38e81eb0832133402f8e150bea227c46791e90a6a445464b8041099e101417a896c80d7074c0f584190ce619e438b848d058203048f1805e80c7372400484950e2e003c160805f0512018c03f80bc80c7074c046818280af074c025800f001219e404684cd07ca093412589bd00d61254294871705160b0427780630d9a0a24081891f00ae05c422080ca80d7074c0aa800880c3074c007800900fa05541ac404b83fe074c00780090cf202342668555000a0c4c169807d11460f94126824b137a10b4072806b00b9003e0ff81d30012133441292c300c219cc33c823505c213a4025400983a6002404684cd001e02cc05281990d720702059c1d3099a0024007808d07ca26f4049814502821c7c37286dd018e0a84117837701660adc56e40c7818a2baa060c1ff046a4924294400f83fe074c26880490a1247aa004c71f03fe081c266800f0e42082400482e0801f13340c98720801307fc2aa81f11e5e3d4c950800f0012461c1b640bd888239f205cc205056102260f48088813f10f404f40b7842e10f205ac60b071d02c610b91ee813704bc5884087847a0f9a042c3ff023501be0fa883c80c31ae439e405d83a60bb2012c2dd02b21b3402e820d004a2c0c20280611635009616e805d041a1b340ac806f02860aec01282bd1749009616e8be104da00944ab406f993e017c030c4a71f39017602e80610b3e01bc067808500be1a5411285f5185d021616e81b9028501be1bc82dd11ea050c3d98c87220e0a42030cb0900bb074c037806100ba02e445187c707a62c6202ec05f00ba01be0e980610e7e0de412f802d00be228c34d87c70bea0f52030c06115e6097c02f8695188101862cb873f028a0de42b1833f0596017c3e7805d8d2a2c6202bc1d300de07ac85c4031879a040a011c023007500a60e986c90d1e035c29b82ed005231cc58c8b9f0b3a1f7440388051106226415b8bdf220e07fc650878300ae085c1188c8d1906063425e85bf0796058c018405783a631cc3c380db08da11bc144844919060004273829680531b2402b8029067a0e1c6cf805c80af074c17686c901ae14dc10b82310212129c15e8adb17262e3c2ce818d097a06ec1e58805113200c629b814109ba1cd41f88159124d00a60e982ed01b6042403f8537057a2b6c2ce834d056605043888366804f074c030803108b2009c05480011982333c02b87090a39009e22781ff0926009c01492470129009e046844f03fe124c03080d9004e0c3c3788603040e07a40e981eb24ee132c8d3858902c20dac01783008053074c013802900c2021410383df07860c3c22781ff092600c40f484590bfa08d43948147061a1cc437a86f702ea)) (q (ReplayFast.packedGroup 6 0x75493a81ef002e002c04780db002213dc02c8975050a08a4018404fa20e1f1c0344035819e0b4c00b80d909a2027a00bc303002e0b4c17e8097014a00d41988296806b0b3405284e5006a02841874035889a035a00bc035027a0234883805f00aa005c030801b15c5005e17e8035027a441c02f8055011a005c0699293009e015c06585f50529015e02b80c1006d005e00d801680af02fc087404f817e013c0268f090e0a3c1a02ac08d007600ac04c403585fa01fc05f8081011a00d402a8057006600ec0308063013307ac020406380c6021a01ac2fd010207ac01a801b166100d600d8bc917c62b8c01a87b316ca00745f0408183d6020404680990116021401a8b92813302640518035010a2cb204cc42f00fe05a404c8035174e02144ab80c3067a20143fe80bc813305a41d28543067a255c01a83bb070e02a2040c07f0082015c0288169007210bc2a1880f067a200c4ab808d01be00ea03dc059006100960268e991d3a0ba4040400b80f60262003c00b000d00060008025000d00a600380010051037e00081a881b7000422f800681af07fc15340d580020e32069c001080503460e983e4819f000421840cd83a60be2065c001091d032600083f2818f000412440c585ea001a051c0010145030e13e80068107000404140c183a626f205fc001054a001a05ec4ed000d02ee141800681731f0c00340b5842a001a03fc07f000d02ce0b78006815f000418440ad80020732055c2b7000d02a600083d4814f00042fb40a180020b5a04cc001039d02460e98984811f00048e8408b83a6228a043c88b000d020600084848023074c008407d83fe0b4203dc1d324fd01de0e98d2c80eb074c93b407180020242037c1d3015101ae0e981d880d3074c467406783a6023a032c0ad000d018e06f800680c302bc0034059894e001a02bc001194101560008bde80a30004646404f83a6035a026c0010d91012e0e980fe808f0004641404180022d6a01ec001182500ee0008b18806b0af40034033800231ca015c00703a6000409e9107193e2f7c6c380df073a2004862850b07b614b445140218792225200ec007010a04f400d8be3003a362c40090c50bea342c5dc401d827e05045d68889179d006e15d80068033300403c8bce802f02ec5e4400f99ee2b8a006c00116b6320c58c80231941001e0e9801903d6023400d801d000e29ac16082970d1e1cd40078aaf06820c0c00081d3001a036c54f8019154e005c144814109be225444d90c51106342c2368a8d0bea0bb2007c1d300320e840068a9f0b3a4c0401d800e803b074c52f401b8002074c2c8801983a62afc00081d3220e2a140068a9f027a2af42cd8ab7011a297c949875f057229ec00c8a891156200442485f5151a07ac4a28a6a803300040e9808d14be441c5428ab7057229ec1c1813d157a0df494980190ee213ec1a182cf155e087418287350ea600b4553401983fe074c0009107150a003455b82b914f6458c09e820f069209bc3d7401783a60ed2006c00d03a600643e38aaf03a607ac535813d157a023452f859f220e005c54287ff151100660e98abf0ee6001a006c00d03a62afc0f581d3011a297c09e8abd0b3e4a4c3af8a8d14d602041cc87431512005e1c081c8801f2a244448aa6801b1e8c0f580550012074c0f587a300aa021c187830700a2001c1ff837f05a6023400283848013074c8f9830306fe02341888015075d001e00081d3156e1ecc55e400583fe074c046844f03d2114c24080ed028e1314187857b0c420fb406681c1009d0006015808d000a485c0008217001a0692000c1ff03a600041df85f5068e001433e9217036e011c199920903d603c480981e1000e1b3438f865d00ee0d5c128820100ba4a2c12b807b06e6089c451815f1b92060c123806704b20b7c7658213018d001e000800506820e1c90483be800307fc0468017000e001490b867d05f61c7c0f0819f0dba00640008009036e001433e872b254e01c2004c349000307fc00281e1242e005c046867d0e3e1b7400c819f00421a3c00082fb001237240ac86cd003a3abc294823f0c6e09ac00785810266010c03883a30069003e0e981ff000a485c33e871f002e078404681590dba0064366801d0a5218dc00488a3033e001c00d868f0002003c0f885371b9204d48cb836b13c21cac2c4807b067a12340f5803d00aa02640718068803b0a7416c4019845e080c0ac84c922d1005e0468017068e07fc0e98017000e006406b800500660074020800f03c2047c90b868f000219f438f9209036e0e1c1554041868e0c747fe4033800e005c002867d01d20d1c12b40198bea005e00b81ff03a6002415088a3000e001490b868f03c237240f5808d007a015404c819b01ea02bc6ac8735037e069a00bc1ff03a600ac0038005242e1a3c000867d05f61c7c00781f10a6e00240f08dc9002e228c14f92cf238e3cdc038863509960cf400c825300f6022c00e8457065e162406e847f240200cc5a5808d007a218c132834519d10066002867d0031005e0ff802b000e001433e871f242e078435780a7002e00661638206802f005c00292170cfa1c7c1db804d008d005e0e981ff000a485c35787870d1e000400781f1001207846e480172032023402a8185052e0e1c48883bb003a0c9c1a480a11cdd005e0ff800503c2) (q (ReplayFast.packedGroup 5 0x22c00b800d000a0fbc001808b0a7a028c2e0800900461d7c652826306fa22bc60d802d188a1cd41a7866a800b005c1e340018006022c00b9293220e1d7c0f580070002017c0f4844f05a614dc0028009190a2f3c2cf80b90ffe2e3c60085f5002606fa004c1690b821f841a58180800b000c045801716962d74598826306fa2cd4016807d06921cd444880ab16590006001808b220e4a4c3af8007002e11640028061000200240578b5d16622cd46ac82b90e6a06fc59640098006022c00b85c102d2006c5e78be106fa0602003c01715c62c242708acc800b00ec01580408007002c00b8003000a113c00380530149001e1bd821700fe009a002c08d000600140058029042e005c95080bf03d6021400480c100ee001c064849480130014001800b00520e441ad8217002e0024041865909fa43b2004c0030016085c00b92a1040d001600582170006005c95080a700e2013404180010016085c00b8447037e093a001c08d0016000c10b8017060e01fc00280090182034400882c100bd004600880bf002e0b2410980151612300403083e91dee3c2434a895a802b005c1098289018a4194575869507d201b2008c0170066011c062803a801302fc00b80371cfa00240198289008d002637c87051d36032474b40058016085c03f80bf002e047c4288825006e393474b870501a9000e005821700061e1c1ae836f005e023404a8015017e017c680828f0165000e00581f1042e023402d80bf00fe000c160800b042e005c0f5801500ee004403a82cd1c5a055c14392b900bd000e00180dd0016085c8838315011a005416090f5000a028c02e80a9017e01fc04380ad1e11000e00582170a4201cc0378003012a02fc03f800900e607c40ea831b08ae012a004c4eb1995000e039800b00de149c2908217052603f407b800902f200c41158121000602240cc83ed0469000e005821700e60a4c07e80090a4e005c24b8173017e01fc01a9143023e049c797809d1c9a000c00f8024806b002c10b8073052603f40048527002e00c424b8207055a01ac049808d05820244063403181920382004c507222e47cc0338009017e0a1c03f8e89040e020c32c803f1ce1002e00b82d3006a04ec1a8827b07ae07b40f792750162017c01880b7088a03341ca814f001617ec2fc804f19c6000401e90de80630b4c01a813b03da017c13d80b107ae0d440ea807324ea15d42b981ef002e08dc00a8001009e002c67186eb055200f488b91f3140227bc03c8285008600c201ec351002a09ec058813b07ae13dc3b58179036e10040248045006301ec01e400b806a0d441eb804f05a6005409d81ed00be) (ReplayFast.packedGroup 3 0x6005c00081ed027614dc04681eb027a00141ff800700122c245668b2115b612f40b483a10a2203d4055800e8013001c000800507fe0a5c39a81eb002e00245a58267165900260038001000a0ffc14b8735027a023400b8009190e2e3c01c880f100602d405582130031002601083e2800f000400283ff027a07ac001801716a2324404d8c7f17260e842e1859900ca4bcc05d880117aa431467b823b03a1001600082c103d607b40468003027600a40028b5100a2026c00e8c6a800b000c000813d002e07ac0f6808d001a04ec1608029010a155400d81008003023400081eb0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36146 : (runProg 6 (evenMask 217) (s36146,get4 s36146 0) p36146).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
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
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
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
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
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
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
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
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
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
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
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
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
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
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [12] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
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
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6171 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [12] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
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
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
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
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h24 h60 h64 h76 h80 h84 h88 h96 h99 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36146 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3451,(R Z7532 u99 99),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4612 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1788 u39 39),(R (R Z5635 u60 60) u124 124),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2511 113),Z6654,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3671,(R (R Z7770 u99 99) u104 104),(R Z164 u20 20)⟩,⟨Z1131,Z4819,Z1131,Z1131⟩,⟨(R Z1971 u104 104),(R (R Z5844 u60 60) u124 124),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2705,Z6842,Z2705,Z2705⟩⟩,⟨⟨Z353,Z3887,Z353,Z353⟩,⟨Z1353,(R (R Z5162 u60 60) u124 124),Z1353,Z1353⟩,⟨Z2186,(R Z6072 u104 104),Z2186,Z2186⟩,⟨(R u64 (R u24 Z2849 24) 64),(R Z7003 u99 99),(R u64 (R u24 Z2849 24) 64),(R u64 (R u24 Z2849 24) 64)⟩⟩,⟨⟨(R Z562 u76 76),Z4314,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u96 (R u93 Z1527 93) 96),(R (R Z5470 u60 60) u124 124),(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u109 Z2323 109),(R Z6370 u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7250,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3495,(R Z7588 u99 99),(R u65 Z28 65)⟩,⟨Z936,Z4696,Z936,Z936⟩,⟨Z1831,(R (R Z5669 u60 60) u124 124),Z1831,Z1831⟩,⟨(R u49 Z2528 49),Z6715,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3716,(R Z7799 u104 104),(R u65 Z239 65)⟩,⟨Z1160,Z4874,Z1160,Z1160⟩,⟨Z2043,(R (R Z5870 u60 60) u124 124),Z2043,Z2043⟩,⟨Z2760,Z6863,Z2760,Z2760⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4013,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1388,(R (R Z5191 u60 60) u124 124),Z1388,Z1388⟩,⟨Z2219,Z6118,Z2219,Z2219⟩,⟨(R (R (R Z2892 u88 88) u104 104) u128 128),(R Z7060 u104 104),(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R (R Z2892 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4367,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u29 Z1569 29),Z5504,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2356 109),Z6426,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3209,Z7273,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3563,Z7695,(R u1 Z45 1)⟩,⟨(R u84 Z1023 84),(R (R Z4722 u60 60) u124 124),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R (R Z1867 u99 99) u104 104),(R (R Z5702 u60 60) u124 124),(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨Z2575,(R Z6740 u104 104),Z2575,Z2575⟩⟩,⟨⟨Z283,Z3774,Z283,Z283⟩,⟨(R (R u24 (R Z1223 u20 20) 24) u32 32),Z4903,(R (R u24 (R Z1223 u20 20) 24) u32 32),(R (R u24 (R Z1223 u20 20) 24) u32 32)⟩,⟨(R u109 Z2115 109),(R Z5994 u99 99),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2780,(R Z6909 u104 104),Z2780,Z2780⟩⟩,⟨⟨(R u12 Z472 12),Z4047,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R (R (R Z1435 u20 20) u32 32) u60 60),Z5279,(R (R (R Z1435 u20 20) u32 32) u60 60),(R (R (R Z1435 u20 20) u32 32) u60 60)⟩,⟨(R u12 Z2251 12),Z6196,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R Z2968 u60 60),(R Z7138 u99 99),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z696,Z4419,Z696,Z696⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5548 u60 60) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2395 45),Z6542,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u64 (R (R Z3290 u32 32) u60 60) 64),(R Z7354 u104 104),(R u64 (R (R Z3290 u32 32) u60 60) 64),(R u64 (R (R Z3290 u32 32) u60 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3613,(R Z7741 u104 104),(R u1 Z99 1)⟩,⟨(R u93 Z1070 93),Z4769,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1936,Z5788,Z1936,Z1936⟩,⟨(R Z2626 u99 99),(R Z6771 u104 104),(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨Z321,Z3848,Z321,Z321⟩,⟨Z1319,Z5110,Z1319,Z1319⟩,⟨Z2161,Z6024,Z2161,Z2161⟩,⟨(R u103 Z2821 103),Z6952,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u12 Z513 12),(R (R Z4179 u60 60) u124 124),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1490 93),Z5419,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2300 45),(R Z6262 u104 104),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3011,Z7186,Z3011,Z3011⟩⟩,⟨⟨(R u80 Z805 80),Z4555,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨Z1751,(R (R Z5584 u60 60) u124 124),Z1751,Z1751⟩,⟨(R u80 Z2474 80),(R Z6590 u99 99),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3361,Z7490,Z3361,Z3361⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3456,(R Z7539 u104 104),(R u1 Z8 1)⟩,⟨(R Z906 u20 20),(R (R Z4662 u60 60) u124 124),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1819,Z5639,Z1819,Z1819⟩,⟨(R u113 Z2515 113),Z6666,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u84 Z179 84),Z3677,(R (R Z7774 u99 99) u104 104),(R u84 Z179 84)⟩,⟨(R Z1143 u88 88),(R (R Z4835 u60 60) u124 124),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1975,(R (R Z5854 u60 60) u124 124),Z1975,Z1975⟩,⟨(R u113 Z2719 113),(R (R Z6848 u99 99) u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u24 Z359 24),Z3980,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1357,(R (R Z5175 u60 60) u124 124),Z1357,Z1357⟩,⟨Z2197,Z6080,Z2197,Z2197⟩,⟨(R u64 Z2854 64),(R Z7011 u104 104),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u12 Z568 12),Z4332,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1531 93),Z5477,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2328 109),Z6379,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7254,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3501,(R Z7598 u99 99),(R u65 Z32 65)⟩,⟨Z962,(R (R Z4700 u60 60) u124 124),Z962,Z962⟩,⟨Z1835,(R (R Z5677 u60 60) u124 124),Z1835,Z1835⟩,⟨(R u49 Z2532 49),Z6721,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z255,Z3724,(R Z7804 u104 104),Z255⟩,⟨Z1190,Z4887,Z1190,Z1190⟩,⟨Z2047,Z5954,Z2047,Z2047⟩,⟨Z2768,Z6871,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z434 65),Z4027,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1394,Z5216,Z1394,Z1394⟩,⟨Z2234,(R Z6138 u104 104),Z2234,Z2234⟩,⟨(R u113 Z2927 113),Z7085,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4384,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u96 (R u93 Z1583 93) 96),Z5508,(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨(R u109 Z2360 109),Z6436,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3258 u128 128),Z7284,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3572,(R Z7705 u104 104),(R u65 Z65 65)⟩,⟨(R u84 Z1030 84),(R (R Z4727 u60 60) u124 124),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1871,Z5757,Z1871,Z1871⟩,⟨(R u49 Z2579 49),Z6754,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z289,Z3797,Z289,Z289⟩,⟨Z1254,Z5068,Z1254,Z1254⟩,⟨(R u109 Z2128 109),(R Z5999 u104 104),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2784,Z6913,Z2784,Z2784⟩⟩,⟨⟨Z491,Z4135,Z491,Z491⟩,⟨(R u96 (R u84 Z1450 84) 96),Z5294,(R u96 (R u84 Z1450 84) 96),(R u96 (R u84 Z1450 84) 96)⟩,⟨Z2269,(R Z6204 u104 104),Z2269,Z2269⟩,⟨Z2979,(R Z7147 u104 104),Z2979,Z2979⟩⟩,⟨⟨Z722,Z4454,Z722,Z722⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5556 u60 60) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2411 109),Z6554,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3320,Z7360,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3635,(R Z7745 u104 104),(R u1 Z103 1)⟩,⟨(R u93 Z1083 93),Z4778,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1945,Z5800,Z1945,Z1945⟩,⟨(R Z2651 u20 20),Z6777,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z329,Z3866,Z329,Z329⟩,⟨Z1327,Z5122,Z1327,Z1327⟩,⟨Z2166,Z6036,Z2166,Z2166⟩,⟨Z2828,Z6960,Z2828,Z2828⟩⟩,⟨⟨(R u12 Z519 12),Z4184,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1494 93),Z5434,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2308 45),Z6272,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3038,(R Z7207 u104 104),Z3038,Z3038⟩⟩,⟨⟨(R u80 Z812 80),Z4575,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨Z1755,(R (R Z5595 u60 60) u124 124),Z1755,Z1755⟩,⟨(R u49 Z2494 49),(R Z6602 u104 104),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3378,Z7494,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3463,(R Z7543 u104 104),(R u65 Z20 65)⟩,⟨(R u84 Z921 84),Z4671,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1823,Z5646,Z1823,Z1823⟩,⟨(R u113 Z2519 113),Z6680,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z194,Z3691,(R Z7780 u99 99),Z194⟩,⟨(R Z1147 u88 88),Z4862,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R u103 (R Z2024 u99 99) 103) u104 104),(R (R Z5861 u60 60) u124 124),(R (R u103 (R Z2024 u99 99) 103) u104 104),(R (R u103 (R Z2024 u99 99) 103) u104 104)⟩,⟨Z2742,(R Z6853 u99 99),Z2742,Z2742⟩⟩,⟨⟨Z366,Z3992,Z366,Z366⟩,⟨Z1364,(R (R Z5180 u60 60) u124 124),Z1364,Z1364⟩,⟨Z2206,Z6088,Z2206,Z2206⟩,⟨(R u64 (R u24 Z2858 24) 64),Z7025,(R u64 (R u24 Z2858 24) 64),(R u64 (R u24 Z2858 24) 64)⟩⟩,⟨⟨(R u12 Z575 12),Z4354,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u93 Z1535 93),Z5494,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2332 45),Z6390,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u64 Z3169 64),(R Z7259 u99 99),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3527,(R Z7608 u104 104),(R u1 Z37 1)⟩,⟨(R u84 Z970 84),(R (R Z4711 u60 60) u124 124),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1840,(R (R Z5690 u60 60) u124 124),Z1840,Z1840⟩,⟨(R u113 Z2552 113),Z6725,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z263,Z3741,(R Z7810 u104 104),Z263⟩,⟨(R Z1197 u88 88),Z4894,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2051 u39 39),Z5964,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2772,Z6884,Z2772,Z2772⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4038 u60 60) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1405,(R (R Z5232 u60 60) u124 124),Z1405,Z1405⟩,⟨(R Z2239 u99 99),Z6156,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u113 Z2939 113),Z7089,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4407,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1593 93),Z5523,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2364 109),Z6494,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3263,(R Z7312 u104 104),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3581,Z7721,(R u65 Z69 65)⟩,⟨(R (R u84 Z1037 84) u88 88),Z4751,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R u109 Z1905 109),(R (R Z5780 u60 60) u124 124),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2590 49),Z6758,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z294,Z3811,Z294,Z294⟩,⟨(R u93 Z1286 93),Z5089,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2150,Z6008,Z2150,Z2150⟩,⟨(R Z2811 u39 39),(R Z6924 u104 104),(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨Z504,Z4152,Z504,Z504⟩,⟨(R u29 Z1477 29),(R (R Z5300 u60 60) u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2290 u76 76),Z6214,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z2991,Z7161,Z2991,Z2991⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4460 u60 60) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1725,Z5571,Z1725,Z1725⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z6572 u99 99) u104 104),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3328,(R Z7370 u104 104),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3644,Z7750,(R u65 Z117 65)⟩,⟨(R u24 Z1098 24),Z4799,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1949,Z5810,Z1949,Z1949⟩,⟨Z2660,(R Z6810 u104 104),Z2660,Z2660⟩⟩,⟨⟨(R u103 Z335 103),Z3875,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1332,Z5133,Z1332,Z1332⟩,⟨Z2176,Z6050,Z2176,Z2176⟩,⟨(R u103 Z2832 103),Z6985,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z551,Z4216,Z551,Z551⟩,⟨(R u93 Z1499 93),(R (R Z5440 u60 60) u124 124),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2315 109),Z6282,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3044,Z7216,Z3044,Z3044⟩⟩,⟨⟨(R u96 (R u80 Z819 80) 96),Z4583,(R u96 (R u80 Z819 80) 96),(R u96 (R u80 Z819 80) 96)⟩,⟨Z1760,(R (R Z5614 u60 60) u124 124),Z1760,Z1760⟩,⟨(R u49 Z2498 49),(R Z6610 u104 104),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3393,(R Z7514 u104 104),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3488,Z7552,(R u65 Z24 65)⟩,⟨(R u84 Z925 84),Z4687,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1827,(R (R Z5650 u60 60) u124 124),Z1827,Z1827⟩,⟨(R u49 Z2524 49),Z6694,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3710,(R Z7789 u99 99),(R u65 Z226 65)⟩,⟨(R u24 Z1154 24),Z4870,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R (R u103 (R Z2028 u99 99) 103) u104 104),(R (R Z5866 u60 60) u124 124),(R (R u103 (R Z2028 u99 99) 103) u104 104),(R (R u103 (R Z2028 u99 99) 103) u104 104)⟩,⟨Z2750,(R Z6858 u104 104),Z2750,Z2750⟩⟩,⟨⟨Z380,Z4003,Z380,Z380⟩,⟨Z1380,(R (R Z5187 u60 60) u124 124),Z1380,Z1380⟩,⟨Z2211,Z6096,Z2211,Z2211⟩,⟨(R (R Z2887 u104 104) u128 128),Z7043,(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨(R u12 Z585 12),(R (R Z4359 u60 60) u124 124),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u29 Z1565 29),(R (R Z5500 u60 60) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2336 45),(R Z6416 u99 99),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3205 u128 128),(R Z7266 u104 104),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3545,(R Z7688 u99 99),(R u1 Z41 1)⟩,⟨Z988,Z4716,Z988,Z988⟩,⟨Z1860,Z5697,Z1860,Z1860⟩,⟨(R u113 Z2556 113),Z6732,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z270,Z3760,Z7835,Z270⟩,⟨(R u24 Z1205 24),Z4899,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2056,Z5978,Z2056,Z2056⟩,⟨Z2776,Z6901,Z2776,Z2776⟩⟩,⟨⟨(R u12 Z460 12),Z4042,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1409,Z5253,Z1409,Z1409⟩,⟨Z2243,Z6172,Z2243,Z2243⟩,⟨Z2953,(R Z7120 u104 104),Z2953,Z2953⟩⟩,⟨⟨(R Z692 u16 16),Z4414,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u96 (R u80 Z1644 80) 96),(R (R Z5529 u60 60) u124 124),(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,⟨(R u45 Z2383 45),(R Z6534 u99 99),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u64 Z3278 64),Z7330,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3593,(R Z7735 u99 99),(R u1 Z89 1)⟩,⟨Z1042,Z4761,Z1042,Z1042⟩,⟨Z1924,Z5784,Z1924,Z1924⟩,⟨(R u113 Z2605 113),Z6766,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z298,Z3830,Z298,Z298⟩,⟨(R u93 Z1299 93),Z5098,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2157,Z6016,Z2157,Z2157⟩,⟨Z2817,Z6948,Z2817,Z2817⟩⟩,⟨⟨(R Z508 u76 76),Z4163,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1486 93),Z5306,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2294 u76 76) u124 124),Z6242,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R Z2995 u124 124),(R Z7180 u104 104),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4503 u60 60) u124 124),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1736,(R (R Z5578 u60 60) u124 124),Z1736,Z1736⟩,⟨(R u64 Z2449 64),(R Z6582 u99 99),(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨Z3352,Z7378,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3651,Z7757,(R Z139 u99 99)⟩,⟨Z1114,Z4809,Z1114,Z1114⟩,⟨Z1967,(R (R Z5815 u60 60) u124 124),Z1967,Z1967⟩,⟨(R u84 Z2667 84),Z6832,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u103 Z344 103),Z3880,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1347,(R (R Z5154 u60 60) u124 124),Z1347,Z1347⟩,⟨Z2182,Z6064,Z2182,Z2182⟩,⟨(R u64 Z2842 64),Z6994,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z558,(R (R Z4244 u60 60) u124 124),Z558,Z558⟩,⟨(R u29 Z1507 29),Z5464,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2319 109),Z6350,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3048 u124 124),Z7243,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4607,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1773,(R (R Z5622 u60 60) u124 124),Z1773,Z1773⟩,⟨(R u113 Z2507 113),(R Z6620 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3432,(R Z7523 u104 104),Z3432,Z3432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3452,(R Z7533 u99 99),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4615,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1789,Z5636,Z1789,Z1789⟩,⟨(R u113 Z2512 113),Z6658,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u84 Z173 84),Z3672,(R (R Z7771 u99 99) u104 104),(R u84 Z173 84)⟩,⟨Z1139,Z4822,Z1139,Z1139⟩,⟨(R Z1972 u104 104),(R (R Z5847 u60 60) u124 124),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2708 113),Z6843,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z354,Z3889,Z354,Z354⟩,⟨Z1354,Z5163,Z1354,Z1354⟩,⟨Z2187,Z6074,Z2187,Z2187⟩,⟨(R u24 Z2850 24),(R Z7004 u99 99),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R Z563 u76 76),Z4318,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u96 (R u93 Z1528 93) 96),Z5474,(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨(R u109 Z2324 109),(R Z6372 u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7251,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3496,(R Z7589 u104 104),(R u65 Z29 65)⟩,⟨(R Z957 u20 20),(R (R Z4697 u60 60) u124 124),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1832,Z5673,Z1832,Z1832⟩,⟨(R u49 Z2529 49),Z6717,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z244,Z3718,(R Z7800 u104 104),Z244⟩,⟨Z1167,Z4875,Z1167,Z1167⟩,⟨Z2044,Z5871,Z2044,Z2044⟩,⟨Z2762,Z6864,Z2762,Z2762⟩⟩,⟨⟨Z406,Z4015,Z406,Z406⟩,⟨Z1389,Z5209,Z1389,Z1389⟩,⟨Z2221,Z6130,Z2221,Z2221⟩,⟨Z2893,Z7066,Z2893,Z2893⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4368,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u96 (R u93 Z1580 93) 96),Z5505,(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R u109 Z2357 109),Z6428,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3211,Z7275,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3564,(R (R Z7697 u99 99) u104 104),(R u65 Z62 65)⟩,⟨(R u84 Z1024 84),(R (R Z4723 u60 60) u124 124),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1868 u99 99),(R (R Z5705 u60 60) u124 124),(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R u49 Z2576 49),Z6741,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z285,Z3793,Z285,Z285⟩,⟨(R u24 (R Z1224 u20 20) 24),Z5058,(R u24 (R Z1224 u20 20) 24),(R u24 (R Z1224 u20 20) 24)⟩,⟨(R u109 Z2116 109),(R Z5996 u99 99),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2781,Z6910,Z2781,Z2781⟩⟩,⟨⟨(R u12 Z473 12),Z4123,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨(R u96 Z1440 96),Z5280,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u12 Z2255 12),(R Z6198 u99 99),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R Z2970 u60 60),(R Z7143 u99 99),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u80 Z708 80),Z4435,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5549,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2398 45),Z6546,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3317,Z7355,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3620,(R Z7742 u104 104),(R u1 Z100 1)⟩,⟨(R u93 Z1076 93),Z4772,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1937,Z5797,Z1937,Z1937⟩,⟨Z2628,Z6772,Z2628,Z2628⟩⟩,⟨⟨(R Z322 u39 39),Z3849,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1321,(R (R Z5112 u60 60) u124 124),Z1321,Z1321⟩,⟨Z2162,Z6030,Z2162,Z2162⟩,⟨Z2822,Z6953,Z2822,Z2822⟩⟩,⟨⟨(R u12 Z515 12),(R (R Z4180 u60 60) u124 124),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u93 Z1491 93),Z5425,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2302 45),Z6266,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3017,Z7202,Z3017,Z3017⟩⟩,⟨⟨(R u96 (R u80 Z806 80) 96),Z4556,(R u96 (R u80 Z806 80) 96),(R u96 (R u80 Z806 80) 96)⟩,⟨Z1752,(R (R Z5585 u60 60) u124 124),Z1752,Z1752⟩,⟨(R (R Z2482 u104 104) u128 128),(R Z6592 u99 99),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨Z3368,Z7491,Z3368,Z3368⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3458,(R Z7540 u104 104),(R u1 Z11 1)⟩,⟨(R Z907 u20 20),(R (R Z4663 u60 60) u124 124),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1820,(R (R Z5640 u60 60) u124 124),Z1820,Z1820⟩,⟨(R u113 Z2516 113),Z6668,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3679,(R Z7776 u99 99),(R u84 Z183 84)⟩,⟨(R Z1144 u88 88),Z4839,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1976 u104 104),Z5855,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u113 Z2720 113),(R Z6849 u99 99),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z360,Z3983,Z360,Z360⟩,⟨Z1358,Z5176,Z1358,Z1358⟩,⟨Z2198,Z6082,Z2198,Z2198⟩,⟨(R u64 (R u24 Z2855 24) 64),(R Z7012 u104 104),(R u64 (R u24 Z2855 24) 64),(R u64 (R u24 Z2855 24) 64)⟩⟩,⟨⟨(R u12 Z569 12),Z4334,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1532 93),(R (R Z5478 u60 60) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2329,Z6382,Z2329,Z2329⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7255,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3503,(R Z7603 u99 99),(R u65 Z34 65)⟩,⟨(R u84 Z967 84),Z4704,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1836,Z5679,Z1836,Z1836⟩,⟨(R u113 Z2549 113),(R Z6722 u99 99),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z256,Z3733,(R Z7805 u104 104),Z256⟩,⟨Z1193,Z4888,Z1193,Z1193⟩,⟨Z2048,Z5958,Z2048,Z2048⟩,⟨Z2769,Z6872,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z440 65),Z4034,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1395,Z5218,Z1395,Z1395⟩,⟨(R Z2236 u99 99),Z6146,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u113 Z2928 113),(R Z7086 u99 99),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4388,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1590 93),Z5517,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2361 109),Z6440,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3259 u128 128),Z7285,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3574,(R Z7707 u104 104),(R u65 Z66 65)⟩,⟨(R u84 Z1031 84),(R (R Z4728 u60 60) u124 124),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u45 Z1879 45),(R (R Z5758 u60 60) u124 124),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u49 Z2587 49),(R Z6755 u99 99),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z290,Z3799,Z290,Z290⟩,⟨(R u29 Z1255 29),Z5069,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2133,(R Z6000 u104 104),Z2133,Z2133⟩,⟨Z2785,Z6914,Z2785,Z2785⟩⟩,⟨⟨Z492,Z4138,Z492,Z492⟩,⟨(R u29 Z1468 29),(R (R Z5295 u60 60) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2270,Z6206,Z2270,Z2270⟩,⟨Z2982,(R Z7148 u104 104),Z2982,Z2982⟩⟩,⟨⟨Z724,(R (R Z4457 u60 60) u124 124),Z724,Z724⟩,⟨Z1712,Z5557,Z1712,Z1712⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6558,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3325,(R (R Z7362 u99 99) u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3639,(R Z7746 u104 104),(R u1 Z104 1)⟩,⟨Z1091,(R (R Z4781 u60 60) u124 124),Z1091,Z1091⟩,⟨Z1946,(R (R Z5804 u60 60) u124 124),Z1946,Z1946⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z6798 u104 104),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u103 Z330 103),Z3868,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1328,(R (R Z5124 u60 60) u124 124),Z1328,Z1328⟩,⟨Z2171,Z6038,Z2171,Z2171⟩,⟨(R u103 Z2829 103),(R Z6963 u104 104),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u12 Z520 12),Z4186,(R u12 Z520 12),(R u12 Z520 12)⟩,⟨(R u93 Z1495 93),Z5436,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2312 45),Z6274,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3041,Z7209,Z3041,Z3041⟩⟩,⟨⟨(R u96 (R u80 Z813 80) 96),Z4576,(R u96 (R u80 Z813 80) 96),(R u96 (R u80 Z813 80) 96)⟩,⟨Z1756,Z5597,Z1756,Z1756⟩,⟨(R u49 Z2495 49),(R Z6604 u104 104),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3382,Z7495,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3464,(R Z7544 u104 104),(R u65 Z21 65)⟩,⟨(R u84 Z922 84),Z4679,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1824,(R (R Z5647 u60 60) u124 124),Z1824,Z1824⟩,⟨(R u113 Z2521 113),Z6682,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3694,(R Z7782 u99 99),(R u1 Z195 1)⟩,⟨Z1148,Z4863,Z1148,Z1148⟩,⟨(R (R u103 (R Z2025 u99 99) 103) u104 104),Z5862,(R (R u103 (R Z2025 u99 99) 103) u104 104),(R (R u103 (R Z2025 u99 99) 103) u104 104)⟩,⟨Z2744,(R Z6854 u99 99),Z2744,Z2744⟩⟩,⟨⟨(R u24 Z369 24),Z3994,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1368,(R (R Z5184 u60 60) u124 124),Z1368,Z1368⟩,⟨Z2207,Z6090,Z2207,Z2207⟩,⟨(R u24 Z2859 24),Z7029,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u12 Z579 12),Z4355,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1536 93),(R (R Z5496 u60 60) u124 124),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2333 45),Z6410,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u64 Z3170 64),(R Z7260 u99 99),(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3531,(R Z7610 u104 104),(R u1 Z38 1)⟩,⟨(R u84 Z971 84),(R (R Z4712 u60 60) u124 124),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1844,Z5693,Z1844,Z1844⟩,⟨(R u113 Z2553 113),Z6726,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z266,Z3756,(R Z7815 u104 104),Z266⟩,⟨(R Z1198 u88 88),(R (R Z4895 u60 60) u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2052 u39 39),Z5966,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2773,Z6887,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4039 u60 60) u124 124),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1406,Z5242,Z1406,Z1406⟩,⟨(R Z2240 u99 99),Z6160,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z2942,Z7090,Z2942,Z2942⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4410 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1594 93),Z5526,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2365 109),(R Z6498 u99 99),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u64 Z3266 64),Z7313,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3585,Z7725,(R u65 Z70 65)⟩,⟨(R (R u84 Z1038 84) u88 88),Z4754,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨(R u109 Z1906 109),Z5781,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2591 49),Z6759,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z295,Z3813,Z295,Z295⟩,⟨(R u93 Z1287 93),Z5092,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2151,Z6010,Z2151,Z2151⟩,⟨(R Z2812 u39 39),Z6925,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z505,Z4155,Z505,Z505⟩,⟨(R u29 Z1483 29),Z5302,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R Z2291 u76 76) u124 124),Z6220,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z2992,Z7165,Z2992,Z2992⟩⟩,⟨⟨(R Z748 u16 16),Z4462,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1733,Z5573,Z1733,Z1733⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6574 u99 99),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3333,(R Z7371 u104 104),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3645,Z7752,(R u65 Z125 65)⟩,⟨(R u24 Z1107 24),Z4803,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1950,(R (R Z5811 u60 60) u124 124),Z1950,Z1950⟩,⟨(R u84 Z2661 84),Z6829,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u103 Z336 103),Z3876,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1335,(R (R Z5135 u60 60) u124 124),Z1335,Z1335⟩,⟨Z2177,Z6052,Z2177,Z2177⟩,⟨(R u103 Z2833 103),Z6987,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z554,Z4238,Z554,Z554⟩,⟨Z1500,Z5441,Z1500,Z1500⟩,⟨(R u109 Z2316 109),Z6284,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3045,Z7217,Z3045,Z3045⟩⟩,⟨⟨(R u96 (R u80 Z823 80) 96),Z4587,(R u96 (R u80 Z823 80) 96),(R u96 (R u80 Z823 80) 96)⟩,⟨Z1761,Z5618,Z1761,Z1761⟩,⟨(R u49 Z2499 49),(R Z6612 u104 104),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3395,Z7515,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3489,Z7555,(R u65 Z25 65)⟩,⟨Z926,Z4688,Z926,Z926⟩,⟨Z1828,(R (R Z5651 u60 60) u124 124),Z1828,Z1828⟩,⟨(R u49 Z2525 49),Z6696,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3712,(R Z7794 u99 99),(R u65 Z227 65)⟩,⟨(R u24 Z1155 24),Z4871,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u103 (R Z2029 u99 99) 103),(R (R Z5867 u60 60) u124 124),(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨Z2754,(R Z6859 u104 104),Z2754,Z2754⟩⟩,⟨⟨(R u80 Z381 80),Z4010,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1381,Z5188,Z1381,Z1381⟩,⟨Z2212,Z6113,Z2212,Z2212⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z7045 u104 104),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R Z4360 u60 60) u124 124),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1566 29),Z5501,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2337 45),(R Z6418 u104 104),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3206 u128 128),(R Z7267 u104 104),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3546,(R Z7689 u104 104),(R u1 Z42 1)⟩,⟨(R u84 Z1017 84),Z4718,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1864,(R (R Z5699 u60 60) u124 124),Z1864,Z1864⟩,⟨(R u113 Z2557 113),Z6737,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z276,Z3763,Z7844,Z276⟩,⟨(R u24 Z1211 24),Z4900,(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z2083,Z5980,Z2083,Z2083⟩,⟨Z2777,Z6903,Z2777,Z2777⟩⟩,⟨⟨(R u12 Z462 12),Z4043,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1412,Z5254,Z1412,Z1412⟩,⟨Z2244,Z6178,Z2244,Z2244⟩,⟨Z2956,(R Z7128 u99 99),Z2956,Z2956⟩⟩,⟨⟨(R Z693 u16 16),Z4415,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R u96 (R Z1654 u88 88) 96) u128 128),Z5531,(R (R u96 (R Z1654 u88 88) 96) u128 128),(R (R u96 (R Z1654 u88 88) 96) u128 128)⟩,⟨(R u45 Z2385 45),(R Z6536 u99 99),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u64 (R (R Z3286 u32 32) u60 60) 64),(R Z7345 u104 104),(R u64 (R (R Z3286 u32 32) u60 60) 64),(R u64 (R (R Z3286 u32 32) u60 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3594,(R Z7736 u99 99),(R u1 Z90 1)⟩,⟨(R u29 Z1044 29),Z4763,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1925,Z5785,Z1925,Z1925⟩,⟨(R u113 Z2612 113),Z6768,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z299,Z3842,Z299,Z299⟩,⟨Z1304,(R (R Z5099 u60 60) u124 124),Z1304,Z1304⟩,⟨Z2158,Z6018,Z2158,Z2158⟩,⟨Z2818,Z6949,Z2818,Z2818⟩⟩,⟨⟨(R Z509 u76 76),Z4174,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1487 93),(R (R Z5307 u60 60) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2297 45),Z6244,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z2996 u124 124),Z7181,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4504 u60 60) u124 124),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1737,Z5579,Z1737,Z1737⟩,⟨(R u64 Z2452 64),(R Z6584 u99 99),(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3353,Z7381,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z141,Z3652,Z7760,Z141⟩,⟨Z1120,(R (R Z4810 u60 60) u124 124),Z1120,Z1120⟩,⟨Z1968,Z5816,Z1968,Z1968⟩,⟨(R u84 Z2670 84),(R Z6839 u99 99),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u103 Z345 103),Z3881,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1348,Z5158,Z1348,Z1348⟩,⟨Z2183,(R Z6066 u99 99),Z2183,Z2183⟩,⟨(R u64 Z2845 64),Z6996,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R Z559 u76 76),Z4247,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1508 29),Z5466,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2320 109),Z6362,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3049 u124 124),Z7245,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4608,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1774,Z5623,Z1774,Z1774⟩,⟨(R u113 Z2508 113),(R Z6624 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3433,Z7524,Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3454,(R Z7534 u99 99),(R u1 Z6 1)⟩,⟨Z883,Z4616,Z883,Z883⟩,⟨(R Z1791 u39 39),Z5637,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2513 113),Z6660,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z174,Z3674,(R (R Z7772 u99 99) u104 104),Z174⟩,⟨Z1140,(R (R Z4823 u60 60) u124 124),Z1140,Z1140⟩,⟨(R Z1973 u104 104),(R (R Z5850 u60 60) u124 124),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u113 Z2713 113),Z6845,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u24 Z356 24),Z3892,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1355,Z5173,Z1355,Z1355⟩,⟨Z2188,Z6075,Z2188,Z2188⟩,⟨(R u64 Z2851 64),(R Z7009 u104 104),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z564,Z4330,Z564,Z564⟩,⟨(R u96 (R u93 Z1529 93) 96),Z5475,(R u96 (R u93 Z1529 93) 96),(R u96 (R u93 Z1529 93) 96)⟩,⟨(R u109 Z2325 109),Z6377,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7252,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3498,Z7590,(R u65 Z30 65)⟩,⟨(R Z959 u20 20),(R (R Z4698 u60 60) u124 124),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1833,Z5674,Z1833,Z1833⟩,⟨(R u49 Z2530 49),Z6718,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z247,Z3719,(R Z7801 u104 104),Z247⟩,⟨Z1174,Z4885,Z1174,Z1174⟩,⟨Z2045,(R (R Z5872 u60 60) u124 124),Z2045,Z2045⟩,⟨Z2763,Z6867,Z2763,Z2763⟩⟩,⟨⟨(R u1 Z408 1),Z4016,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1390,Z5213,Z1390,Z1390⟩,⟨Z2222,(R Z6134 u99 99),Z2222,Z2222⟩,⟨(R u49 Z2895 49),Z7082,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4370,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u96 (R u93 Z1581 93) 96),(R (R Z5506 u60 60) u124 124),(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R u109 Z2358 109),Z6430,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3237,Z7276,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3566,(R Z7700 u99 99),(R u65 Z63 65)⟩,⟨(R u84 Z1025 84),(R (R Z4724 u60 60) u124 124),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R (R Z1869 u99 99) u104 104),(R (R Z5706 u60 60) u124 124),(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨(R u49 Z2577 49),Z6748,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z286,Z3794,Z286,Z286⟩,⟨(R (R u24 (R Z1226 u20 20) 24) u32 32),Z5061,(R (R u24 (R Z1226 u20 20) 24) u32 32),(R (R u24 (R Z1226 u20 20) 24) u32 32)⟩,⟨(R u109 Z2121 109),(R Z5997 u104 104),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2782,Z6911,Z2782,Z2782⟩⟩,⟨⟨(R u12 Z475 12),Z4130,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u84 Z1441 84),Z5281,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u12 Z2257 12),(R Z6200 u99 99),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z2971,(R Z7145 u104 104),Z2971,Z2971⟩⟩,⟨⟨(R u80 Z712 80),Z4442,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5550,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2409 109),Z6548,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3318,Z7356,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3632,(R Z7743 u104 104),(R u1 Z101 1)⟩,⟨(R u93 Z1077 93),Z4774,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1940,Z5798,Z1940,Z1940⟩,⟨(R Z2649 u60 60),Z6773,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R Z323 u39 39),Z3854,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1322,Z5114,Z1322,Z1322⟩,⟨Z2164,Z6034,Z2164,Z2164⟩,⟨(R u103 Z2823 103),Z6954,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u12 Z516 12),Z4182,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u93 Z1492 93),(R (R Z5428 u60 60) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2303 45),Z6267,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3018,Z7205,Z3018,Z3018⟩⟩,⟨⟨(R u80 Z807 80),Z4563,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1753,Z5586,Z1753,Z1753⟩,⟨(R u49 Z2490 49),(R Z6594 u99 99),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3373,(R Z7492 u99 99),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3460,(R Z7541 u104 104),(R u1 Z18 1)⟩,⟨Z908,(R (R Z4664 u60 60) u124 124),Z908,Z908⟩,⟨Z1821,(R (R Z5644 u60 60) u124 124),Z1821,Z1821⟩,⟨(R u113 Z2517 113),Z6676,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u84 Z186 84),Z3689,(R Z7777 u99 99),(R u84 Z186 84)⟩,⟨(R Z1145 u88 88),(R (R Z4846 u60 60) u124 124),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u103 Z2019 103),(R (R Z5857 u60 60) u124 124),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2731,(R Z6850 u99 99),Z2731,Z2731⟩⟩,⟨⟨(R u24 Z363 24),Z3990,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1359,Z5177,Z1359,Z1359⟩,⟨Z2199,Z6084,Z2199,Z2199⟩,⟨(R u24 Z2856 24),(R Z7013 u104 104),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u12 Z573 12),Z4335,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1533 93),Z5490,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2330 45),Z6384,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7257 u99 99) u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨Z35,Z3505,(R Z7605 u104 104),Z35⟩,⟨(R u84 Z968 84),Z4708,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1837,Z5688,Z1837,Z1837⟩,⟨(R u113 Z2550 113),(R Z6723 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z261,Z3735,(R Z7806 u104 104),Z261⟩,⟨(R Z1195 u88 88),Z4890,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2049,Z5960,Z2049,Z2049⟩,⟨Z2770,Z6875,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z441 65),Z4035,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1396,(R (R Z5219 u60 60) u124 124),Z1396,Z1396⟩,⟨(R Z2237 u99 99),Z6150,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u113 Z2933 113),(R Z7087 u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4399,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1591 93),(R (R Z5518 u60 60) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2362 109),Z6442,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R Z3260 u128 128),Z7307,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3575,(R Z7709 u104 104),(R u65 Z67 65)⟩,⟨(R u84 Z1035 84),Z4731,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u45 Z1880 45),(R (R Z5771 u60 60) u124 124),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u49 Z2588 49),(R Z6756 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z292,Z3800,Z292,Z292⟩,⟨(R u29 Z1267 29),(R (R Z5070 u60 60) u124 124),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2136,Z6002,Z2136,Z2136⟩,⟨Z2786,Z6922,Z2786,Z2786⟩⟩,⟨⟨Z502,Z4149,Z502,Z502⟩,⟨(R u29 Z1472 29),Z5298,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2273,Z6210,Z2273,Z2273⟩,⟨Z2989,(R Z7149 u104 104),Z2989,Z2989⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4458 u60 60) u124 124),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1723,Z5567,Z1723,Z1723⟩,⟨(R u109 Z2420 109),Z6560,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3326,(R Z7364 u99 99),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3641,Z7748,(R u65 Z115 65)⟩,⟨Z1095,Z4782,Z1095,Z1095⟩,⟨Z1947,(R (R Z5808 u60 60) u124 124),Z1947,Z1947⟩,⟨(R (R Z2653 u20 20) u60 60),Z6801,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z332,Z3873,Z332,Z332⟩,⟨Z1329,Z5125,Z1329,Z1329⟩,⟨Z2174,Z6046,Z2174,Z2174⟩,⟨(R u103 Z2830 103),Z6982,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u12 Z522 12),Z4187,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1496 93),Z5438,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2313 109),Z6278,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3042,Z7210,Z3042,Z3042⟩⟩,⟨⟨(R u96 (R u80 Z817 80) 96),(R (R Z4579 u60 60) u124 124),(R u96 (R u80 Z817 80) 96),(R u96 (R u80 Z817 80) 96)⟩,⟨Z1757,Z5608,Z1757,Z1757⟩,⟨(R u49 Z2496 49),(R Z6606 u104 104),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3384,Z7499,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3465,Z7546,(R u65 Z22 65)⟩,⟨(R u84 Z923 84),(R (R Z4682 u60 60) u124 124),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1825,Z5648,Z1825,Z1825⟩,⟨Z2522,Z6684,Z2522,Z2522⟩⟩,⟨⟨Z218,Z3707,(R Z7784 u99 99),Z218⟩,⟨(R u24 Z1149 24),Z4864,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R (R u103 (R Z2026 u99 99) 103) u104 104),(R (R Z5863 u60 60) u124 124),(R (R u103 (R Z2026 u99 99) 103) u104 104),(R (R u103 (R Z2026 u99 99) 103) u104 104)⟩,⟨Z2748,(R Z6856 u104 104),Z2748,Z2748⟩⟩,⟨⟨(R u24 Z372 24),Z3996,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1369,Z5185,Z1369,Z1369⟩,⟨Z2209,Z6092,Z2209,Z2209⟩,⟨(R u64 (R u24 Z2860 24) 64),Z7037,(R u64 (R u24 Z2860 24) 64),(R u64 (R u24 Z2860 24) 64)⟩⟩,⟨⟨(R u12 Z580 12),Z4356,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1553,Z5498,Z1553,Z1553⟩,⟨(R u45 Z2334 45),Z6412,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u64 Z3171 64),(R Z7263 u99 99),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3536,Z7621,(R u1 Z39 1)⟩,⟨Z979,Z4714,Z979,Z979⟩,⟨Z1858,Z5694,Z1858,Z1858⟩,⟨(R u113 Z2554 113),Z6728,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z267,Z3758,Z7821,Z267⟩,⟨(R Z1199 u88 88),Z4896,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2053 u39 39),Z5968,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2774,Z6890,Z2774,Z2774⟩⟩,⟨⟨Z455,(R (R Z4040 u60 60) u124 124),Z455,Z455⟩,⟨Z1407,(R (R Z5244 u60 60) u124 124),Z1407,Z1407⟩,⟨(R Z2241 u99 99),Z6164,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z2946,Z7092,Z2946,Z2946⟩⟩,⟨⟨Z671,(R (R Z4411 u60 60) u124 124),Z671,Z671⟩,⟨(R u93 Z1595 93),Z5527,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2381,Z6510,Z2381,Z2381⟩,⟨(R u64 Z3267 64),Z7314,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3589,(R (R Z7733 u99 99) u104 104),(R u65 Z71 65)⟩,⟨(R (R u84 Z1040 84) u88 88),Z4755,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5782,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2602 113),Z6761,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z296,Z3818,Z296,Z296⟩,⟨(R u93 Z1292 93),Z5093,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2153,Z6012,Z2153,Z2153⟩,⟨Z2815,Z6930,Z2815,Z2815⟩⟩,⟨⟨(R Z506 u76 76),Z4156,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1484 93),(R (R Z5304 u60 60) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2292 u76 76) u124 124),Z6222,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R Z2993 u124 124),Z7177,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u80 Z755 80),Z4466,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1734,(R (R Z5574 u60 60) u124 124),Z1734,Z1734⟩,⟨(R u109 Z2424 109),(R Z6578 u99 99),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3337,(R Z7372 u104 104),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3647,Z7754,(R u65 Z126 65)⟩,⟨(R u24 Z1108 24),Z4804,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1956,Z5813,Z1956,Z1956⟩,⟨(R u84 Z2664 84),(R Z6830 u99 99),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u103 Z341 103),Z3878,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1337,Z5148,Z1337,Z1337⟩,⟨Z2178,Z6058,Z2178,Z2178⟩,⟨Z2835,(R Z6992 u99 99),Z2835,Z2835⟩⟩,⟨⟨Z556,(R (R Z4242 u60 60) u124 124),Z556,Z556⟩,⟨(R u29 Z1505 29),Z5442,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2317 109),Z6286,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3046 u124 124),(R Z7240 u104 104),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u80 (R Z825 u76 76) 80),Z4588,(R u80 (R Z825 u76 76) 80),(R u80 (R Z825 u76 76) 80)⟩,⟨Z1762,Z5620,Z1762,Z1762⟩,⟨(R u49 Z2505 49),(R Z6616 u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3401,Z7516,Z3401,Z3401⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3491,Z7559,(R u65 Z26 65)⟩,⟨Z927,Z4691,Z927,Z927⟩,⟨Z1829,Z5652,Z1829,Z1829⟩,⟨(R u49 Z2526 49),Z6713,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3713,(R Z7797 u104 104),(R u65 Z232 65)⟩,⟨(R u24 Z1156 24),Z4872,(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨Z2041,Z5868,Z2041,Z2041⟩,⟨Z2756,(R Z6860 u104 104),Z2756,Z2756⟩⟩,⟨⟨(R u80 Z384 80),Z4011,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1382,Z5189,Z1382,Z1382⟩,⟨Z2215,Z6114,Z2215,Z2215⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),Z7054,(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4364,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1567 29),Z5502,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2338 45),(R Z6420 u104 104),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3207 u128 128),(R Z7269 u104 104),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3547,Z7690,(R u1 Z43 1)⟩,⟨(R u84 Z1018 84),Z4719,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R (R Z1865 u99 99) u104 104),Z5700,(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨(R u113 Z2558 113),Z6738,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z277,Z3765,Z7846,Z277⟩,⟨(R u24 Z1217 24),(R (R Z4901 u60 60) u124 124),(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨(R u45 Z2084 45),Z5986,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2778,Z6904,Z2778,Z2778⟩⟩,⟨⟨Z466,Z4044,Z466,Z466⟩,⟨Z1413,(R (R Z5255 u60 60) u124 124),Z1413,Z1413⟩,⟨(R u12 Z2246 12),Z6184,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z2964,(R Z7129 u104 104),Z2964,Z2964⟩⟩,⟨⟨(R Z694 u16 16),Z4416,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5546,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2386 45),(R Z6538 u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u64 (R Z3288 u32 32) 64),Z7346,(R u64 (R Z3288 u32 32) 64),(R u64 (R Z3288 u32 32) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3595,(R Z7738 u99 99),(R u1 Z91 1)⟩,⟨(R u29 Z1056 29),Z4764,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1928,(R (R Z5786 u60 60) u124 124),Z1928,Z1928⟩,⟨(R u113 Z2614 113),Z6769,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z300,Z3843,Z300,Z300⟩,⟨Z1307,Z5102,Z1307,Z1307⟩,⟨Z2159,Z6020,Z2159,Z2159⟩,⟨(R u103 Z2819 103),(R Z6950 u99 99),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R Z511 u76 76),Z4175,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1488 93),(R (R Z5310 u60 60) u124 124),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2298 45),(R Z6258 u99 99),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z2998 u124 124),Z7182,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u80 Z759 80),Z4510,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1749,Z5580,Z1749,Z1749⟩,⟨(R Z2457 u16 16),(R Z6586 u99 99),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3357,Z7386,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3653,Z7761,(R u12 Z150 12)⟩,⟨Z1127,Z4811,Z1127,Z1127⟩,⟨Z1969,Z5839,Z1969,Z1969⟩,⟨(R u84 Z2673 84),(R Z6840 u104 104),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u103 Z346 103),Z3882,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1349,Z5159,Z1349,Z1349⟩,⟨Z2184,(R Z6068 u99 99),Z2184,Z2184⟩,⟨Z2846,(R (R Z7001 u99 99) u104 104),Z2846,Z2846⟩⟩,⟨⟨(R Z560 u76 76),Z4248,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1510 29),Z5468,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2321 109),(R Z6366 u99 99),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3050 u124 124),(R Z7248 u99 99),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4610 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1786 u39 39),Z5633,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2509 113),Z6630,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3434,Z7525,Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3455,(R Z7536 u99 99),(R u1 Z7 1)⟩,⟨(R Z904 u20 20),Z4619,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1818,Z5638,Z1818,Z1818⟩,⟨(R u113 Z2514 113),Z6662,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3675,(R (R Z7773 u99 99) u104 104),(R u84 Z177 84)⟩,⟨(R Z1142 u88 88),Z4831,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1974 u104 104),(R (R Z5851 u60 60) u124 124),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u113 Z2714 113),Z6846,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z357,Z3979,Z357,Z357⟩,⟨Z1356,Z5174,Z1356,Z1356⟩,⟨Z2189,Z6078,Z2189,Z2189⟩,⟨(R u24 Z2853 24),(R Z7010 u104 104),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u12 Z567 12),Z4331,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u96 (R u93 Z1530 93) 96),Z5476,(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨(R u109 Z2326 109),Z6378,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7253,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3500,(R (R Z7597 u99 99) u104 104),(R u65 Z31 65)⟩,⟨(R Z960 u20 20),(R (R Z4699 u60 60) u124 124),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1834,Z5675,Z1834,Z1834⟩,⟨(R u49 Z2531 49),Z6720,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z251,Z3721,(R Z7803 u104 104),Z251⟩,⟨Z1186,(R (R Z4886 u60 60) u124 124),Z1186,Z1186⟩,⟨Z2046,Z5902,Z2046,Z2046⟩,⟨Z2764,Z6869,Z2764,Z2764⟩⟩,⟨⟨Z429,Z4023,Z429,Z429⟩,⟨Z1393,Z5215,Z1393,Z1393⟩,⟨Z2225,(R Z6136 u99 99),Z2225,Z2225⟩,⟨(R u113 Z2921 113),Z7084,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4374,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u96 (R u93 Z1582 93) 96),(R (R Z5507 u60 60) u124 124),(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨(R u109 Z2359 109),Z6434,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3255,Z7281,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3569,(R Z7703 u99 99),(R u65 Z64 65)⟩,⟨(R u84 Z1029 84),(R (R Z4726 u60 60) u124 124),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R Z1870 u104 104),Z5707,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u49 Z2578 49),Z6753,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z288,Z3795,Z288,Z288⟩,⟨(R (R u24 (R Z1227 u20 20) 24) u32 32),Z5064,(R (R u24 (R Z1227 u20 20) 24) u32 32),(R (R u24 (R Z1227 u20 20) 24) u32 32)⟩,⟨(R u109 Z2122 109),(R Z5998 u104 104),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2783,Z6912,Z2783,Z2783⟩⟩,⟨⟨Z478,Z4132,Z478,Z478⟩,⟨(R u96 (R u84 Z1444 84) 96),(R (R Z5282 u60 60) u124 124),(R u96 (R u84 Z1444 84) 96),(R u96 (R u84 Z1444 84) 96)⟩,⟨(R u12 Z2260 12),(R Z6202 u104 104),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2978,(R Z7146 u104 104),Z2978,Z2978⟩⟩,⟨⟨Z715,Z4452,Z715,Z715⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5554,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6550,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3319,Z7357,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3633,(R Z7744 u104 104),(R u1 Z102 1)⟩,⟨(R u93 Z1082 93),Z4775,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1943,(R (R Z5799 u60 60) u124 124),Z1943,Z1943⟩,⟨(R (R Z2650 u20 20) u60 60),Z6774,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R Z325 u39 39),Z3861,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1323,Z5118,Z1323,Z1323⟩,⟨Z2165,Z6035,Z2165,Z2165⟩,⟨(R u103 Z2827 103),Z6956,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u12 Z518 12),Z4183,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1493 93),Z5433,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2306 45),Z6270,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3037,(R Z7206 u99 99),Z3037,Z3037⟩⟩,⟨⟨(R u96 (R u80 Z811 80) 96),Z4565,(R u96 (R u80 Z811 80) 96),(R u96 (R u80 Z811 80) 96)⟩,⟨Z1754,Z5593,Z1754,Z1754⟩,⟨(R u49 Z2493 49),(R Z6596 u99 99),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3375,(R Z7493 u104 104),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3462,(R Z7542 u104 104),(R u65 Z19 65)⟩,⟨(R u84 Z920 84),Z4667,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1822,Z5645,Z1822,Z1822⟩,⟨(R u113 Z2518 113),Z6678,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3690,(R Z7779 u99 99),(R Z189 u76 76)⟩,⟨Z1146,Z4859,Z1146,Z1146⟩,⟨(R u103 Z2023 103),(R (R Z5860 u60 60) u124 124),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2734,(R Z6851 u99 99),Z2734,Z2734⟩⟩,⟨⟨(R u24 Z365 24),Z3991,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1360,Z5179,Z1360,Z1360⟩,⟨Z2204,Z6086,Z2204,Z2204⟩,⟨(R u64 Z2857 64),Z7017,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u12 Z574 12),Z4336,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1534 93),(R (R Z5491 u60 60) u124 124),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2331 45),Z6386,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3158,(R Z7258 u99 99),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3506,(R Z7607 u104 104),(R u1 Z36 1)⟩,⟨(R u84 Z969 84),(R (R Z4710 u60 60) u124 124),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1838,Z5689,Z1838,Z1838⟩,⟨(R u113 Z2551 113),Z6724,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z262,Z3738,(R Z7808 u104 104),Z262⟩,⟨(R Z1196 u88 88),(R (R Z4891 u60 60) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2050,Z5962,Z2050,Z2050⟩,⟨Z2771,Z6876,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z446 65),Z4036,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1402,Z5229,Z1402,Z1402⟩,⟨Z2238,Z6154,Z2238,Z2238⟩,⟨(R u113 Z2934 113),Z7088,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4406,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1592 93),Z5520,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2363 109),Z6444,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3261 u128 128),(R Z7311 u99 99),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3578,(R Z7710 u104 104),(R u65 Z68 65)⟩,⟨(R (R u84 Z1036 84) u88 88),Z4732,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5776 u60 60) u124 124),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2589 49),Z6757,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z293,Z3808,Z293,Z293⟩,⟨(R u93 Z1281 93),Z5088,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2144,Z6006,Z2144,Z2144⟩,⟨Z2787,(R Z6923 u99 99),Z2787,Z2787⟩⟩,⟨⟨Z503,Z4151,Z503,Z503⟩,⟨(R u29 Z1476 29),Z5299,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2279,Z6212,Z2279,Z2279⟩,⟨Z2990,(R Z7150 u104 104),Z2990,Z2990⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4459 u60 60) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1724,(R (R Z5569 u60 60) u124 124),Z1724,Z1724⟩,⟨(R u109 Z2421 109),(R (R Z6570 u99 99) u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3327,(R Z7368 u99 99),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3642,Z7749,(R u65 Z116 65)⟩,⟨(R u24 Z1096 24),Z4783,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1948,Z5809,Z1948,Z1948⟩,⟨(R (R Z2654 u20 20) u60 60),(R Z6809 u99 99),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨(R u103 Z333 103),Z3874,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1330,Z5126,Z1330,Z1330⟩,⟨Z2175,Z6048,Z2175,Z2175⟩,⟨Z2831,(R Z6984 u104 104),Z2831,Z2831⟩⟩,⟨⟨Z531,Z4215,Z531,Z531⟩,⟨(R u93 Z1497 93),Z5439,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2314 109),Z6280,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3043,Z7212,Z3043,Z3043⟩⟩,⟨⟨(R u80 Z818 80),(R (R Z4580 u60 60) u124 124),(R u80 Z818 80),(R u80 Z818 80)⟩,⟨Z1759,Z5612,Z1759,Z1759⟩,⟨(R u49 Z2497 49),(R Z6608 u104 104),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3385,(R Z7513 u99 99),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3467,Z7547,(R u65 Z23 65)⟩,⟨(R u84 Z924 84),(R (R Z4683 u60 60) u124 124),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1826,Z5649,Z1826,Z1826⟩,⟨(R u49 Z2523 49),Z6692,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3708,(R Z7785 u99 99),(R u65 Z221 65)⟩,⟨(R u24 Z1151 24),(R (R Z4865 u60 60) u124 124),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R (R u103 Z2027 103) u104 104),Z5864,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2749,(R Z6857 u104 104),Z2749,Z2749⟩⟩,⟨⟨(R Z375 u16 16),Z3999,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1375,Z5186,Z1375,Z1375⟩,⟨Z2210,Z6094,Z2210,Z2210⟩,⟨Z2867,Z7039,Z2867,Z2867⟩⟩,⟨⟨(R u12 Z581 12),(R (R Z4358 u60 60) u124 124),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u29 Z1564 29),Z5499,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2335 45),(R Z6414 u99 99),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3183,(R Z7265 u104 104),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3540,Z7625,(R u1 Z40 1)⟩,⟨Z980,Z4715,Z980,Z980⟩,⟨Z1859,(R (R Z5695 u60 60) u124 124),Z1859,Z1859⟩,⟨(R u113 Z2555 113),Z6731,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z269,Z3759,Z7825,Z269⟩,⟨(R u24 Z1204 24),(R (R Z4898 u60 60) u124 124),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R Z2055 u39 39),Z5974,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2775,(R Z6893 u104 104),Z2775,Z2775⟩⟩,⟨⟨Z459,Z4041,Z459,Z459⟩,⟨Z1408,Z5249,Z1408,Z1408⟩,⟨Z2242,Z6171,Z2242,Z2242⟩,⟨Z2952,Z7093,Z2952,Z2952⟩⟩,⟨⟨Z688,(R (R Z4412 u60 60) u124 124),Z688,Z688⟩,⟨(R u96 (R u80 Z1638 80) 96),Z5528,(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨Z2382,Z6518,Z2382,Z2382⟩,⟨(R u64 Z3272 64),(R Z7323 u99 99),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨Z88,Z3591,(R Z7734 u99 99),Z88⟩,⟨(R (R u84 Z1041 84) u88 88),Z4758,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5783 u60 60) u124 124),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2603 113),Z6762,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z297,Z3823,Z297,Z297⟩,⟨(R u93 Z1293 93),Z5096,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2156,Z6014,Z2156,Z2156⟩,⟨(R u103 Z2816 103),Z6946,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R Z507 u76 76),Z4162,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1485 93),Z5305,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6228,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R Z2994 u124 124),(R Z7179 u99 99),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z4502 u60 60) u124 124),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1735,Z5576,Z1735,Z1735⟩,⟨Z2435,(R Z6580 u99 99),Z2435,Z2435⟩,⟨Z3351,(R Z7375 u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3649,Z7756,(R u65 Z128 65)⟩,⟨(R u24 Z1111 24),Z4808,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1957,(R (R Z5814 u60 60) u124 124),Z1957,Z1957⟩,⟨Z2666,(R Z6831 u104 104),Z2666,Z2666⟩⟩,⟨⟨(R u103 Z342 103),Z3879,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1343,Z5153,Z1343,Z1343⟩,⟨Z2180,Z6062,Z2180,Z2180⟩,⟨Z2840,(R Z6993 u104 104),Z2840,Z2840⟩⟩,⟨⟨Z557,(R (R Z4243 u60 60) u124 124),Z557,Z557⟩,⟨(R u29 Z1506 29),(R (R Z5451 u60 60) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2318 109),Z6288,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3047 u124 124),Z7241,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4595,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1763,Z5621,Z1763,Z1763⟩,⟨(R u113 Z2506 113),(R Z6618 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3403,(R Z7522 u99 99),Z3403,Z3403⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3493,Z7585,(R u65 Z27 65)⟩,⟨Z934,Z4694,Z934,Z934⟩,⟨Z1830,Z5668,Z1830,Z1830⟩,⟨(R u49 Z2527 49),Z6714,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3715,(R Z7798 u104 104),(R u65 Z233 65)⟩,⟨(R u24 Z1158 24),(R (R Z4873 u60 60) u124 124),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2042,(R (R Z5869 u60 60) u124 124),Z2042,Z2042⟩,⟨Z2757,(R Z6861 u104 104),Z2757,Z2757⟩⟩,⟨⟨(R u80 Z390 80),Z4012,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1383,(R (R Z5190 u60 60) u124 124),Z1383,Z1383⟩,⟨Z2218,Z6115,Z2218,Z2218⟩,⟨(R (R (R Z2891 u88 88) u104 104) u128 128),Z7057,(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z2891 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4366,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u29 Z1568 29),(R (R Z5503 u60 60) u124 124),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2339 45),Z6422,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3208 u128 128),(R Z7270 u104 104),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3550,Z7692,(R u1 Z44 1)⟩,⟨(R u84 Z1019 84),Z4720,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R Z1866 u99 99) u104 104),Z5701,(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨Z2574,(R Z6739 u99 99),Z2574,Z2574⟩⟩,⟨⟨Z281,Z3767,Z281,Z281⟩,⟨(R (R u24 (R Z1222 u20 20) 24) u32 32),(R (R Z4902 u60 60) u124 124),(R (R u24 (R Z1222 u20 20) 24) u32 32),(R (R u24 (R Z1222 u20 20) 24) u32 32)⟩,⟨(R u109 Z2110 109),Z5990,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2779,Z6907,Z2779,Z2779⟩⟩,⟨⟨(R u12 Z471 12),Z4046,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u12 Z1416 12),(R (R Z5274 u60 60) u124 124),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u12 Z2249 12),Z6194,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2965,(R (R Z7137 u99 99) u104 104),Z2965,Z2965⟩⟩,⟨⟨(R Z695 u16 16),Z4418,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5547,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2394 45),(R Z6540 u104 104),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u64 (R (R Z3289 u32 32) u60 60) 64),(R Z7353 u99 99),(R u64 (R (R Z3289 u32 32) u60 60) 64),(R u64 (R (R Z3289 u32 32) u60 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3602,(R Z7739 u99 99),(R u1 Z92 1)⟩,⟨(R u29 Z1057 29),(R (R Z4765 u60 60) u124 124),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1931,(R (R Z5787 u60 60) u124 124),Z1931,Z1931⟩,⟨(R u113 Z2616 113),(R Z6770 u99 99),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z308,Z3847,Z308,Z308⟩,⟨Z1310,Z5103,Z1310,Z1310⟩,⟨Z2160,Z6022,Z2160,Z2160⟩,⟨Z2820,(R Z6951 u104 104),Z2820,Z2820⟩⟩,⟨⟨Z512,(R (R Z4178 u60 60) u124 124),Z512,Z512⟩,⟨(R u93 Z1489 93),(R (R Z5311 u60 60) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2299 45),(R Z6260 u99 99),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2999,Z7185,Z2999,Z2999⟩⟩,⟨⟨Z776,Z4553,Z776,Z776⟩,⟨Z1750,(R (R Z5581 u60 60) u124 124),Z1750,Z1750⟩,⟨(R u80 Z2468 80),(R Z6588 u99 99),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3359,Z7390,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3656,(R (R Z7769 u99 99) u104 104),(R u12 Z159 12)⟩,⟨Z1128,Z4816,Z1128,Z1128⟩,⟨Z1970,(R (R Z5840 u60 60) u124 124),Z1970,Z1970⟩,⟨(R Z2675 u124 124),Z6841,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z347,Z3885,Z347,Z347⟩,⟨Z1352,Z5160,Z1352,Z1352⟩,⟨Z2185,(R Z6070 u104 104),Z2185,Z2185⟩,⟨(R u24 Z2847 24),(R Z7002 u99 99),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R Z561 u76 76),Z4251,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R Z1526 u32 32),Z5469,(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u109 Z2322 109),(R Z6368 u99 99),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3105,(R Z7249 u104 104),Z3105,Z3105⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4611 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1787 u39 39),Z5634,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2510 113),Z6634,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3437,(R (R Z7531 u99 99) u104 104),Z3437,Z3437⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36146 ok36146)
