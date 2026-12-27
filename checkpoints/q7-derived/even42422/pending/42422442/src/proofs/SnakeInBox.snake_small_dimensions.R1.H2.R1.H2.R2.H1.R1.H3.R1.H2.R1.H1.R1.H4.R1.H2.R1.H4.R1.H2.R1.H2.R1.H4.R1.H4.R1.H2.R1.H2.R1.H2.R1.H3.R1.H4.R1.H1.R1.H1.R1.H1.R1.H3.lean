import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s24573 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 95661135872035) (lf 57349) (lf 57349)) (node (lf 1908903) (lf 1008893184392560670) (lf 1908903) (lf 1908903)) (node (lf 64327135043605) (lf 747687708499165220) (lf 64327135043605) (lf 64327135043605)) (node (lf 208914457788476) (lf 135255500439656) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 13745036271621) (lf 622659) (lf 13745036271621) (lf 13745036271621)) (node (lf 97318524526737) (lf 5100798004) (lf 97318524526737) (lf 97318524526737)) (node (lf 6510321693) (lf 114359611883600) (lf 6510321693) (lf 6510321693)) (lf 3309863)) (node (node (lf 44531361898505) (lf 9664118800) (lf 44531361898505) (lf 44531361898505)) (node (lf 175926223028284) (lf 123159530176596) (lf 175926223028284) (lf 175926223028284)) (node (lf 7852597349) (lf 140746615881736) (lf 7852597349) (lf 7852597349)) (lf 3260771)) (node (node (lf 1261021641035644936) (lf 622616) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 128106595147913) (lf 1130511268139532302) (lf 128106595147913) (lf 128106595147913)) (node (lf 130307833233580) (lf 108861718052886) (lf 130307833233580) (lf 130307833233580)) (lf 4496736280))) (node (node (node (lf 1335435) (lf 117658683621428) (lf 1335435) (lf 1335435)) (node (lf 8633859947400709554314) (lf 139648580960286) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 65426915254295) (lf 1130538757407031332) (lf 65426915254295) (lf 65426915254295)) (node (lf 3195139) (lf 8560172052492199690288) (lf 3195139) (lf 3195139))) (node (node (lf 9597722763) (lf 15033720928) (lf 9597722763) (lf 9597722763)) (node (lf 11437512784544503578646) (lf 15033172020) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8523603999) (lf 1108013062084804712) (lf 8523603999) (lf 8523603999)) (lf 3424567)) (node (node (lf 114910844559497) (lf 117657408552976) (lf 114910844559497) (lf 114910844559497)) (node (lf 97926681115943859833552900) (lf 882790748243132424) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15369543845) (lf 936825694213242892) (lf 15369543845) (lf 15369543845)) (lf 3244399)) (node (node (lf 10478164998020038606860) (lf 94568469331996) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 59928820162573) (lf 747682760227078164) (lf 59928820162573) (lf 59928820162573)) (node (lf 1144045712696983726) (lf 114360215797796) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 774708756574732316))) (node (node (node (lf 10000343173) (lf 1335350) (lf 10000343173) (lf 10000343173)) (node (lf 8707709976289488486540) (lf 117659287601196) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48934106505241) (lf 891809493645049904) (lf 48934106505241) (lf 48934106505241)) (node (lf 3244301) (lf 1153049061109858372) (lf 3244301) (lf 3244301))) (node (node (lf 95118293049483) (lf 6346382602065745772560) (lf 95118293049483) (lf 95118293049483)) (node (lf 2056363) (lf 15033172022) (lf 2056363) (lf 2056363)) (node (lf 1585320401323098192) (lf 1153003977105915912) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3293509)) (node (node (lf 29139004497941) (lf 94562295316504) (lf 29139004497941) (lf 29139004497941)) (node (lf 13490512007) (lf 698140415009931276) (lf 13490512007) (lf 13490512007)) (node (lf 16577847527) (lf 1153018271159943182) (lf 16577847527) (lf 16577847527)) (lf 3391869)) (node (node (lf 999903581552459926) (lf 954848888547180572) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 14966907023) (lf 1044920335768289302) (lf 14966907023) (lf 14966907023)) (node (lf 7852433461) (lf 127555160834096) (lf 7852433461) (lf 7852433461)) (lf 783715955963707422))) (node (node (node (lf 2617368583) (lf 1597504) (lf 2617368583) (lf 2617368583)) (node (lf 131404458762415) (lf 954858784151928878) (lf 131404458762415) (lf 131404458762415)) (node (lf 2056413) (lf 1130533261996294212) (lf 2056413) (lf 2056413)) (lf 3522845)) (node (node (lf 96217938927759) (lf 774698305040252944) (lf 96217938927759) (lf 96217938927759)) (node (lf 1564735) (lf 17046683712) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 882780299661443080) (lf 1925349) (lf 1925349)) (lf 3490135)) (node (node (lf 47830836387863) (lf 139646432870424) (lf 47830836387863) (lf 47830836387863)) (node (lf 48933703852101) (lf 1062934733606715404) (lf 48933703852101) (lf 48933703852101)) (node (lf 1908937) (lf 130851816718356) (lf 1908937) (lf 1908937)) (lf 774708755769425936)) (node (node (lf 1026915284114751620) (lf 774706002426953758) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15101206673) (lf 13959913552) (lf 15101206673) (lf 15101206673)) (node (lf 1144050111280365782) (lf 127556637229126) (lf 1144050111280365782) (lf 1144050111280365782)) (lf 783720904101576748)))) (node (node (node (node (lf 548871) (lf 900827139535339566) (lf 548871) (lf 548871)) (node (lf 1908901) (lf 109961766567966) (lf 1908901) (lf 1908901)) (node (lf 117112149942421) (lf 891802896575283236) (lf 117112149942421) (lf 117112149942421)) (node (lf 1720444884026638398) (lf 135255903092846) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 9740205143286557491204) (lf 14227767363) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 3691421747) (lf 139646432968756) (lf 3691421747) (lf 3691421747)) (node (lf 6241755165) (lf 1130534362313244752) (lf 6241755165) (lf 6241755165)) (lf 3457325)) (node (node (lf 44533509398541) (lf 954842291477413904) (lf 44533509398541) (lf 44533509398541)) (node (lf 565315) (lf 139653010145376) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 78074720927756) (lf 7315693637) (lf 7315693637)) (lf 3211625)) (node (node (lf 1269787) (lf 14362001432) (lf 1269787) (lf 1269787)) (node (lf 128107132035209) (lf 85221681332238) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906668716) (lf 135249997512726) (lf 15906668716) (lf 15906668716)) (lf 13086752792))) (node (node (node (lf 1089541) (lf 548916) (lf 1089541) (lf 1089541)) (node (lf 59926672416805) (lf 94563100688428) (lf 59926672416805) (lf 59926672416805)) (node (lf 135804116164759) (lf 891803996086911014) (lf 135804116164759) (lf 135804116164759)) (node (lf 3293443) (lf 8707800048277673082928) (lf 3293443) (lf 3293443))) (node (node (lf 13624270987) (lf 17046986878) (lf 13624270987) (lf 13624270987)) (node (lf 516139) (lf 116553870213174) (lf 516139) (lf 516139)) (node (lf 15101321375) (lf 1130538762373087342) (lf 15101321375) (lf 15101321375)) (lf 3473723)) (node (node (lf 936845489248256136) (lf 85766202163224) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 125908377182341) (lf 936833943771676680) (lf 125908377182341) (lf 125908377182341)) (node (lf 7986815079) (lf 90169483231246) (lf 7986815079) (lf 7986815079)) (lf 3482023)) (node (node (lf 990878240020267148) (lf 85766202359836) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 100344827939109294114947084) (lf 936833944576983060) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577896691) (lf 17181212708) (lf 16577896691) (lf 16577896691)) (lf 89620667088924))) (node (node (node (lf 11074117765) (lf 109955995164736) (lf 11074117765) (lf 11074117765)) (node (lf 26941189349415) (lf 95662612316206) (lf 26941189349415) (lf 26941189349415)) (node (lf 53332287234073) (lf 1044931880975925296) (lf 53332287234073) (lf 53332287234073)) (node (lf 3490065) (lf 1062958370959065158) (lf 3490065) (lf 3490065))) (node (node (lf 95118293049477) (lf 85771570872336) (lf 95118293049477) (lf 95118293049477)) (node (lf 4362575925) (lf 954873077803057216) (lf 4362575925) (lf 4362575925)) (node (lf 123709958095056) (lf 107761266884616) (lf 123709958095056) (lf 123709958095056)) (lf 3227975)) (node (node (lf 46732801187861) (lf 1144008871808172056) (lf 46732801187861) (lf 46732801187861)) (node (lf 8486466154191170060422) (lf 1130493675819008012) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781927) (lf 7674521155976508391444) (lf 16577781927) (lf 16577781927)) (lf 3506557)) (node (node (lf 319523) (lf 109961632350236) (lf 319523) (lf 319523)) (node (lf 1071971074081079438) (lf 11007123492) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 134706416615636) (lf 135251742343216) (lf 134706416615636) (lf 134706416615636)) (lf 89620801388574))) (node (node (node (lf 4765048839) (lf 109964249628744) (lf 4765048839) (lf 4765048839)) (node (lf 8781505959783715651750) (lf 116559910174766) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 2056415) (lf 1130537660042870852) (lf 2056415) (lf 2056415)) (lf 3473695)) (node (node (lf 10671480971) (lf 94567664025616) (lf 10671480971) (lf 10671480971)) (node (lf 8523358271) (lf 8265096218100487585864) (lf 8523358271) (lf 8523358271)) (node (lf 1925351) (lf 7674737322161552801800) (lf 1925351) (lf 1925351)) (lf 3539291)) (node (node (lf 84023517438318590189256710) (lf 442392) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 48933166948361) (lf 1098963530625744908) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040960235) (lf 7305793440084505690132) (lf 16040960235) (lf 16040960235)) (lf 89619861766160)) (node (node (lf 10846928735012479320070) (lf 783713201681711134) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7718215763) (lf 15570526312) (lf 7718215763) (lf 7718215763)) (node (lf 2105591) (lf 13959364688) (lf 2105591) (lf 2105591)) (lf 94568939175980)))) (node (node (node (node (lf 1204357) (lf 11678277678) (lf 1204357) (lf 1204357)) (node (lf 15637815433) (lf 10603823134) (lf 15637815433) (lf 15637815433)) (node (lf 1098999269653364932) (lf 1044925283906158628) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9445881521099734106334) (lf 17181884534) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 13490004103) (lf 1144030866671910996) (lf 13490004103) (lf 13490004103)) (node (lf 64324987412517) (lf 117653516156980) (lf 64324987412517) (lf 64324987412517)) (node (lf 14832803997) (lf 138004547862616) (lf 14832803997) (lf 14832803997)) (lf 3178801)) (node (node (lf 79724190736521) (lf 7822320286348798918672) (lf 79724190736521) (lf 79724190736521)) (node (lf 1614019) (lf 698139315229851656) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 96766418878476) (lf 6778560549) (lf 6778560549)) (lf 3342697)) (node (node (lf 1286299) (lf 711654506655629340) (lf 1286299) (lf 1286299)) (node (lf 1044949476249747592) (lf 1071941932995690510) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1648378493627318318) (lf 1153030366324899862) (lf 1648378493627318318) (lf 1648378493627318318)) (lf 116559171977240))) (node (node (node (lf 4630585349) (lf 4496818230) (lf 4630585349) (lf 4630585349)) (node (lf 90673421238059478307651620) (lf 1144008871808253996) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1108007568553951382) (lf 137999850078246) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3547567) (lf 1153052358302613552) (lf 3547567) (lf 3547567))) (node (node (lf 24740957921293) (lf 711647907975200784) (lf 24740957921293) (lf 24740957921293)) (node (lf 1548459) (lf 13422362678) (lf 1548459) (lf 1548459)) (node (lf 2089183) (lf 81372987424776) (lf 2089183) (lf 2089183)) (lf 3408193)) (node (node (lf 14161191059) (lf 783713199668314136) (lf 14161191059) (lf 14161191059)) (node (lf 8412670170696942895236) (lf 1062934733338279944) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927751) (lf 9530179598) (lf 7449927751) (lf 7449927751)) (lf 3162487)) (node (node (lf 1302559) (lf 1144000075715215388) (lf 1302559) (lf 1302559)) (node (lf 14966988999) (lf 1130534358286712852) (lf 14966988999) (lf 14966988999)) (node (lf 16309182643) (lf 11140792358) (lf 16309182643) (lf 16309182643)) (lf 107212853313564))) (node (node (node (lf 13221798021) (lf 116553870237760) (lf 13221798021) (lf 13221798021)) (node (lf 61027123601455) (lf 11677384750) (lf 61027123601455) (lf 61027123601455)) (node (lf 778323) (lf 1107982275759226928) (lf 778323) (lf 778323)) (node (lf 3408153) (lf 8707908152260916215888) (lf 3408153) (lf 3408153))) (node (node (lf 774704907479523466) (lf 711647910256951312) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 4094074925) (lf 117653516156992) (lf 4094074925) (lf 4094074925)) (node (lf 140752589652176) (lf 127552476479496) (lf 140752589652176) (lf 140752589652176)) (lf 3457353)) (node (node (lf 85771907383428) (lf 95662612267032) (lf 85771907383428) (lf 85771907383428)) (node (lf 57729259987013) (lf 882790748511567884) (lf 57729259987013) (lf 57729259987013)) (node (lf 197919140266084) (lf 91269397528596) (lf 197919140266084) (lf 197919140266084)) (lf 3408255)) (node (node (lf 1368227) (lf 1144000075715411996) (lf 1368227) (lf 1368227)) (node (lf 1712209) (lf 11811553307) (lf 1712209) (lf 1712209)) (node (lf 69826975031351) (lf 13154058308) (lf 69826975031351) (lf 69826975031351)) (lf 954852741804097566))) (node (node (node (lf 13355786375) (lf 13422362691) (lf 13355786375) (lf 13355786375)) (node (lf 8781505959233624260750) (lf 9371954891426951331886) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728667) (lf 108862053744710) (lf 1728667) (lf 1728667)) (lf 3195173)) (node (node (lf 11745222791) (lf 783705505100316688) (lf 11745222791) (lf 11745222791)) (node (lf 4228243487) (lf 139651399532616) (lf 4228243487) (lf 4228243487)) (node (lf 1990891) (lf 936823495189987336) (lf 1990891) (lf 1990891)) (lf 3440993)) (node (node (lf 963857191810515078) (lf 117653516058648) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 57729796874249) (lf 1130484879860072462) (lf 57729796874249) (lf 57729796874249)) (node (lf 1941613) (lf 8560181044298291658772) (lf 1941613) (lf 1941613)) (lf 10939924496)) (node (node (lf 15503515783) (lf 86866519293982) (lf 15503515783) (lf 15503515783)) (node (lf 16309215443) (lf 16846274670) (lf 16309215443) (lf 16309215443)) (node (lf 2007273) (lf 17181573200) (lf 2007273) (lf 2007273)) (lf 94568939356204)))) (node (node (node (node (lf 1204359) (lf 13086752820) (lf 1204359) (lf 1204359)) (node (lf 3154468875) (lf 117658348077086) (lf 3154468875) (lf 3154468875)) (node (lf 1098999269653250196) (lf 1130534359360454692) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 17249067233) (lf 1071947978161979430) (lf 17249067233) (lf 17249067233))) (node (node (lf 900799099506311300) (lf 14362894422) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11363716799950764785684) (lf 14227767348) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 8523620447) (lf 1062977065811017832) (lf 8523620447) (lf 8523620447)) (lf 3391797)) (node (node (lf 114908697059465) (lf 9664299024) (lf 114908697059465) (lf 114908697059465)) (node (lf 1613893) (lf 738675560167014408) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 129751768203276) (lf 15906676933) (lf 15906676933)) (lf 3244397)) (node (node (lf 1286173) (lf 774704901304713244) (lf 1286173) (lf 1286173)) (node (lf 1925323) (lf 1107970730014720014) (lf 1925323) (lf 1925323)) (node (lf 17114718439) (lf 140747555405846) (lf 17114718439) (lf 17114718439)) (lf 1335320))) (node (node (node (lf 2483200005) (lf 116553870237750) (lf 2483200005) (lf 2483200005)) (node (lf 130303739076749) (lf 109962706092076) (lf 130303739076749) (lf 130303739076749)) (node (lf 53332287348821) (lf 1098969578946330662) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326217) (lf 1153035866970128452) (lf 3326217) (lf 3326217))) (node (node (lf 42334217805837) (lf 900799095143333904) (lf 42334217805837) (lf 42334217805837)) (node (lf 1564827) (lf 139646433067062) (lf 1564827) (lf 1564827)) (node (lf 12986944728738600517712) (lf 1153002877594271752) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3522881)) (node (node (lf 1220629) (lf 10603446296) (lf 1220629) (lf 1220629)) (node (lf 12027664485213765386246) (lf 1130537656016338952) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 6912794663) (lf 17181032462) (lf 6912794663) (lf 6912794663)) (lf 3449251)) (node (node (lf 10551960982613777399822) (lf 1008892084880850972) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 16040681671) (lf 882790749182656534) (lf 16040681671) (lf 16040681671)) (node (lf 7852679221) (lf 107763951239216) (lf 7852679221) (lf 7852679221)) (lf 10469531676))) (node (node (node (lf 1543577607) (lf 123156241842240) (lf 1543577607) (lf 1543577607)) (node (lf 34637770711055) (lf 1144009971319963694) (lf 34637770711055) (lf 34637770711055)) (node (lf 12765570287955020955674) (lf 107762542116932) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3391773) (lf 9003074085033454960744) (lf 3391773) (lf 3391773))) (node (node (lf 25839664226315) (lf 9371657637358869921808) (lf 25839664226315) (lf 25839664226315)) (node (lf 499757) (lf 1008923970718318656) (lf 499757) (lf 499757)) (node (lf 843843) (lf 17180983304) (lf 843843) (lf 843843)) (lf 3424597)) (node (node (lf 954848892909928580) (lf 4295393304) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 44535120453641) (lf 936833944040112140) (lf 44535120453641) (lf 44535120453641)) (node (lf 197919140249672) (lf 114359142055956) (lf 197919140249672) (lf 197919140249672)) (lf 13086654499)) (node (node (lf 10773348923200854310916) (lf 123155772080156) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 53331750363153) (lf 16845930564) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114783987) (lf 135253084520516) (lf 17114783987) (lf 17114783987)) (lf 10940039198))) (node (node (node (lf 11208417415) (lf 116561319460940) (lf 11208417415) (lf 11208417415)) (node (lf 35737416622097) (lf 123151745204276) (lf 35737416622097) (lf 35737416622097)) (node (lf 1810525) (lf 1071965573368102982) (lf 1810525) (lf 1810525)) (lf 3326245)) (node (node (lf 9346855575561) (lf 79169132593168) (lf 9346855575561) (lf 9346855575561)) (node (lf 17114325167) (lf 15033172044) (lf 17114325167) (lf 17114325167)) (node (lf 1990819) (lf 1062924286098604040) (lf 1990819) (lf 1990819)) (lf 3539297)) (node (node (lf 13745439023113) (lf 954873077803057176) (lf 13745439023113) (lf 13745439023113)) (node (lf 128106595147973) (lf 1130493675953225742) (lf 128106595147973) (lf 128106595147973)) (node (lf 59930162339885) (lf 8707908119275567382548) (lf 59930162339885) (lf 59930162339885)) (lf 89620666875928)) (node (node (lf 15637733541) (lf 1008893184392478750) (lf 15637733541) (lf 15637733541)) (node (lf 64327403610181) (lf 16846340214) (lf 64327403610181) (lf 64327403610181)) (node (lf 2056435) (lf 16375513176) (lf 2056435) (lf 2056435)) (lf 11544059948))))) (node (node (node (node (node (lf 90117) (lf 95668450803758) (lf 90117) (lf 90117)) (node (lf 15637733513) (lf 10603724830) (lf 15637733513) (lf 15637733513)) (node (lf 102762089264516544363790356) (lf 1130494776941264932) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2089087) (lf 17181769832) (lf 2089087) (lf 2089087))) (node (node (lf 40133852274697) (lf 1597516) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879702673) (lf 116553870213172) (lf 11879702673) (lf 11879702673)) (node (lf 761941) (lf 1044949473161969744) (lf 761941) (lf 761941)) (lf 3326247)) (node (node (lf 44533509398543) (lf 1143993478645465104) (lf 44533509398543) (lf 44533509398543)) (node (lf 1441187619047702576) (lf 139652204838996) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7047258181) (lf 8707908112678497615880) (lf 7047258181) (lf 7047258181)) (lf 3309923)) (node (node (lf 1261056275853262868) (lf 139646433067032) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 128107132035269) (lf 891797947900542990) (lf 128107132035269) (lf 128107132035269)) (node (lf 130307833233580) (lf 10067050518) (lf 130307833233580) (lf 130307833233580)) (lf 4295254040))) (node (node (node (lf 1335443) (lf 123156241842228) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 783720898263105580) (lf 1417261) (lf 1417261)) (node (lf 65426780905495) (lf 140748495478820) (lf 65426780905495) (lf 65426780905495)) (node (lf 3219847) (lf 891809489148756016) (lf 3219847) (lf 3219847))) (node (node (lf 11476770955) (lf 15033172035) (lf 11476770955) (lf 11476770955)) (node (lf 516157) (lf 1144037459110920244) (lf 516157) (lf 516157)) (node (lf 15101321431) (lf 1071986464089030764) (lf 15101321431) (lf 15101321431)) (lf 3359035)) (node (node (lf 792713258540826760) (lf 123154966773776) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 125908377215173) (lf 1130511267736879112) (lf 125908377215173) (lf 125908377215173)) (node (lf 9003074085041038983332) (lf 8560226075896518934540) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3260783)) (node (node (lf 85837127663780156267462668) (lf 8264925057125391384604) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 59928551661581) (lf 882790749048438804) (lf 59928551661581) (lf 59928551661581)) (node (lf 7986913395) (lf 127554355527716) (lf 7986913395) (lf 7986913395)) (lf 878296495806578716))) (node (node (node (lf 11074084997) (lf 548918) (lf 11074084997) (lf 11074084997)) (node (lf 8707709974640019669132) (lf 9371909854331165917228) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53332287332425) (lf 936845489918836784) (lf 53332287332425) (lf 53332287332425)) (node (lf 3162383) (lf 936857580050448454) (lf 3162383) (lf 3162383))) (node (node (lf 86321394720901) (lf 702640710196887568) (lf 86321394720901) (lf 86321394720901)) (node (lf 2056347) (lf 1144037459110920246) (lf 2056347) (lf 2056347)) (node (lf 141302345490641) (lf 90169080578056) (lf 141302345490641) (lf 141302345490641)) (lf 3342661)) (node (node (lf 46731190542357) (lf 94563100622872) (lf 46731190542357) (lf 46731190542357)) (node (lf 118210990497927) (lf 10403020812) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911047) (lf 1071934784022446094) (lf 16040911047) (lf 16040911047)) (lf 3416479)) (node (node (lf 999903581552459918) (lf 10469507100) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 16040648847) (lf 1130534358420930582) (lf 16040648847) (lf 16040648847)) (node (lf 13724904574675183108148) (lf 129754184122416) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 89620801290270))) (node (node (node (lf 4764852231) (lf 139648916504640) (lf 4764852231) (lf 4764852231)) (node (lf 131403384971407) (lf 1008901980485681198) (lf 131403384971407) (lf 131403384971407)) (node (lf 1810587) (lf 1071964473856475204) (lf 1810587) (lf 1810587)) (lf 3359007)) (node (node (lf 10671497359) (lf 7379472327789397770256) (lf 10671497359) (lf 10671497359)) (node (lf 4362592311) (lf 954873077803089992) (lf 4362592311) (lf 4362592311)) (node (lf 1990885) (lf 8560172030501967134728) (lf 1990885) (lf 1990885)) (lf 3277145)) (node (node (lf 47832447000599) (lf 4295409688) (lf 47832447000599) (lf 47832447000599)) (node (lf 57729796874309) (lf 1130533258238197772) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925227) (lf 134150351650836) (lf 1925227) (lf 1925227)) (lf 774698305241579536)) (node (node (lf 1368103) (lf 94568603549726) (lf 1368103) (lf 1368103)) (node (lf 123159329702032) (lf 720923) (lf 123159329702032) (lf 123159329702032)) (node (lf 17249001717) (lf 129755660517446) (lf 17249001717) (lf 17249001717)) (lf 783720897659125804)))) (node (node (node (node (lf 77978150488493595035746308) (lf 95662612267043) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637717129) (lf 9371846796239801221150) (lf 15637717129) (lf 15637717129)) (node (lf 134705007206597) (lf 1130512369127571492) (lf 134705007206597) (lf 134705007206597)) (node (lf 141304358953151) (lf 17181818990) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 9740205143287027277830) (lf 14228676692) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 7717953587) (lf 954873077803057204) (lf 7717953587) (lf 7717953587)) (node (lf 761885) (lf 1098992668690514000) (lf 761885) (lf 761885)) (lf 3506477)) (node (node (lf 44533509398537) (lf 9664200720) (lf 44533509398537) (lf 44533509398537)) (node (lf 581699) (lf 698134917183275016) (lf 581699) (lf 581699)) (node (lf 7315693605) (lf 81373255860236) (lf 7315693605) (lf 7315693605)) (lf 3228009)) (node (node (lf 237595) (lf 15033171992) (lf 237595) (lf 237595)) (node (lf 1044949476249747652) (lf 137998239465486) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1957999) (lf 17181098006) (lf 1957999) (lf 1957999)) (lf 109964249595928))) (node (node (node (lf 872488965) (lf 1597492) (lf 872488965) (lf 872488965)) (node (lf 59926672416781) (lf 954857684640104492) (lf 59926672416781) (lf 59926672416781)) (node (lf 135804116066455) (lf 1130512369261789222) (lf 135804116066455) (lf 135804116066455)) (node (lf 3350935) (lf 1044931877553242160) (lf 3350935) (lf 3350935))) (node (node (lf 7453250302387237781643) (lf 17046683715) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 417835) (lf 123151745286198) (lf 417835) (lf 417835)) (node (lf 1827031) (lf 76974940848136) (lf 1827031) (lf 1827031)) (lf 3506491)) (node (node (lf 936845489248239752) (lf 900805692213133336) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1026937276696404162) (lf 85221278679048) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7047274567) (lf 91268994875406) (lf 7047274567) (lf 7047274567)) (lf 3539315)) (node (node (lf 990895282651873428) (lf 900805692213329948) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 14027415751) (lf 85222083985428) (lf 14027415751) (lf 14027415751)) (node (lf 16443662547) (lf 96768163708966) (lf 16443662547) (lf 16443662547)) (lf 89620667170844))) (node (node (node (lf 13221601413) (lf 10939367488) (lf 13221601413) (lf 13221601413)) (node (lf 26941189349391) (lf 954858784151732270) (lf 26941189349391) (lf 26941189349391)) (node (lf 12691760790363645214744) (lf 1062946279485440048) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3522833) (lf 8707908146763358076998) (lf 3522833) (lf 3522833))) (node (node (lf 6346382602072256233604) (lf 6420178585559972954128) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4362575917) (lf 1008916274136809536) (lf 4362575917) (lf 4362575917)) (node (lf 140752589668572) (lf 108860778528776) (lf 140752589668572) (lf 140752589668572)) (lf 3260743)) (node (node (lf 83418980840614172431630340) (lf 95661001654296) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1646665) (lf 747682759690207244) (lf 1646665) (lf 1646665)) (node (lf 15503777959) (lf 675621313871790100) (lf 15503777959) (lf 15503777959)) (lf 3539325)) (node (node (lf 352291) (lf 954848888547278876) (lf 352291) (lf 352291)) (node (lf 1071978771065159822) (lf 16845668388) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 2023543) (lf 17181311024) (lf 2023543) (lf 2023543)) (lf 86865915412510))) (node (node (node (lf 9597689991) (lf 954873077803057219) (lf 9597689991) (lf 9597689991)) (node (lf 8781442908838841073806) (lf 117659421818926) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1826971) (lf 1107993270875504708) (lf 1826971) (lf 1826971)) (lf 3490079)) (node (node (lf 11745222795) (lf 783705503623921680) (lf 11745222795) (lf 11745222795)) (node (lf 4228309039) (lf 116561655005256) (lf 4228309039) (lf 4228309039)) (node (lf 1990887) (lf 891787498916200456) (lf 1990887) (lf 1990887)) (lf 3318163)) (node (node (lf 118208171532435) (lf 109955995140120) (lf 118208171532435) (lf 118208171532435)) (node (lf 57729259970569) (lf 1107970729880502284) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943819) (lf 882786896731209748) (lf 16040943819) (lf 16040943819)) (lf 89619861782544)) (node (node (lf 10847144907794593103878) (lf 95668115193886) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14430150867) (lf 16846225512) (lf 14430150867) (lf 14430150867)) (node (lf 2023657) (lf 127557308317776) (lf 2023657) (lf 2023657)) (lf 94568939257900)))) (node (node (node (node (lf 1335429) (lf 11677491246) (lf 1335429) (lf 1335429)) (node (lf 1908873) (lf 1144001175227039774) (lf 1908873) (lf 1908873)) (node (lf 990909030104334484) (lf 1062939682415673380) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9445881521099733975230) (lf 8707908128071660404772) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 9731907717) (lf 1008923975214694486) (lf 9731907717) (lf 9731907717)) (node (lf 64325524299813) (lf 123151745384500) (lf 64325524299813) (lf 64325524299813)) (node (lf 123160135106716) (lf 130852286480472) (lf 123160135106716) (lf 123160135106716)) (lf 3211569)) (node (node (lf 97316511015053) (lf 7896107262643771342864) (lf 97316511015053) (lf 97316511015053)) (node (lf 1630403) (lf 1130484879457419272) (lf 1630403) (lf 1630403)) (node (lf 15906709733) (lf 107761535320076) (lf 15906709733) (lf 15906709733)) (lf 3506539)) (node (node (lf 1302683) (lf 711654507326717980) (lf 1302683) (lf 1302683)) (node (lf 1044949476249731208) (lf 1130534357884059662) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 17114718443) (lf 936831191771381782) (lf 17114718443) (lf 17114718443)) (lf 117653516083224))) (node (node (node (lf 1409392645) (lf 13086752822) (lf 1409392645) (lf 1409392645)) (node (lf 90673421238059478307651596) (lf 11543248940) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1108003719927611542) (lf 1044926383417786406) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3178761) (lf 936856480538820676) (lf 3178761) (lf 3178761))) (node (node (lf 42333143965709) (lf 783705503086870544) (lf 42333143965709) (lf 42333143965709)) (node (lf 1548443) (lf 116553870311478) (lf 1548443) (lf 1548443)) (node (lf 1826975) (lf 7674512142180183867400) (lf 1826975) (lf 1826975)) (lf 3440961)) (node (node (lf 12013723795) (lf 86864908501016) (lf 12013723795) (lf 12013723795)) (node (lf 1026937276495052932) (lf 1130533257969762312) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449927719) (lf 127552879132686) (lf 7449927719) (lf 7449927719)) (lf 3211639)) (node (node (lf 10551816850382935736334) (lf 85766202376220) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 16040730823) (lf 738675561106538518) (lf 16040730823) (lf 16040730823)) (node (lf 9224480056519836713138) (lf 130853024677926) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 954852741669879836))) (node (node (node (lf 7231862348606289805445) (lf 116561319460928) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 61026184060943) (lf 1144009971319881774) (lf 61026184060943) (lf 61026184060943)) (node (lf 778315) (lf 891820488761327684) (lf 778315) (lf 778315)) (node (lf 3424537) (lf 1062977062656868440) (lf 3424537) (lf 3424537))) (node (node (lf 774704907278172292) (lf 7379409277394614468624) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 4094074909) (lf 622656) (lf 4094074909) (lf 4094074909)) (node (lf 843877) (lf 129751499767816) (lf 843877) (lf 843877)) (lf 3457357)) (node (node (lf 954848892909928580) (lf 963865983540641816) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 40136939708425) (lf 1130511268005314572) (lf 40136939708425) (lf 40136939708425)) (node (lf 1621353597059760200) (lf 96766955749396) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3441023)) (node (node (lf 1400995) (lf 116558702215196) (lf 1400995) (lf 1400995)) (node (lf 53331750395977) (lf 11812429872) (lf 53331750395977) (lf 53331750395977)) (node (lf 65427854778423) (lf 127556503011396) (lf 65427854778423) (lf 65427854778423)) (lf 963859941058854942))) (node (node (node (lf 10134610055) (lf 13423370312) (lf 10134610055) (lf 10134610055)) (node (lf 1450033) (lf 139649654702126) (lf 1450033) (lf 1450033)) (node (lf 2056395) (lf 138001997561926) (lf 2056395) (lf 2056395)) (lf 3227941)) (node (node (lf 11745353871) (lf 7895990169053459496976) (lf 11745353871) (lf 11745353871)) (node (lf 8523341871) (lf 14227767372) (lf 8523341871) (lf 8523341871)) (node (lf 1925315) (lf 8560226073697495678984) (lf 1925315) (lf 1925315)) (lf 3473761)) (node (node (lf 117658348609682) (lf 123151745286168) (lf 117658348609682) (lf 117658348609682)) (node (lf 57730333745161) (lf 698140415144149006) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315742797) (lf 936830092259754004) (lf 7315742797) (lf 7315742797)) (lf 9664225296)) (node (node (lf 1035923583015338118) (lf 954849988058710046) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14430134419) (lf 16846323828) (lf 14430134419) (lf 14430134419)) (node (lf 2105577) (lf 15570108504) (lf 2105577) (lf 2105577)) (lf 107213927055404)))) (node (node (node (node (lf 1335431) (lf 109955995164724) (lf 1335431) (lf 1335431)) (node (lf 7181033515) (lf 9371909846634584522782) (lf 7181033515) (lf 7181033515)) (node (lf 1761367) (lf 1098968479434702884) (lf 1761367) (lf 1761367)) (node (lf 17249059040) (lf 8707908129171172032550) (lf 17249059040) (lf 17249059040))) (node (node (lf 1138699) (lf 1144031964036055126) (lf 1138699) (lf 1138699)) (node (lf 65424633159703) (lf 1144030862041055284) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510338079) (lf 1130533264412213352) (lf 6510338079) (lf 6510338079)) (lf 3424565)) (node (node (lf 114910844559503) (lf 1143993478645645328) (lf 114910844559503) (lf 114910844559503)) (node (lf 46734412161093) (lf 1130493675550572552) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676901) (lf 134149814779916) (lf 15906676901) (lf 15906676901)) (lf 3309933)) (node (node (lf 10478020865789331144716) (lf 774704901438930972) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1663115) (lf 698140415546802196) (lf 1663115) (lf 1663115)) (node (lf 140203773452463) (lf 8707908120375079010326) (lf 140203773452463) (lf 140203773452463)) (lf 548888))) (node (node (node (lf 4630683653) (lf 117658683621430) (lf 4630683653) (lf 4630683653)) (node (lf 6936768500368374268044) (lf 954857684640301100) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 48934106603593) (lf 1107976778201088038) (lf 48934106603593) (lf 48934106603593)) (node (lf 3490059) (lf 1044942872669519940) (lf 3490059) (lf 3490059))) (node (node (lf 80999653353768227677749252) (lf 954842291477086224) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 2056383) (lf 14227767350) (lf 2056383) (lf 2056383)) (node (lf 1585320401457348696) (lf 82472499068936) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3547567)) (node (node (lf 15944596496403) (lf 1144001175226662936) (lf 15944596496403) (lf 15944596496403)) (node (lf 12027736542807803314182) (lf 1130538755527983112) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040927463) (lf 747675609374965774) (lf 16040927463) (lf 16040927463)) (lf 3187075)) (node (node (lf 105014031999119) (lf 10469425180) (lf 105014031999119) (lf 105014031999119)) (node (lf 13624729743) (lf 891797948437413910) (lf 13624729743) (lf 13624729743)) (node (lf 64329148440629) (lf 108863462883376) (lf 64329148440629) (lf 64329148440629)) (lf 13087506460))) (node (node (node (lf 2617319431) (lf 524323) (lf 2617319431) (lf 2617319431)) (node (lf 61026049777679) (lf 900815588086579246) (lf 61026049777679) (lf 61026049777679)) (node (lf 1827037) (lf 138001863344196) (lf 1827037) (lf 1827037)) (lf 3440925)) (node (node (lf 25840603766799) (lf 6420241635954756255760) (lf 25840603766799) (lf 25840603766799)) (node (lf 499741) (lf 14362001472) (lf 499741) (lf 499741)) (node (lf 942147) (lf 738665111585325064) (lf 942147) (lf 942147)) (lf 3539285)) (node (node (lf 116558702747780) (lf 109955995041816) (lf 116558702747780) (lf 116558702747780)) (node (lf 57730333745223) (lf 85221547114508) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638257865) (lf 9932832788) (lf 15638257865) (lf 15638257865)) (lf 89619861536784)) (node (node (lf 10773348927598900822020) (lf 9371954881531346681884) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12396644407632368042000) (lf 13288128539) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16577880279) (lf 17181474884) (lf 16577880279) (lf 16577880279)) (lf 10603749406))) (node (node (node (lf 13355901063) (lf 117660831105100) (lf 13355901063) (lf 13355901063)) (node (lf 35737416605713) (lf 442420) (lf 35737416605713) (lf 35737416605713)) (node (lf 6510321749) (lf 1130534361642156102) (lf 6510321749) (lf 6510321749)) (lf 3162407)) (node (node (lf 26939175854093) (lf 954842291477315600) (lf 26939175854093) (lf 26939175854093)) (node (lf 17114325151) (lf 17046683724) (lf 17114325151) (lf 17114325151)) (node (lf 8929278100447367282850) (lf 1071931485487562760) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162467)) (node (node (lf 48929945346069) (lf 1008916274136809496) (lf 48929945346069) (lf 48929945346069)) (node (lf 110514274869385) (lf 747682759824424974) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315497005) (lf 90170020102166) (lf 7315497005) (lf 7315497005)) (lf 86865915133976)) (node (node (lf 1450151) (lf 10603642910) (lf 1450151) (lf 1450151)) (node (lf 48933972254741) (lf 2097179) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056427) (lf 16509747288) (lf 2056427) (lf 2056427)) (lf 11543273516))))) (node (node (node (node (node (lf 548869) (lf 95668450885678) (lf 548869) (lf 548869)) (node (lf 1450149) (lf 1144001175226941470) (lf 1450149) (lf 1450149)) (node (lf 102762974726248130400632852) (lf 792723704772952100) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1720444884563640382) (lf 135255768875116) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 9739988966106397196292) (lf 139651063988300) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11879686289) (lf 123151745286196) (lf 11879686289) (lf 11879686289)) (node (lf 6241820701) (lf 1062963871671484496) (lf 6241820701) (lf 6241820701)) (lf 3375405)) (node (node (lf 26939175837705) (lf 900799095143661584) (lf 26939175837705) (lf 26939175837705)) (node (lf 175926223028272) (lf 123159664394326) (lf 175926223028272) (lf 175926223028272)) (node (lf 7047258149) (lf 1153049057083326472) (lf 7047258149) (lf 7047258149)) (lf 3342691)) (node (node (lf 1261056275853262856) (lf 14227767320) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 114912455598217) (lf 1130512367651176462) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906717868) (lf 127553416003606) (lf 15906717868) (lf 15906717868)) (lf 10939269144))) (node (node (node (lf 1597587) (lf 123158389325876) (lf 1597587) (lf 1597587)) (node (lf 59926403964965) (lf 95669054717996) (lf 59926403964965) (lf 59926403964965)) (node (lf 103367511432038939215151126) (lf 792724804284579878) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3260675) (lf 8560181059691454447664) (lf 3260675) (lf 3260675))) (node (node (lf 13624254603) (lf 15033983072) (lf 13624254603) (lf 13624254603)) (node (lf 499763) (lf 17046683700) (lf 499763) (lf 499763)) (node (lf 1843423) (lf 1130534364192292972) (lf 1843423) (lf 1843423)) (lf 3391803)) (node (node (lf 7674638247921714299016) (lf 139647641436176) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 117111478853765) (lf 891797947497889800) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892455) (lf 8707908114877520871436) (lf 1892455) (lf 1892455)) (lf 3285391)) (node (node (lf 103914386137229) (lf 95667980976156) (lf 103914386137229) (lf 103914386137229)) (node (lf 59929625468941) (lf 891797948303196180) (lf 59929625468941) (lf 59929625468941)) (node (lf 7852679219) (lf 129753378816036) (lf 7852679219) (lf 7852679219)) (lf 878297595318222876))) (node (node (node (lf 13221568645) (lf 1597494) (lf 13221568645) (lf 13221568645)) (node (lf 8707709976289488437388) (lf 123156845821996) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53332287332377) (lf 96767425839152) (lf 53332287332377) (lf 53332287332377)) (node (lf 3244303) (lf 8560226107782356140102) (lf 3244303) (lf 3244303))) (node (node (lf 95117487743109) (lf 7379400270195359711248) (lf 95117487743109) (lf 95117487743109)) (node (lf 9224227824150015983770) (lf 17046683702) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 141302345474257) (lf 91268592222216) (lf 141302345474257) (lf 141302345474257)) (lf 3162439)) (node (node (lf 29138736029701) (lf 963864884028997656) (lf 29138736029701) (lf 29138736029701)) (node (lf 15503909063) (lf 16845471756) (lf 15503909063) (lf 15503909063)) (node (lf 16040911015) (lf 8707908115977032499214) (lf 16040911015) (lf 16040911015)) (lf 3441021)) (node (node (lf 8191210140077751713934) (lf 900805692481929244) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1071978771065159878) (lf 140747891458070) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16443662549) (lf 130853695766576) (lf 16443662549) (lf 16443662549)) (lf 86865915314206))) (node (node (node (lf 2617434119) (lf 139646432993344) (lf 2617434119) (lf 2617434119)) (node (lf 131403384938639) (lf 11677564974) (lf 131403384938639) (lf 131403384938639)) (node (lf 1827027) (lf 1130534361507938372) (lf 1827027) (lf 1827027)) (lf 3408159)) (node (node (lf 11745239183) (lf 774698305845559312) (lf 11745239183) (lf 11745239183)) (node (lf 4362592303) (lf 13422395464) (lf 4362592303) (lf 4362592303)) (node (lf 1876163) (lf 8707745983091911983112) (lf 1876163) (lf 1876163)) (lf 3359067)) (node (node (lf 30238650327059) (lf 5100716056) (lf 30238650327059) (lf 30238650327059)) (node (lf 44535120437257) (lf 1071941932861472780) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449976939) (lf 135249863294996) (lf 7449976939) (lf 7449976939)) (lf 878296495001272336)) (node (node (lf 30239724199943) (lf 9371720695450234617886) (lf 30239724199943) (lf 30239724199943)) (node (lf 1728595) (lf 1269848) (lf 1728595) (lf 1728595)) (node (lf 2023669) (lf 135253218738246) (lf 2023669) (lf 2023669)) (lf 878297596391964716)))) (node (node (node (node (lf 1106053) (lf 107214061273134) (lf 1106053) (lf 1106053)) (node (lf 1450121) (lf 954849988058906654) (lf 1450121) (lf 1450121)) (node (lf 121510330671253) (lf 90170356072484) (lf 121510330671253) (lf 121510330671253)) (node (lf 141304358887615) (lf 135256305746036) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 9740205143287027277828) (lf 1144030864524427348) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 16308920467) (lf 1008916274136809524) (lf 16308920467) (lf 16308920467)) (node (lf 15101305045) (lf 127553751547992) (lf 15101305045) (lf 15101305045)) (lf 3359023)) (node (node (lf 10035389090457605750796) (lf 1143993478645547024) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 614467) (lf 1130480481410842632) (lf 614467) (lf 614467)) (node (lf 7852564549) (lf 6493920523659648335884) (lf 7852564549) (lf 7852564549)) (lf 3260777)) (node (node (lf 253979) (lf 1144037459110920216) (lf 253979) (lf 253979)) (node (lf 936859236700815496) (lf 1044920335231418382) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 69826438324271) (lf 738672808166719510) (lf 69826438324271) (lf 69826438324271)) (lf 10939367448))) (node (node (node (lf 1409359877) (lf 139646432993332) (lf 1409359877) (lf 1409359877)) (node (lf 59927477723173) (lf 11543150636) (lf 59927477723173) (lf 59927477723173)) (node (lf 1108007568553951430) (lf 936839992360697894) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3449251) (lf 1071953475720118320) (lf 3449251) (lf 3449251))) (node (node (lf 1155085) (lf 17047249022) (lf 1155085) (lf 1155085)) (node (lf 11584834534455200006170) (lf 524342) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 17114587351) (lf 7674476113383164837896) (lf 17114587351) (lf 17114587351)) (lf 3350935)) (node (node (lf 1543675923) (lf 85767007469592) (lf 1543675923) (lf 1543675923)) (node (lf 954873085387358340) (lf 137997836812296) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7047274535) (lf 96766553096206) (lf 7047274535) (lf 7047274535)) (lf 3178869)) (node (node (lf 990895282651873420) (lf 1008892084880834588) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 16040730827) (lf 1044920335634071572) (lf 16040730827) (lf 16040730827)) (node (lf 16577880275) (lf 108862791794726) (lf 16577880275) (lf 16577880275)) (lf 107212853215260))) (node (node (node (lf 11074183301) (lf 116553870213155) (lf 11074183301) (lf 11074183301)) (node (lf 26941189316623) (lf 11677368366) (lf 26941189316623) (lf 26941189316623)) (node (lf 778333) (lf 1071953478740197424) (lf 778333) (lf 778333)) (node (lf 3277077) (lf 1044949469739286608) (lf 3277077) (lf 3277077))) (node (node (lf 702640716170477700) (lf 711647909451644944) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 4362575901) (lf 13422362688) (lf 4362575901) (lf 4362575901)) (node (lf 1153045214564942032) (lf 114358336749576) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3293511)) (node (node (lf 117108525670547) (lf 95661135872024) (lf 117108525670547) (lf 117108525670547)) (node (lf 44535120453701) (lf 1130494775330652172) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870068535266164902) (lf 1153003977911222292) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359103)) (node (node (lf 417827) (lf 963856087936237596) (lf 417827) (lf 417827)) (node (lf 1071978771065127054) (lf 11141341222) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 69826975260727) (lf 108864805060676) (lf 69826975260727) (lf 69826975260727)) (lf 107212987432990))) (node (node (node (lf 10134560903) (lf 954873085252239432) (lf 10134560903) (lf 10134560903)) (node (lf 8781505959783715651726) (lf 9371909855430677545006) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1728715) (lf 936857584546742342) (lf 1728715) (lf 1728715)) (lf 3522847)) (node (node (lf 96217938911367) (lf 783705504295010320) (lf 96217938911367) (lf 96217938911367)) (node (lf 4228309023) (lf 117661166649416) (lf 4228309023) (lf 4228309023)) (node (lf 1892547) (lf 8560181037701221892104) (lf 1892547) (lf 1892547)) (lf 3375457)) (node (node (lf 118208171532423) (lf 5100797976) (lf 118208171532423) (lf 118208171532423)) (node (lf 57730333810761) (lf 1130538755796418572) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040943787) (lf 8560172037099036901396) (lf 16040943787) (lf 16040943787)) (lf 89619861864464)) (node (node (lf 10847144912192639614982) (lf 9371729702649489375262) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 16309199059) (lf 15838961772) (lf 16309199059) (lf 16309199059)) (node (lf 17248985321) (lf 129756331606096) (lf 17248985321) (lf 17248985321)) (lf 900814494413422636)))) (node (node (node (node (lf 1597573) (lf 13087653934) (lf 1597573) (lf 1597573)) (node (lf 1044931881714614408) (lf 116558836432926) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1098999269653364884) (lf 1130533259848810532) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9445881521099197104318) (lf 792724799788285990) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 13490004101) (lf 14362632278) (lf 13490004101) (lf 13490004101)) (node (lf 64324987297813) (lf 622644) (lf 64324987297813) (lf 64324987297813)) (node (lf 1826911) (lf 138004682096728) (lf 1826911) (lf 1826911)) (lf 3244337)) (node (node (lf 114908697059469) (lf 109960827043856) (lf 114908697059469) (lf 114908697059469)) (node (lf 1663171) (lf 10402988040) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 114358605185036) (lf 15638241477) (lf 15638241477)) (lf 3178861)) (node (node (lf 1269907) (lf 711654508132024348) (lf 1269907) (lf 1269907)) (node (lf 7181279307) (lf 1098963530759962638) (lf 7181279307) (lf 7181279307)) (node (lf 140203773485231) (lf 1153035863883120662) (lf 140203773485231) (lf 140203773485231)) (lf 123156241842200))) (node (node (node (lf 2483134469) (lf 109955995164726) (lf 2483134469) (lf 2483134469)) (node (lf 97318390243469) (lf 1144008871808335916) (lf 97318390243469) (lf 97318390243469)) (node (lf 1108007568553853078) (lf 1062940781927301158) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3211529) (lf 8560226106682844512324) (lf 3211529) (lf 3211529))) (node (node (lf 42334217707533) (lf 79168327057424) (lf 42334217707533) (lf 42334217707533)) (node (lf 2056381) (lf 117653516156982) (lf 2056381) (lf 2056381)) (node (lf 17114587295) (lf 666607517547266056) (lf 17114587295) (lf 17114587295)) (lf 3473729)) (node (node (lf 14161207443) (lf 86866519113752) (lf 14161207443) (lf 14161207443)) (node (lf 1630279) (lf 1071941932593037320) (lf 1630279) (lf 1630279)) (node (lf 7986798663) (lf 130851414065166) (lf 7986798663) (lf 7986798663)) (lf 3252619)) (node (node (lf 10551960965571011592206) (lf 85767007682588) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 14027382927) (lf 747682760361295894) (lf 14027382927) (lf 14027382927)) (node (lf 2007157) (lf 135251071254566) (lf 2007157) (lf 2007157)) (lf 1008895937198424092))) (node (node (node (lf 1105927) (lf 117653516083264) (lf 1105927) (lf 1105927)) (node (lf 25841409253391) (lf 1008901980485582894) (lf 25841409253391) (lf 25841409253391)) (node (lf 778267) (lf 1130512371275055172) (lf 778267) (lf 778267)) (node (lf 3490073) (lf 140753058463832) (lf 3490073) (lf 3490073))) (node (node (lf 774704907479523460) (lf 711647911062257680) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 499765) (lf 139646433067072) (lf 499765) (lf 499765)) (node (lf 942181) (lf 134149546344456) (lf 942181) (lf 942181)) (lf 3490125)) (node (node (lf 116558702747794) (lf 11677319192) (lf 116558702747794) (lf 116558702747794)) (node (lf 48933703852103) (lf 891797947766325260) (lf 48933703852103) (lf 48933703852103)) (node (lf 1621353597059760200) (lf 107762072190996) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3506559)) (node (node (lf 1466531) (lf 117658213859356) (lf 1466531) (lf 1466531)) (node (lf 44535388905489) (lf 16845766704) (lf 44535388905489) (lf 44535388905489)) (node (lf 13798732086116386390102) (lf 129755526299716) (lf 13798732086116386390102) (lf 13798732086116386390102)) (lf 963857187447791646))) (node (node (node (lf 11208351879) (lf 1144024264971190339) (lf 11208351879) (lf 11208351879)) (node (lf 35737416622125) (lf 4295409716) (lf 35737416622125) (lf 35737416622125)) (node (lf 1663131) (lf 1044943975603830854) (lf 1663131) (lf 1663131)) (lf 3260709)) (node (node (lf 6420178585566483398790) (lf 95667175669776) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8523341855) (lf 1144030862041055308) (lf 8523341855) (lf 8523341855)) (node (lf 1925283) (lf 8707800026287440527368) (lf 1925283) (lf 1925283)) (lf 3490145)) (node (node (lf 117657878806662) (lf 524312) (lf 117657878806662) (lf 117657878806662)) (node (lf 99135164195684672269221896) (lf 10403037198) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 59930564993069) (lf 1044916484390453268) (lf 59930564993069) (lf 59930564993069)) (lf 13087408144)) (node (node (lf 1368229) (lf 10603626526) (lf 1368229) (lf 1368229)) (node (lf 8929188018558074372242) (lf 16509747227) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140753999134952) (lf 15838576728) (lf 140753999134952) (lf 140753999134952)) (lf 1008900885470511148)))) (node (node (node (node (lf 1597575) (lf 10939367476) (lf 1597575) (lf 1597575)) (node (lf 11745468587) (lf 123155906297886) (lf 11745468587) (lf 11745468587)) (node (lf 65426915254343) (lf 1130537657895387172) (lf 65426915254343) (lf 65426915254343)) (node (lf 3162371) (lf 7305793455477668479024) (lf 3162371) (lf 3162371))) (node (node (lf 1006739467) (lf 1144031961552699459) (lf 1006739467) (lf 1006739467)) (node (lf 11437260579116744491030) (lf 14362001460) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 8523604055) (lf 1071984265065775208) (lf 8523604055) (lf 8523604055)) (lf 3359031)) (node (node (lf 114908697043081) (lf 116557896908816) (lf 114908697043081) (lf 114908697043081)) (node (lf 97926681079912863791333380) (lf 747682759421771784) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547845) (lf 135249326424076) (lf 16443547845) (lf 16443547845)) (lf 3162479)) (node (node (lf 10478164980977407000588) (lf 774704902915325980) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 59928820162629) (lf 10403086356) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040911023) (lf 1153049058022850582) (lf 16040911023) (lf 16040911023)) (lf 1597464))) (node (node (node (lf 4630814725) (lf 117660831105078) (lf 4630814725) (lf 4630814725)) (node (lf 8707709976289488486564) (lf 11543347244) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 48934106603545) (lf 1130538757541249062) (lf 48934106603545) (lf 48934106603545)) (node (lf 3522827) (lf 1062957271447437380) (lf 3522827) (lf 3522827))) (node (node (lf 81000834017446539126980612) (lf 9663873040) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1466523) (lf 14362001462) (lf 1466523) (lf 1466523)) (node (lf 1585320401457348688) (lf 7674521149379438624776) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3195205)) (node (node (lf 29138736029715) (lf 783720896249823256) (lf 29138736029715) (lf 29138736029715)) (node (lf 98531217821732469624815622) (lf 698136016963354636) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257863) (lf 1153012773601722382) (lf 15638257863) (lf 15638257863)) (lf 3219847)) (node (node (lf 855771350710796430) (lf 1144000075715231772) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 16040681615) (lf 1130512368188047382) (lf 16040681615) (lf 16040681615)) (node (lf 7852564565) (lf 114361021104176) (lf 7852564565) (lf 7852564565)) (lf 1144000075715338268))) (node (node (node (lf 4764803079) (lf 1335360) (lf 4764803079) (lf 4764803079)) (node (lf 91277957943850287122169870) (lf 7822320302841473335342) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1810643) (lf 1044942876092203076) (lf 1810643) (lf 1810643)) (lf 3473693)) (node (node (lf 81604190059559036492267526) (lf 774698304234946576) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12684992669) (lf 15033172032) (lf 12684992669) (lf 12684992669)) (node (lf 106994141370981130044981282) (lf 8707601867903835865096) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359063)) (node (node (lf 1237015) (lf 5100699672) (lf 1237015) (lf 1237015)) (node (lf 48933166964745) (lf 137998105247756) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638241481) (lf 127553281785876) (lf 15638241481) (lf 15638241481)) (lf 734172510832263184)) (node (node (lf 11611185285) (lf 139648446742556) (lf 11611185285) (lf 11611185285)) (node (lf 15101206729) (lf 13288824902) (lf 15101206729) (lf 15101206729)) (node (lf 17114783959) (lf 114362497499206) (lf 17114783959) (lf 17114783959)) (lf 13087522846))) (node (node (node (lf 13356032135) (lf 123156241842252) (lf 13356032135) (lf 13356032135)) (node (lf 1369121227842879504) (lf 139646432886836) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 6510321741) (lf 1098987171132375110) (lf 6510321741) (lf 6510321741)) (lf 3211559)) (node (node (lf 44531361898509) (lf 9664102416) (lf 44531361898509) (lf 44531361898509)) (node (lf 1441187619047702576) (lf 117661971955796) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1876069) (lf 1098953083654438920) (lf 1876069) (lf 1876069)) (lf 3195235)) (node (node (lf 48929945346057) (lf 13422362648) (lf 48929945346057) (lf 48929945346057)) (node (lf 128107132035271) (lf 792718756098211854) (lf 128107132035271) (lf 128107132035271)) (node (lf 13429720636300764741676) (lf 91269531746326) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 94568939094040)) (node (node (lf 11879637129) (lf 1144001175226859550) (lf 11879637129) (lf 11879637129)) (node (lf 64327403610133) (lf 2097307) (lf 64327403610133) (lf 64327403610133)) (node (lf 208914994790460) (lf 2097240) (lf 208914994790460) (lf 208914994790460)) (lf 13087637548))))) (node (node (node (node (node (lf 90119) (lf 900815593925050414) (lf 90119) (lf 90119)) (node (lf 1351817) (lf 900806791993557022) (lf 1351817) (lf 1351817)) (node (lf 134704470319301) (lf 882795697320525860) (lf 134704470319301) (lf 134704470319301)) (node (lf 1720444884563509310) (lf 17181802604) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 9740205138888510980100) (lf 1008922877850550356) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 97318457409680) (lf 524340) (lf 97318457409680) (lf 97318457409680)) (node (lf 761933) (lf 1071971070926241872) (lf 761933) (lf 761933)) (lf 3391789)) (node (node (lf 44531361882121) (lf 79169937997840) (lf 44531361882121) (lf 44531361882121)) (node (lf 175926223011888) (lf 139652339056726) (lf 175926223011888) (lf 175926223011888)) (node (lf 7852630117) (lf 9003074032256896827400) (lf 7852630117) (lf 7852630117)) (lf 3178857)) (node (node (lf 1261056275853246472) (lf 1144030862041055256) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 128106595131529) (lf 936833944174329870) (lf 128106595131529) (lf 128106595131529)) (node (lf 130307833233580) (lf 130851950936086) (lf 130307833233580) (lf 130307833233580)) (lf 4496818200))) (node (node (node (lf 7158066364012550996100) (lf 1335348) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055082509) (lf 94562295382060) (lf 26941055082509) (lf 26941055082509)) (node (lf 118211661586583) (lf 882796796832153638) (lf 118211661586583) (lf 118211661586583)) (node (lf 3285391) (lf 8707755012281399296048) (lf 3285391) (lf 3285391))) (node (node (lf 11476787339) (lf 1144037461594194016) (lf 11476787339) (lf 11476787339)) (node (lf 516147) (lf 5100798006) (lf 516147) (lf 516147)) (node (lf 17114603743) (lf 1130537662861443182) (lf 17114603743) (lf 17114603743)) (lf 3440955)) (node (node (lf 936845489248256140) (lf 783712100156669976) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 125907571875973) (lf 1130512367248523272) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449944167) (lf 81373390077966) (lf 7449944167) (lf 7449944167)) (lf 3342703)) (node (node (lf 846763051944411276) (lf 85765531271196) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 100344237589254090412032012) (lf 1130512368053829652) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13651122103080490516530) (lf 135250937036836) (lf 13651122103080490516530) (lf 13651122103080490516530)) (lf 89620667072540))) (node (node (node (lf 10000375941) (lf 139651063988278) (lf 10000375941) (lf 10000375941)) (node (lf 1433647) (lf 139649520484396) (lf 1433647) (lf 1433647)) (node (lf 48933972287513) (lf 138000521166896) (lf 48933972287513) (lf 48933972287513)) (node (lf 3457297) (lf 1044943972181147718) (lf 3457297) (lf 3457297))) (node (node (lf 95118293082253) (lf 7822122127965194256400) (lf 95118293082253) (lf 95118293082253)) (node (lf 1548349) (lf 109956263641152) (lf 1548349) (lf 1548349)) (node (lf 1153045214564942032) (lf 96766150443016) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3211591)) (node (node (lf 46732801155093) (lf 11543085080) (lf 46732801155093) (lf 46732801155093)) (node (lf 14430036103) (lf 738675560435449868) (lf 14430036103) (lf 14430036103)) (node (lf 16577781959) (lf 82473304375316) (lf 16577781959) (lf 16577781959)) (lf 3473789)) (node (node (lf 303139) (lf 7822320292945868685340) (lf 303139) (lf 303139)) (node (lf 999913480043151502) (lf 140754333909014) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 16443547861) (lf 134152230699056) (lf 16443547861) (lf 16443547861)) (lf 89620801306654))) (node (node (node (lf 4764917767) (lf 139651063988288) (lf 4764917767) (lf 4764917767)) (node (lf 7010555477762724118670) (lf 1144009971320061998) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1827019) (lf 1098986071620747332) (lf 1827019) (lf 1827019)) (lf 3440927)) (node (node (lf 96217938911371) (lf 7822194185559232315408) (lf 96217938911371) (lf 96217938911371)) (node (lf 4362592287) (lf 1144024264971223112) (lf 4362592287) (lf 4362592287)) (node (lf 1876131) (lf 1153029265873731592) (lf 1876131) (lf 1876131)) (lf 3391835)) (node (node (lf 47832447049751) (lf 123151745204248) (lf 47832447049751) (lf 47832447049751)) (node (lf 57730333745221) (lf 1130534357749841932) (lf 57730333745221) (lf 57730333745221)) (node (lf 13355938164705535279146) (lf 17181081620) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 783715955024183312)) (node (node (lf 56628540203047) (lf 783713200071098398) (lf 56628540203047) (lf 56628540203047)) (node (lf 5839167571) (lf 2056280) (lf 5839167571) (lf 5839167571)) (node (lf 17249001705) (lf 17181491270) (lf 17249001705) (lf 17249001705)) (lf 94568939159596)))) (node (node (node (node (lf 1138821) (lf 1008901984982138926) (lf 1138821) (lf 1138821)) (node (lf 1908913) (lf 963857187447865374) (lf 1908913) (lf 1908913)) (node (lf 134704470204565) (lf 137999715860516) (lf 134704470204565) (lf 134704470204565)) (node (lf 140204310388927) (lf 17181868148) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 9731907719) (lf 1144030862041055299) (lf 9731907719) (lf 9731907719)) (node (lf 133052920774802) (lf 116553870311476) (lf 133052920774802) (lf 133052920774802)) (node (lf 15101304989) (lf 138004279394392) (lf 15101304989) (lf 15101304989)) (lf 3457327)) (node (node (lf 10035389090457605734408) (lf 900799095412162576) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 680003) (lf 698136016694919176) (lf 680003) (lf 680003)) (node (lf 7852564517) (lf 82472767504396) (lf 7852564517) (lf 7852564517)) (lf 3309929)) (node (node (lf 221195) (lf 17046683672) (lf 221195) (lf 221195)) (node (lf 1044945627757707400) (lf 1062934733740933134) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 69826438291503) (lf 1153029266813255702) (lf 69826438291503) (lf 69826438291503)) (lf 13086851096))) (node (node (node (lf 2483101701) (lf 10939269174) (lf 2483101701) (lf 2483101701)) (node (lf 59926403915789) (lf 11543167020) (lf 59926403915789) (lf 59926403915789)) (node (lf 999917328870719638) (lf 91269867700262) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3514795) (lf 8707908134668730171440) (lf 3514795) (lf 3514795))) (node (node (lf 42333143932939) (lf 702640708586242064) (lf 42333143932939) (lf 42333143932939)) (node (lf 1564861) (lf 139646432968758) (lf 1564861) (lf 1564861)) (node (lf 14967038111) (lf 78074452492296) (lf 14967038111) (lf 14967038111)) (lf 3375425)) (node (node (lf 10134659219) (lf 10469212184) (lf 10134659219) (lf 10134659219)) (node (lf 1026930679425286276) (lf 1044920334828765192) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7986864231) (lf 114358739402766) (lf 7986864231) (lf 7986864231)) (lf 3277173)) (node (node (lf 8117414155484147122316) (lf 10469408796) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14027415695) (lf 1071941933398343700) (lf 14027415695) (lf 14027415695)) (node (lf 16577880243) (lf 114360350015526) (lf 16577880243) (lf 16577880243)) (lf 900827138327379996))) (node (node (node (lf 13221666949) (lf 116559171977280) (lf 13221666949) (lf 13221666949)) (node (lf 61026184060967) (lf 1008901980485500974) (lf 61026184060967) (lf 61026184060967)) (node (lf 761883) (lf 1098975076504469552) (lf 761883) (lf 761883)) (node (lf 3277079) (lf 1062963868517204048) (lf 3277079) (lf 3277079))) (node (node (lf 774698310208405636) (lf 711647909585862672) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 532541) (lf 116553870311488) (lf 532541) (lf 532541)) (node (lf 140752589668560) (lf 9127526408) (lf 140752589668560) (lf 140752589668560)) (lf 3342663)) (node (node (lf 117108525670533) (lf 95661806960664) (lf 117108525670533) (lf 117108525670533)) (node (lf 48933166964805) (lf 792718755963994124) (lf 48933166964805) (lf 48933166964805)) (node (lf 1908841) (lf 90169885884436) (lf 1908841) (lf 1908841)) (lf 3383707)) (node (node (lf 1351843) (lf 10469605404) (lf 1351843) (lf 1351843)) (node (lf 1071978770662473870) (lf 16845684774) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 65428660084791) (lf 114362363281476) (lf 65428660084791) (lf 65428660084791)) (lf 107212987531294))) (node (node (node (lf 11208302727) (lf 963880284506996808) (lf 11208302727) (lf 11208302727)) (node (lf 8781505959783715618958) (lf 123156980039726) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 2056403) (lf 1130517868967493702) (lf 2056403) (lf 2056403)) (lf 3178789)) (node (node (lf 10671480967) (lf 7379481334988652527632) (lf 10671480967) (lf 10671480967)) (node (lf 8523341879) (lf 123158724870216) (lf 8523341879) (lf 8523341879)) (node (lf 1892515) (lf 8707754990291166740488) (lf 1892515) (lf 1892515)) (lf 3408225)) (node (node (lf 86871553228934) (lf 116553870213144) (lf 86871553228934) (lf 86871553228934)) (node (lf 48933703852041) (lf 698139315632504846) (lf 48933703852041) (lf 48933703852041)) (node (lf 9224444023324234301610) (lf 891794095985967124) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 107212048007184)) (node (node (lf 11745419399) (lf 86865713987614) (lf 11745419399) (lf 11745419399)) (node (lf 14295916691) (lf 15973179502) (lf 14295916691) (lf 14295916691)) (node (lf 2105589) (lf 135253889826896) (lf 2105589) (lf 2105589)) (lf 900827139401121836)))) (node (node (node (node (lf 1138823) (lf 10939269172) (lf 1138823) (lf 1138823)) (node (lf 3154485291) (lf 9371900839435329765406) (lf 3154485291) (lf 3154485291)) (node (lf 1098995421161226388) (lf 1071946881670430756) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9408965512754617893054) (lf 1153018272770555942) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 13490069641) (lf 14362001475) (lf 13490069641) (lf 13490069641)) (node (lf 11363464594523139899412) (lf 139646433067060) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 6510338135) (lf 17181139032) (lf 6510338135) (lf 6510338135)) (lf 3309873)) (node (node (lf 97316511015049) (lf 9371846788543219826704) (lf 97316511015049) (lf 97316511015049)) (node (lf 1728707) (lf 16845438984) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 9395961868) (lf 16443613413) (lf 16443613413)) (lf 3195245)) (node (node (lf 1269899) (lf 86871887822876) (lf 1269899) (lf 1269899)) (node (lf 5167996939) (lf 1130537656418992142) (lf 5167996939) (lf 5167996939)) (node (lf 16040943791) (lf 1098960780235833366) (lf 16040943791) (lf 16040943791)) (lf 123151745310744))) (node (node (node (lf 4630618117) (lf 116559171977270) (lf 4630618117) (lf 4630618117)) (node (lf 130304007577741) (lf 900814488574951468) (lf 130304007577741) (lf 130304007577741)) (node (lf 9076798001593970114710) (lf 1071947981182058534) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293449) (lf 8707800059272789360708) (lf 3293449) (lf 3293449))) (node (node (lf 42333143932933) (lf 79169132363792) (lf 42333143932933) (lf 42333143932933)) (node (lf 1564843) (lf 622646) (lf 1564843) (lf 1564843)) (node (lf 1843297) (lf 8707529810309797806088) (lf 1843297) (lf 1843297)) (lf 3506497)) (node (node (lf 14161436819) (lf 954849988058529816) (lf 14161436819) (lf 14161436819)) (node (lf 12027736550504451858498) (lf 1130534357481406472) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7986798631) (lf 135249460641806) (lf 7986798631) (lf 7986798631)) (lf 3277175)) (node (node (lf 10551960982613777399830) (lf 963856087936057372) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 16040730767) (lf 792718756635082774) (lf 16040730767) (lf 16040730767)) (node (lf 7852679253) (lf 17181229094) (lf 7852679253) (lf 7852679253)) (lf 10940022812))) (node (node (node (lf 1006706695) (lf 117660831105088) (lf 1006706695) (lf 1006706695)) (node (lf 61026049810471) (lf 11677466670) (lf 61026049810471) (lf 61026049810471)) (node (lf 680011) (lf 936856485035114564) (lf 680011) (lf 680011)) (node (lf 3375389) (lf 8781713156148537688168) (lf 3375389) (lf 3375389))) (node (node (lf 1171471) (lf 86871082516496) (lf 1171471) (lf 1171471)) (node (lf 4094009373) (lf 14227767360) (lf 4094009373) (lf 4094009373)) (node (lf 827459) (lf 135249057988616) (lf 827459) (lf 827459)) (lf 3178833)) (node (node (lf 116558232961156) (lf 1144009971319816216) (lf 116558232961156) (lf 116558232961156)) (node (lf 57729796874311) (lf 1130512367516958732) (lf 57729796874311) (lf 57729796874311)) (node (lf 197919140266056) (lf 108861583835156) (lf 197919140266056) (lf 197919140266056)) (lf 3539327)) (node (node (lf 1351717) (lf 9371909845535072895004) (lf 1351717) (lf 1351717)) (node (lf 53331750395921) (lf 13154607172) (lf 53331750395921) (lf 53331750395921)) (node (lf 13798700558169410289718) (lf 134153572876356) (lf 13798700558169410289718) (lf 13798700558169410289718)) (lf 1008895937332641822))) (node (node (node (lf 13355835527) (lf 116553870311459) (lf 13355835527) (lf 13355835527)) (node (lf 26941189365777) (lf 5100716084) (lf 26941189365777) (lf 26941189365777)) (node (lf 9224371956932425629850) (lf 1062958374113345606) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3309861)) (node (node (lf 1187857) (lf 9371729694952907980816) (lf 1187857) (lf 1187857)) (node (lf 12819226783) (lf 14362001484) (lf 12819226783) (lf 12819226783)) (node (lf 1990851) (lf 1044909887320686600) (lf 1990851) (lf 1990851)) (lf 3514795)) (node (node (lf 117658348609670) (lf 139646432968728) (lf 117658348609670) (lf 117658348609670)) (node (lf 114912455614661) (lf 738675560569667598) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315693645) (lf 140747421188116) (lf 7315693645) (lf 7315693645)) (lf 1144003925214478352)) (node (node (lf 11208532105) (lf 86866519310366) (lf 11208532105) (lf 11208532105)) (node (lf 1744981) (lf 16510050422) (lf 1744981) (lf 1744981)) (node (lf 2089211) (lf 15972810840) (lf 2089211) (lf 2089211)) (lf 1008913530458210348)))) (node (node (node (node (lf 1204363) (lf 116559171977268) (lf 1204363) (lf 1204363)) (node (lf 11745452171) (lf 9371954882630858309662) (lf 11745452171) (lf 11745452171)) (node (lf 48934106488855) (lf 1107975678689460260) (lf 48934106488855) (lf 48934106488855)) (node (lf 3187075) (lf 882802289893998640) (lf 3187075) (lf 3187075))) (node (node (lf 80396297311661228071944203) (lf 15033172003) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 11437512784544503578662) (lf 1144031961552699444) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6376054815) (lf 1099005862830047336) (lf 6376054815) (lf 6376054815)) (lf 3408183)) (node (node (lf 114910844559501) (lf 9371900831738748370960) (lf 114910844559501) (lf 114910844559501)) (node (lf 97926681115941660810297348) (lf 792718755695558664) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547813) (lf 17181016076) (lf 16443547813) (lf 16443547813)) (lf 3211631)) (node (node (lf 10478164998020038606868) (lf 7895981168451274506268) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 44535388872717) (lf 738675560972320788) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718383) (lf 96768029491236) (lf 17114718383) (lf 17114718383)) (lf 139651063988248))) (node (node (node (lf 9463472261) (lf 123156241842230) (lf 9463472261) (lf 9463472261)) (node (lf 8707655931444491223180) (lf 116559775957036) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53332287348761) (lf 882802294390292528) (lf 53332287348761) (lf 53332287348761)) (node (lf 3195149) (lf 140750642413636) (lf 3195149) (lf 3195149))) (node (node (lf 86321394720907) (lf 1143993478645219344) (lf 86321394720907) (lf 86321394720907)) (node (lf 1400987) (lf 1144031961552699446) (lf 1400987) (lf 1400987)) (node (lf 1585320401457315920) (lf 8707538817509052563464) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3227973)) (node (node (lf 46731190509587) (lf 94561624227864) (lf 46731190509587) (lf 46731190509587)) (node (lf 14430052551) (lf 698139315498287116) (lf 14430052551) (lf 14430052551)) (node (lf 15638257831) (lf 792711605648752654) (lf 15638257831) (lf 15638257831)) (lf 3375485)) (node (node (lf 999886538786652302) (lf 85767007764508) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 16040845511) (lf 85222218203158) (lf 16040845511) (lf 16040845511)) (node (lf 7852564533) (lf 11811881008) (lf 7852564533) (lf 7852564533)) (lf 1144021518205829148))) (node (node (node (lf 1543626759) (lf 548928) (lf 1543626759) (lf 1543626759)) (node (lf 97318524477583) (lf 109962840309806) (lf 97318524477583) (lf 97318524477583)) (node (lf 1810635) (lf 1062957274601717828) (lf 1810635) (lf 1810635)) (lf 3490077)) (node (node (lf 9961448974183116652550) (lf 774698304369164304) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12684984476) (lf 1144037459110920256) (lf 12684984476) (lf 12684984476)) (node (lf 1892581) (lf 7674728314962298044424) (lf 1892581) (lf 1892581)) (lf 3424599)) (node (node (lf 30238650343447) (lf 426008) (lf 30238650343447) (lf 30238650343447)) (node (lf 57729259986953) (lf 1044920335097200652) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908965) (lf 129752305074196) (lf 1908965) (lf 1908965)) (lf 878287698908119056)) (node (node (lf 15369347237) (lf 774706000950558750) (lf 15369347237) (lf 15369347237)) (node (lf 14027399313) (lf 16845946950) (lf 14027399313) (lf 14027399313)) (node (lf 16577781975) (lf 13288276038) (lf 16577781975) (lf 16577781975)) (lf 1144001175226966046))) (node (node (node (lf 1122313) (lf 1335372) (lf 1122313) (lf 1122313)) (node (lf 11879702701) (lf 109955995140148) (lf 11879702701) (lf 11879702701)) (node (lf 794717) (lf 1130538759688732742) (lf 794717) (lf 794717)) (lf 3227943)) (node (node (lf 26939175854089) (lf 79169132609552) (lf 26939175854089) (lf 26939175854089)) (node (lf 1441187619047702576) (lf 9371909876321398472788) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7315726437) (lf 1107960283043397640) (lf 7315726437) (lf 7315726437)) (lf 3228003)) (node (node (lf 48929945329673) (lf 123151745384472) (lf 48929945329673) (lf 48929945329673)) (node (lf 114912455614601) (lf 882790748645785614) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906717924) (lf 96767089967126) (lf 15906717924) (lf 15906717924)) (lf 10939170840)) (node (node (lf 1368201) (lf 86866519392286) (lf 1368201) (lf 1368201)) (node (lf 64327672045637) (lf 2097403) (lf 64327672045637) (lf 64327672045637)) (node (lf 208914994659388) (lf 134155988795496) (lf 208914994659388) (lf 208914994659388)) (lf 95661001654307))))))
set_option maxRecDepth 524288 in
private def p24573 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c8a39ac2e90e2f126477143cd8e7a1c5a1e4c3c908ce0f32321c73b0c851c8639a87209f3708ac28483a31f213e6633d827c8e4f164434186ad0e4d3e5e2588e808d471d3c35182ac9f0307247c046c98a263a6219cc30b067110660208098882f105c22e841886630c44198464581be19143644f95892206a2348c46d08ce10b233dc6910cf53e4e188804b065d3dfe7bf80889f2315942be4f8387de11da7bcc30b05363d9c7c18f790d993e3e189851300960de41974f8d8a6216427c5c53106753e2602e8f7c8e631cf437e84dc811b1cec398408b811600040464f87861200c418f4f858a723c22788c6490cc91af678886bc9f07072429c81ec9f0309340f54f7f8c721ab43678f1e9efb0c2c29a841d06793dee17d84b503811c4638886829ef31bac3404f77846e033a7bac4ff0aa93dce2aa8f719e061c1a7b7c24f03d510d6184850d07f20c7a219c43308ca10d27b6c3eb08613dae2d4851d09f53da61fd831e9ceb0c4473a4f5b85363d6a388c6ad0e2215427b3c53508460cf27b2cf4700ba1c3c04486378dd618da7b1c03f02223caa7adc1c91eb53d8633f86458e6a19127afc011001a05ba7aec00d02e13d6e296806503d9193e392864e9eb30f8477b4f578bba05ca7aac18d09320bd43038e61036d3d4e255833f08593d462468f4f89461322753c4a5099905de17c8ea682e705dc00c81729e9b383c6d482951acd3d2e6588cd5052a330a2c4c12f02a1161624684c889c3162427085849e93121c05a8eed0af608cc3a386898e521a227a3c52b0aa93d1610b825c9e8714840f04409881211da7a0c5690b413cfe074802683e70bdc0f94f3d89be13842d04f3b8d5a1c4279cc5191d313cde0348f358aaa3cce30f870683b3071c01a822f03b13cc609781568cf314ac2aa81c7045e00d433c4f2f814203d2796c4ab08ed3cae05080ce9d07064c74184769e4f0534793454983a215240f944d188b61342794c4a50992134622f83c486670c442468332899f134422d84ce8ea70a8439cc7530d431ce43504f27892206aa0e1c2f7038506b60c881ac9e4b12a42644f23832e06440664f0980ba3c22790c6330c3f187c362833a9e3f14e419dc30b06753c76185806906793c6e33a872f8e4a1cba78cc2b3057e08ea78bc1d10a8a13ea78ace710c653c4e04386718ce23c4639e86348e171c2c34ac7350d293c3e2a98f0d83d63c2e73887068d231cec34846d79e061b5a784c30b0676021c362873b0c651b6639c86d88b5b13ec2fc85ad08ed0bfe17282fe8bfb0b3c2fe431d86120c72783c30b066d3c163378f038e761b12780c1c703b13bfe03680989dfb0b542fe45ab8bf216aa77dc3090a060d8c18e4ef98c8219ca77bc4a5099116ae2d584769deb140c1b385549de73bcc08480fb1a5d3bce68481031a29035625a82fb0c290346068800f01a93b9e77384ba9de30634176815f036d3bbe1728eda9ddb0b642bd86009dd70b3c23f84971dd312f4773c3030c5b1bd437b86b68383064c0e0415b884a18b4333415582aa00440ad4623809e0cb2310c00b0c461882772c0a5019d3b8e25e8ed58c123aa63a686ec8ca71ce43294daf85f2185a6d6c5150655097e02d805d020a097c6dd81fb1b59102e28281d884bf0414083805b00ae01542058dbd1a5e097c6d7440b9d52016c02b81fb1da9101e203840b08ed3b8629385569dbf0c4c1be853d06913b7602781569db70b3c18146e38e761c1a313c6270dc6112a76cc223050d3abe0c88eae9daf04bc0ba46178bee185a12fc25f1d493b561da8d2a9d530414083805d00ae3aa2769c31106653b4618881cf00a2009a767c4ed09be0cca766c3f708953b2e76285548e3b1cec38e4ec987560ec421384769d8f2e4c5c884769d8b3b043844ec38a42014419746c18dd61b02760c73d0ce13afe1fd89789d7b01340ab46798e220764315c62b0cf102ae0cb80aa9d7702cc05a89a09d731c943714eaf88ee0ad40d7466d876a0ecc13646318cda12f431886f88cc73abc3314eb78b1609b275ac1d103e53ace097816e860f123c1834eb1843a09fc1364eaf8e9e1bb2756c14f029a009a755c21d04d93aa66de8d2d076a36ea0e1c4b3032603cc0e14ea78bee12c42cf86149d4b07442a581f28d7f1afc320c7350c811936392864c8e331cd438c4ea38e7a1af236ec74f0db93a8632486ee8d0f1d0c34346e18e821bba36fc6f70dc118b631686de9d3f1b0437586769d3b15841c9469b8d361ce432d4e9b8d7a1cf43844e998ad2160274bc69b0e721d1274ac21d04d13a4e18287489d2302b42b88e8a9d1f1d3439f4e8d83a607541624e8b843a0902744c2e31cf13a1e73e83008cb31ac4324c7430cb118be31786489d0b03b40e14e83826a070234cc7430d313a0618a831708ed39fe0c5848b033d39f63a086b09cf7055c0d44e7985120a8273bc48b0bfd39d628e83309ce719bc738c73b0cf539be3ab8e6d85fe1ae631886b88df7187c37d84dc8d1f1ca4347468d8e9e1a32735c12f004d39a60c981c29ccf0fac20a47418e861d02732c6af1cc71d3c3314e618eaa19ae37b866a8e9b1d3c3a64e5f89ba1c1c39d86fa9cbb1d343a786ae860f0b740d643058c5e197a0d5c19103550a8e18382a3060913060c6849b05ce06da25fc4c1089a12fa72dc2e3060915be2b782bf08ed) (q (ReplayFast.packedGroup 6 0x416e03a8ff684bb141401786350c663b04738840b03b63de4168821704b91a3e01781051e26412231ec4af0381097e044825f01150976296805b1ef23ee414482eb04ba1a3c31e50598a5a3ffa82bc4a70c253da60168fb30d7a3da27f0c4011fc13bd629685548d0b14b477a42598a0a00bc29680570c6a18cc7608e710816076c3818f791f720a24168825504b21a8c3428232a0ab00b41b49014a077148481d50538a1e0a54042867103b53fee2888ffaa0a312bc734504f82520342826c04b0659412e07f8f08a093141480e50478a42014476950459fca021a821c52b06be00bc820c505206d40fe0158f08a07b00c40444fe58c6e3f927d3c5051f4d3b2e28285271d96407279dcf3b1f6f00ac02b8fb6a077014419850398056149c08390379e76021a326c64d03b540d612d8f78a0670ddc7c94f358a4e3cd2818c511202940be28a83831f2539d60278e74a047143c80e43c18a2a408a1ddc3bb07813dbe2998f6ea05b14cc38050278a6600ac07c90268c9b19340a5502b8a6607aa814c53300b60404813c25b204b021c78a81eaa0470de4197502186ae154a80fc0612035407601a82271e01406e04e80fb1d09406676285568e1709f43858556a02f116c2184f2d87d63cb27dfc3eb1f7d40561fd831ea0230d9c8085013808608fa808c5111e023a7c18f500f9d96102a806c9131172058446946278c4e1b2a805c5051d95402676087090aa1401e255842ca00b3b040ed464d8c9a19d2801c03d0a0a154c3848ec11e0240061118f629fff14142aa4ffd8a5a3daa7fdc03d063e0fdc0ab4fad8a5a3eb27fcc63b0d3e0a82341c53900d2093c3414ff784ca3fd62a28eb49f9b3f347b3440d80ce10327f9c4bb0d4a1bba322c0631f16094c32245638ac616427f8c46b08ea0f1a7f7c5131f413bee2078ed28adb13a42bf40a38ada028c11046bf8a12027401b822b017a1afc18e46d7873a3bea1edcdad0dae0f6a7d6cfad1f3915662ac8f9c9fdb1c1c7f5cf031b593fa675187090aad156673885589fcf15a437f4fe58e1e155a7f1c5010aa93d9e01b8f669fc3143418f4fdf8a061ca27eec0451fb714541974e85849a3a127ecc4670991156638385578ab2134c2ab4fd7895206fa73ac40f1ce93f5625a81c49fa7302460584769fa312cc0df4fcd9d363daa7d6cf0b1ed53e8e7b5850300761c24751831e9f3b01847d64f798a5a07aa7b5c5030aa53d9e1cf8efa8d071a0c6d64f658a320cba7b0c46508da0f1a7a4c4a91cd13c3e30c84ce9dc7123c0d44e8581be3d840f546cf9b5a14e412686838d9e1a0c0f54e7b89fe15423a7c4b305f639a2005c64d00151d0e2a5828e8e7b14f414746e39dee1294371473b86223b8a39bc35f1ec91cae0c88e7a8e5314b478747258a5a155a389c2d91e9115be2fd856e8e0b0d6c7d1470380ae3eb2380c05b1f011bfe1888f6a8def01a47bc46f586163d9a205c1c70815067e0c5819e836706340d941b9831a06e20edc1c703b506860c581a08347062c0d1419b8316066a0cec18b03390c861848320836f06340db41b5831a06d20f4c1c903d10cf6185833c83d707240f546eb85ee3a1235dc3671f99027e35d809e8cc31aec330464b8d76192a312c6f70c491b5637b86f48d5b1bdc36a46558dee195231cc6ad0c7118a637586288d9b1bac36646d38e521b4a368c7290da1191e39486468d4b1d0c352463b8e8618ea353c74f0d4d1a763a7869c8dd31c9439b463f8e7a18fa30ec73b0c39169e39585a68acf1c4c2b344dd8e0a1372373c70309b91b9638084dc8d531bfc26e44598dd21162353c6e508b11a963738458855b1a9c156463d8d520ab231dc6a50559027e31e809e8c4b18ec04f400b8c4a002a30ec61d001518a6314800a9f2b06447ca4f8b80c63e2a7c4c48f1e493d0e1ae8f8883e707440f94f1f839e3d0a0ecc50b03b136b60348f1e8c470c443114615862236b2183c191060d16ce2fc85b28443074c11046118bee1842309c5f70c250d262fb8614834f06440d341a9832206a20d7c191035d07860e781e0865b0c44196428f86260d220eac1d5051d0fd618b83f4837f064c0df41c5832607120dec193037939de16d8e76865f0c44197432b86220caa7b9c4b11f3910ae2a3842a81ab17dc06a4ea580fa3a92761c3111d850cde295830b1ee60cda7e3c3eb085909161b38fc683db14b40e48fc503d908fe11f82b104893f3e22f83ca9ed30d9c7b44fcd80763da27e5c45b0dc7117c1e346c58a561b143718f468d5714647c9465f8cbe0ab437b86aa8d071ab43414f0d88ba10b2362c30b0d8a0cf420d81749dc30724770824f1e193c3e0e4824f1e1d36be2568dae9f9314ac7994fc780763bd474d8f689f8b3c2c2aa4fc38a0614ac79a4fc188da10da7dfc4ab08613da618485031ed13ef602d85551f3e3eca7d7c65905f910361858fae881310342044fbb8392096c0f5431f86120c7a7dcc1c903d93ede07c80868a9301e42a44fb58a560cea7d9c02d02fe02227d8c0eb004d3ebe20f833c9edf07247b74fad8a5a3e027d5c0a508ed3ea62818fa78a4e154a7d2c105010d3e8e2808f469f4315a42bf4f3b8c723cec2a94f9f9e7618e27cec59f1b5d1c7e78a808487830f0423b442b862601ec21583488dfb15942c884dd0e3e1cf437e4ee3809e0cba391c7370e4a) (ReplayFast.packedGroup 6 0x6540c98179074b05bc5d942518c3e2f243938b150f4a187c5f785650fe2142c0ec86730e3215f41d286950f461c9c082827d04a2093c5e681050fe211d4235880d1d4a0f12406c2b3057e090447481230326278c1ef83b507c22f7451c8a4506ba1fce24d90be8f4b1c9c0eb861f17de1fc40148b471616142c780866f1ce21e945a587e580b63dba3d2cb470a1600a47808ec10e121e941008b5e8f4b149c2a9837316b51c9e3938b428233065c0c981188e4f075c02282b3057e090430f8bef0aca1fc40cb81930e4e142c0ec86730e321a547cd857d1f021e8c08c8b7e8f47094c07d827c8e4f01140cb8193180e0e8c5118253012603d45bb46cf975e050c4a1461f97de075c15982bf048201340218197032a3b44014861f04561b3c590810503ea309c127853300b609f433d81ea8e370dcc62c46cf845606441d185091f36288c4ce8a290e36093c360831d064205245d08b1103f20dac5d6461f8aca010c585861f03ea2d2a30fc24f0a66016c39381ea83af0acc15f8241032a0ae40cb861f0f46073c0eb8ed10d9e009c3f987a504561f945b28b4b04d2093c40a47a586260afc0c882b916c2328c62f8c77163e09a461a824f101a02e43d24b1f8a6200dc0fb81f916623264082835300ba1ff60438f9f1ed51fce15982bf04821fca3d1c2b3057e09043d187f10fe706540cb87fd21c51fc63f890d916c11fc6113822b18251ec63d88253049a30da3d8c47508d6118c2388b7b049e3b1a3d1c2b3057e090462587a3169d187e15982bf0482187c6258b4f0d9e1e8e602822f032a065c3f883a10746310c61f8311004e0744273832f070a0e0c10a46cf969e312c15982bf048206540c88197039e3b440138c3f06260e8c284803718821fcc3d880b10ede1b3c434831d012e1b0c58f863921bd1b3e1a883531892082c58f461f85660afc12081950572065c3d18b8f0c3e099c87081cf1da2009c18990e516962cf45a88b5500c21b3c1a8835316be082c58550e5845643a43f050e185720acc15f82410f46187c1338b8f032a065c872822b21c21f84013831121d31fc41d190e7984e09345bf50e596962cf45a3824d04521f82870c2b3057e09045c7822b0ff1187e5c782b3057e09043d183c3076e06540cb90e104561fc47c083a106223b446168c6d004e368429c806909ce0764197866f0696187a870c3b7032a065c8708b4704521fc47c0831121c71fe401350e1876e06540cb81cf1da2009c7c08882a1bb3c5404350db85ce0c023f8c195032e1fc43f980269f033e041d0839d16a13e065ac83a318ad2e3e15982bf04821e8c0ca8197186a3e0401381cf09ce2e3c62f90db18ee14e45b081cf1826089c0c887a1006a139c3f8832f01660d2c3b08f09012e2cc286dc32f190b0dec1bc8214971f0acc15f8241186a073c6098b61044e419c33787f11ce20e7c6428b8f076631da5c7c53900d22e3a7c0c2b3057e09043d18c3516c20c441898c5f18ee00dc29c806921b6304c11385110fe63c041cf866f190a39c45c7cf81076e2e3a86dc4e503c1046608c80f48f4706540cb81d1004e0c4418990dd16c2317c63b80370f46304c0fb81f916623264082836b0fdf14ac78447a38622317c01b8191044e1fcc3d180b30fde32641888c5f0a2200dc1898c7704062cc41a990da8fdf1d941898c770622317c1a8840b0fde19dc04b86371662437e02e8086a1bb1f9411487fca1b7017482e47e58fca08ac3fe47e583ea2d1a3f0c195032e1f943f08026a1b308a45a350d78112419402e8b3d21ab0ed45aa4627883a189c7be50d381720682868c5190a2e1042867c47f1d0e1802866c2e3053a0c04865c6a10d6515ae2fd856b08ed43260e981d104cd431e24880a9014211dc15a81aca18b120483c50c382d605b40134e5f8932062c24086a48af3087c13645758af215d472f50c1890242da750cea1097942fe0dc90bd8cc612ea85dc74d1cc60bd485481b90b16035c1e74fc189563f041e750b987d612ac19f8f53085e3d562e5815d1ea942de16b80b10341281624c849b1409397e72f8552a16b0f9c21e8404a15b0b2c13a90ac89e313c42e450b38a3e078215bc2f904df1774256861284d709bc15b826aa16317747b950af8b3e186a856c2170465116635c8458a157129c30c82f90691426e10b82770e251d1684d8744a1530bd42508608a14f129c26540ab873602aa852c48f1eb1428e03c8eb29d6f035c75b469f8c761a7c14e468b891a41ca0d1c68b060a068a850c4a70c32132a776c4871dd9427e144909d8b823a5a84dc6d90809426631486e6a12f0ba4303509585aa17042ff46df8dbe1092849c21d050203942cf82f904d9424630c9080a11f39f4300473985421ce43034e9785aa3a5c2ff508d8d42199a845c51d065d422624781aaa10f0b7484346db8cc21b6a843c48f20d942161f5842ea107031c0d3508187c2133a753c3e11d4d41fe2468f58a0fb1294265507b85ea181c73081b8a0f305040cf4e979d2e0a6283bc3eb082141d62e88606a0e7128c265506fa0de0e9a838c48d099519463288180a0df1b4c32e46df8dbe1d523a3c7470da60ea2836c0c7035919463248650a0d7013c7b25069891e06b2833c5112039419602b80ff0109418e28a873a9cd701cc7355061825e3b4282fc53903d5417680e81051e25))) (q (q (ReplayFast.packedGroup 6 0x4140158197032a3b440c98c7918a63ea43878637010e04fe02c816f177502ee58a8bd3006e153c34b8b5b020a00ac0cb81951da2001c28d81cf032215a434985890612140c1db83b31706027402b8fb70c6a3a8c31f831f07ee160c11181dd0176009c0ac8ba5027e05243ac86208d272c545e9803716b60414349469797a62c5401b8b5b020a1af22a7c03716b6065c0ca86971da200dc2a78c8118b20e4c1cf8ae48d2f2f4c58a8697006e1af6349870b0d7a2f22385c47508d6118c2388fd30d1e3b2c02d805718f230a47fb8b828d9f314c33c8c068d7b1a3c765805719260f0c5c44697821604145ac469380561fba33cc05d20851906043805d17b90cf623a846b0789097e0348728848b027407d8644806f2f4c0ca8197006e09145858b211da20cf458c424597a609145a8825f0aad16261d98c5284bf041401587090e1e3b0431b9049010e301c02d81f5184d09165e981950322065c768825f168e00bc2ab870f0c6e09140be817f16822cfc1d2c04f0b11097e19e8197032a3b447f2802b032a064c12f817d0749149676281d6848b435c122433da0324122122c08b04be042c5ac4037806e2f4a029c05d067900de7f280371fd200c428183190d760c7c1fb8245020a021c029805b032205545d04053848a0414043805d032a065c0e881f50a4a2e9402986408a4b06440aa42458322055459f4037961600dc29285270a5a2cd458e8eb520b607d41238b0f163203ec113870a806f00dc281819503221554122870916223a8c760831f20ce0fdc58c804d02b1190618980268a1315a478b43218a06141461f80511809094631b870f03af14a42aa412586c63f32003cbd3000e2fb2042c05902f20212003c1d705660afc1208251000e0c8404a847108c601140208413024a08ac28483a3146e28ec3208bab0cf20d845d283b3175119061fd8be48a1301145eb432185660afc12081d704a2001c0928b2b064219041d98b250a120e8c40a8b210a16013c0ec8ec10e121a4c597852b06b6154a349c46308e218542f884148cf30d3c51b464183ae094400382b3057e090409283210c820e8c284464186962054590850b07060ddc5978679164914260eb8251000e0acc15f8241024a0c8411583b7161e03ec09188e4864308ac15982bf04822ca41d081090d9d04ee5ee835117d104960148b0b008a010c0208b510fe22d1c0928b5f02763e0459f8b5108c611c45ad841307f628ea09dcb3f16a2118c238838907662d545ad8413069e0fec57541258a12102c33b8ec10d821c2436b8b5907662d541a88f46800f2d0c12881d70052041400381250d2604ec19083b717190c8602e84ff06be14ac81b413b80ba0c2c082822b0052027434b832118ba01440278c11175a071c0ec866f0ce619dc30e86410c6e02ec09d8084864304141a983208d2f13fc1af852b1e751a4e01483b3020a08ac63a86970cfa1a4c13e8247076e2e0c7ce8ff518511a5e27f8475032a11ac2318471032e3a8c76081d91fa63b4462983a306d60c72092c007020a08ac03f825103ae00a415982bf04821a5c38e83a11f02320c63680511b42071c824866f0cee18dc1e18125170e015c35e90648e3b0414115807f05660afc12086ce8e2b0dc41e18c748d2f001c082822b00fe075c15982bf04821a5c367c12b11c91a5e02e810507423e04641805120863682003c105045609440eb802905660afc12081910d2e071c285901d0cde19dc31b85f10e2a001c185805d20ba02141a9835918ae322c0278ba9052a266451480af02761872003c5f10a16407433b86370ce6190433781c7020a08ac03f802905660afc120871d000e021435e812507861b3a35ec02903222394460876307423e04057804f0c3a04ec5d44007800e015c35e471d8a16407433b86370ce61904082822b20ba3edc00386bd817a0e8435e47158d2e142c80e86770c6e09440eb802907661c5482e8fb700ba0edc5c147158be21b3c1ae85f3192d1b3e159822b057e090463e846308e231c41b48c53009e2e9420a829507fa28aa35fc6bf18da0dbc63846bf86b20d7464046bd970e0f0c6364697841217cc611457d863a1af4043432187461afa128c2bf04a2091c0eb80290566090434b880d06422054114850b1e0219bc339871d0e3215f459a804518c515f640a850b0452091c15f82b90aca16442be85310d9e01147c0866d18a51b3e15f82b916162c94084866d16510c8615982bf0482091c40682b904da0c84367856512862c2c0848f9b16521c54336871d1f1a2c924a1c04317911b3e59a8043182d0c862848029032208a4780866f0ce619dc38e87190d82250c5b28b35074601044ce86cf0641250e28483190aca16447cd857d0a6243547c0480d805220344a18b0b008a010c5a887f1168e142413e8f0114473b043494943845609f434983cd1d823e6c0ec8815902a01440228b18902b2c840218c06901b2d9459a822b008a318c1d1809311c91a5e15f82b904a209b412381d7005220343f886970a163c0433786730e3a1a5413e82bf0572091c085810516b22d9433685650b2214c45aa480d857e0ae412881f504d11e967af8bb88e4f0ed46434697805211d4235846308e21fc45a38c17020a09f43498697079a18fc31b8f9b180e013c5cf861f010a001c02e80bd1fa60e841da8da08c3f) (ReplayFast.packedGroup 6 0x310c296802b06e240a47db8c4d0c6a18cc31b85690a863a8c738870f1ece3d6c61f8c510dfe3f8c6274b51985a09345c348c1918230925a3c519062230341b981d108ea0654235846308e2065c0278a37004e3f4c03c852b176605f420f840d0d963ae47668ed2967f044408b8006966b06540cb84f309ea009a598c17f0e6d193628782950c9903760158fb7013a03743194b2180963c8a58ec2bf056606440cb80cd01a2012411e4b1986a60cea51bc195032e074403e80269447144401e861d9e263c020f4c05b010d03760e486431ce207ac0f480dd09b2059430e480986e214b482047fd894206e238ac3590e291af635e87fd18ad1f8624582db0c011e8e73283008edf31241af8c408ecf1ac417e476586e2141481c46898d121ad23afc44102c22efa33dc47508d60f2a0a5d0490233288c13e4095849e3e647b7400b8016052a049c5dd085900de0038bd3168603ec0828b7500d62c52003c00717a600dc04987ed02320d2c1c4837f012a19ec0fb8b4317ae2fa45ee8bcd01f6140c12f8b75076e2fba33dc095006e024c08c838906962f4c5a1867b01f60edc5ba4095806e046404b809517a60afc0ca82b3032e1d7c01381cf04761f843b0475f812600dc08c80070fda025c1a58bd3057e0acc0c8875f1686081c11d876701721d923b3cbc917ae1a5e01e85110ece419a33dcbe916862f247658bee8233001c15982bf006e04640218a36823306540cb811909ca139c0134119800e00dc15f81950566065c58c802709e6046410586968233065c0ca8b19004e13cc00385831686065c0ca8b19004e0c4c003803701261fb45e98475057e0acc23582b9044608ec0fb867b0232314c613852b00d21dbc3f68c27076e406c5bf467b862630cc63a853900d219ec1db901b171919ee1898475057e11ac15c876e82330c4c15f82b9163a09a408c87b110120d446148b8318f23e7433d87a2963b0c4c1db887306a230a45c1852d203d2c6600382bf0566073c27a86968fdb14640228385065d04ee09d8bd68edf09a408c83ce812700dc0ff80928ecf3a7c18e46c1a0164122093c02706260f1a049c03717a60afc15982b9032e064c3b7823b024e1d9c360826901ea03dc04987e1966a2d0a049c0930fc11b0609387ed0d812c2e23a846b08c611c45aa82271fa51d9e09387ed17a61b045e6824f17dd1b061e18bdc824f0acc15f876f04762f845e98007024e1d9c3d886c911c6243c82486770d823ce47b390e6921f2e341268c3291c730041268b768ecf0afc159876f0476001c3b388c589ce2c72434cc011f3a30423b3cbe117a6049c08482b9057e099c3f682b30ede08ec01b8007032a065c46288691632009c3b38093044e301c1b18c108127024c46d476788ea11ac3b348c5832a065c1888045004d21a65f08bd3024e042415f87ed05661dbc11d8037032a06440cb8b19118a009a3b3c6c90795049e15f87ed05661dbc11d8be1006e2f4c0038475032a11ac0cb8b5516962cf418983cb024e009c0228b5110d21b247d68b5e824f2f8415c82bf04ce2f4c5a58b3d02060934093876690d32d44364836316bd1fb6434833505660afc3b7823b17c200dc5e9800716160cf45908b310fda0d5c1a68c5c8fdb04240c887ed118b0254049890f118a02e447147ed832a065c3f68026966306540cb8045004e2cc43f6c7ed0212025c3b847ed8fda2cd61138bc896630d5c1aa8c8c9643001c2b482b3057e1dbc11d871a96170cd423a846b16962d1c5908b0b16bd2c861ab8b1f9fda416258ec4f50b0d21a627982b3057e1dbc11d800709ca160a3b7cbe1032e06540e780370086009c58c8bd31686065c0ca81cf0086009c7688bd702120e7c1a6876f012e21a258cc31317b92c4615f82b9032e064c07a83c304d12c3e19a833c96171b241e24a3b947631641b28c8094770da41b78c56946f08ec2704a298a260af4238856909f617c42f585b29333021c78a8f6e928730b41b28c268e3f016c38f8f6e8eb305fc6174037806e1d645f448c1969630dc614824516f51d660cb819505660afc3ac823b039e001c28981dd004e13cc2bf4815805600c45a8480d91ea242c3f8c27511d11d8e0308e848eb3138400340bd9df202f238ece7303d51c6e28985808e1700bc0158b4680a7106c029415982b20d4c1b48c7082b3314c1ae8c58806f001c15f81950566065c01b81590e161c6c768823b1e711c6e1d9871b06d60d7c2c4471b964a0d44590470b800e05642b48037057e065415981970d7a146476886978476161a0acc037032a065c0ac86971da21af635e836b06e2315a35ecb2906c62c8234bc159006e2f4c0cb81930c422c2c59a8b191652089c82481090ce61a543d1827d161e091c09580f48c430dcc1b88c8082b300dc5e981590c420dcc1af8b5b0a9e2fbc1da8c0d1712089c8248a230f45153e23a846b08c611c47e9854f18f118860ac8bd316162cd458c854f8a4e1414804904882b300dc5e982bf032a0ae40cb8ed102b22c2c59a8b2106a22c941da8b0f04da094c0cb8195039e0c4c0138191134a077451280b914c905660cb81951da202ee1b5871a806f2f4c01b8b150d2e2d6c01581050176153c3f781588a9f02ec58a80370a9e1a5c5ad8197032a3b441da86210c6e1c3c349cc931f52316231fc057171118867db8b8882b3)) (q (ReplayFast.packedGroup 6 0x118c23887271d8d04fe00180dd027e078402580470092091412f8265078602142818557067700340c987090e1e3a8c7608637063e021c045805906423d7c5cd43218676187a042c193180e2e8c2828c630a4e154c3878637010a1e92132c04b04be0124023831317da0c846038ba316fe141402b80870c6a18dc760870f03b6154c14a85290a4e319c635826518c50c86025825f0092011c1e8831300fe2fb40c8854f0252034411185590c6a18dc760870f08163ea47b58b9f0a523f841904559810e015c5ba454f83261b0c31c808700ae01647af8b728677051c0ed4321982e307c60d82658ad216a428b8f1684bf064407b810b020230fc5be83c3189a149c7b587091d82097c068424583c20034001824501ee042c0808b1116f9091606e81e1008e04fc12280870116016c3ac8ba0848b03740f08049008e012c009813f000618dc387824504ca016c40442658c6e1c3c31a8ea306262fb46138b61174215a42a18fe11ed630e42948517187616a427d4245980e3ff460041e180060c4c51b80dd00fe2fb40c8819701a608e410a413f80060c4c06e8bed0322065c0008029005e091451b810b01a6088c11c8c01012a1c542ac83c30cf10316603851b04720782001c0dd00fe2fb4001813f018a00a4018802f005a1dbc19083d10322065c069823904ca301a190cbed0322065c32280d30472301c5cf85191da6103c6068b47183621a47858704818b06440cb80c5064203dc0664321864203143f78bed0322065c6368f23022a034c5c182230472015c60480870ce2102a190c0c502160c8431a86408643042c5f68475032211ac2318471032e3b0406982230472102c3f78fd284cb0e4435540c5864201240068223018a0994760840b1791099613286c71f6a2f72132c1970326017402d805718522e0c13280f486430124023804b0322064c06880f7064218d4043805d00b23d7c5dd43218d9e3a8c3f78ba50d7631c209fcbed0322065c620805d027e091404386350c6e3b04387825f01a60c847a3425f97da088c11c840b180909160c8819704bd04fe02e8191032e03dc09f8029019904fe07b8191032e033407b852b032201241228c048007037409f8002848b0344111833a827f03dc0c8813f00ba14ac1228f2301a200a40248223182e0cee2058f05067509162958191048a3c8c0688029009601241118c070a0a403a122c52b00ba3ccc7d4413f832231e47918b2101a200a40248c53044630247d48ec50815000e06e8195032609140e8854f00061fbc63c852713323ea43878637010e015409f499997da06540cb8c530622012c013876f00aa410240ac22301a519160c881970cf20334069811501bf08e46d0400383a22fb40ca8197000200a40018031005e1c543b786450cf201d401383110d9e08e485980df18cd1dbe23a819108d6118c23881970c863f4a38ac191032e190c60b46798322065c3218b768a9f03745f68191032e2e3c12fc0290cf1091606e8bed0322065c122852d04be31042a78f090cf300bc60286438472034a12fc25f0489153e0148f0884bf2fbc296805b1dc1091606e8bed185219e460081f18a3608e402481e081bf140479a40dd97da001c01b805501ba037c03a807303e2153c3218245169630a45da802b0a56021c3198f03081a30ba122c00701be01d40f88bed01ba153c32180730e2a00ac5a78b55048a2d9412f85010bca2da238ac52d000e015401b80870c6639c47bc8715049e3c2462047158a5a00dc7848c788c87001c02a803718922d7c6198c9d005626622a7c54f0c862e6463a464386be1dba0f8c0df076e001c06f807501ba00dc32181f118ea2d7c619802b1f0907c606e80df0c862fb42b4803703e214ac78488150def14642bf41f181ba001c02a803703e1190e38a8c8306be31b2122cb5f16822d2c5b5835f0ded07c663a8b5518da00ac1b8904481bf03740038055006e2fb40f8851b048a31d46208b8316aa02743b78fb70c66190c06f825316173e8463c476f86960dac7618c52848b001c02a8037048a0d7c295903f0a560d7c59e8f2116851bd6281831c848b2fb46248b8d16be2e641228c9d03e2146c7d041f181ba001c02a803717da1c2c2a780870c6a3b040f886f483df07bc13346f598ea3104585840b181107c601b870b17da03742a787ef000e01fc10a81f100f200dc02a870b17da03742a780870c663c0c31a8ec1003631246088b5f171a2f04833905d048a1bd462e850f193a32847f38c9e8a9f3c643b78b9918ea2d541b58c531e72153a5ccc35f06ba32325cacb771f16305a5c7c76f1882312462685271e110376003807f00fa037410a46ff86ee3d9206ec00700ee01f402a80dd07662d6437f8c4d187e30945be8c49169e0dac81346ff8dfe2e3c5c88b8d16f63f7c5bf4b8f968618cc31b8e710e1e2d84381902d19392d866198c371f52309a5acc3771d851bfe1a58ec30176188662e83691919037600380370dfe03743108c8306de323206ec07700f601f402a8b5916be2f045c68c33121e03725acc07708ea11ac1e5801b17da15a428d801d0a8613ec03b807b00fa01545ac8b7b16e62cf4296802b010e18cc31b8e710e1e3d6c2a98b990a0216a45ca4b5980fa2d0c3198e711f3a2f325a1cfb716851bfe003807700fa01ec00d8bed184a2df46248b4f176e) (ReplayFast.packedGroup 6 0x65e05981a0831309e448a415985f63f5209fc02f0a0a1cda09dc05b1ef1049e7518ffa81bb013c77d40c587023f72048c03d0a220c7a047c29503b501d62828f4680df3f140f540158a060d9c394400380062c5400a806f00d62cfa037cbed002a01bc047834b01ba06540cb800700ea1aac0488313146e009c5f08bd705720afc1338361188a2e24617824d102102460488c7118da0d846294091812231641aa8c5681230d3c1a68c80810b2f5c5f2834f17b901be00a80dd08ea06542358197011e001c03a8097024e2f4c5ba82b903a24324403824d1799005606e80151e46001a00ac09117da0afc23582b908e204fc003803700e201bc035806d04ce10bc00a80c5027631246208bb7188a021420f8912827704fc0038037057201bc15f806b04ce031400a807108d611c4036842f17da064c4878085201a2ed41268b72810b04ec3f6808506ae0db463840c580e211ac238806d085e064c47788f311961d7c4594015827e001c0388bed018a01c400a40d38a22034a09fcf2301bb003401f800681a700f406e408596a2310a03ac11d1e4500a601e85111e01005623a846b00d60f3a001cbed00060054014807502b2021435f4075800601d45f682091e32138203ac313002a28dc014834b17da1aac069807500b6015c4a183b516f5034e07b8f2280eb00a41a58bed0d5601d41d98a3a80eb00a41a58bed0d560c4c00a8a3717a606440cb80d304462f5c1b48c2f012a324a014cbd3002a000c15f82b900ea00a41898a3706fa0ed413383b30f62297a03ac075005300a45ee4075802a01d459a800317da144c2bf407580ea000c5f68f8f0626005451b8bd3057e064415c819700aa01dc133813f0c86062209fc01b0a7a0c4c289813e831307840c48191032e305c6318815144506260c88197102a02546008a23184d01d60c48bd30052001c01b805517da000c2898b550056021c3198e711fe201d46148f6f1615062600380030a7a01dc003801b003a2fb4514867a827f15a42d0813f09f500a60018189005208243854189805200bc5e48bed002a06440cb86428053017400a800317da06440cb8189005209140428f23022a034c07b82230472021c3198f03172a288c5bf8f8b18c509160148b0e83c3042c132418997da000c19a8007018a017401b80870c6639c45e9818904020cd446087b120bd062602e8037010e18cc738800700ea2fbc7b78bcc818b006c00e8513057e0ae42b4853b09f604fc2d080c5076e07ba09fc46b05720af423885d90c2617b42d940c588ea11ac06285a081bb0c7474f8f00818b03c41e3408587063d9200acbd30006080400a402997da3fbc0014015818a00545f680031fde0034003804b184e30a41a98029186e0214298904b16f503160068007009600540ac8bed00063fbc0f18029001a02140628b830d062e42062c05b01fe021c3198e711e063dbc6d68c78810b0afc15c8269000e065c0c9833d022a03d200ac00d000e000c06e80c500b614f40248047009600a4009801517da144c51d8085027e2e7c5d4810b010e288c31982231ce23dbc3648bae827f012c51d805b009200a45f6813f0c6a18cc7518e711ede062408581e120aa30346498a2304461b220f0c04917da14447f78c16831336848188c80827f021c7d9810b1901021651d805b17da2e8c6038c5718b202140858fb30e3e414c3198c6318ce39c42b484fb0b5231ac29b870107862dfa06fc17f1d7d037600182011799034606888b50286230a068c149028e22ba062c00d032a11ac23881931dbe17ac0b78430817719b4752408582fe3162001cbed01ba000c1a586ab0176000c06e8bed06961aac310400397d203745f68191032e000c09f8085005200c401780c501a6096406f4085827e000c06e80d1010a118c1898335146e012c2c48c56810b0374001813f01a20c4c0c48a370096011c0248c57187e021407f83b516fd062606e8003027e03440c48bed032a065c0f08ed104b236846438c43185a141412f41e1984e091402d8c3f16fe03fc0f0808684b3146481941e1987e1ec4190418997da02b40c48191032e003402a807d00ee034c791854f047203dc37f8c07010e309c12c8b7e81a304fc00180dd17da06440cb831901a20784006805500ee153c1d98f2301a603dc1118239010e288c60288e30641153e621854f18590786068813f00060784231c3b3185a016c23183b30786153e5c380ff21ba1c0a0f0c0d10a060c6409f80030626037403f81e1184a016c2a780490429153e0ca8191032e3c8c01380d301ee073c1118a231809078612287b103c2015c190833b81fe021a190c6330c6e39c43878f7916c107865bd81e104bf016c394424580fe035c58881e101ee04542938c2d00b61af2068c13f00060c4c06e8a37008e097c5e980ff01a22ea41da8b6e81a30cec07b8313146e012403e8503032203fc0f082450a4e1c243878fa31d8218dc1fd83210112034431f8223076a102c6d0433b87860ecc621826581fe2e1a12fc0dd00060c4c51b8049008e140c09f833b04be2ea47d483b3175d097e0018313146e037402380490a060cec09f807f0322097c31a8ea31d821aec13283c3076636842058223209d118e1d98c4284cb0c64349425f862628dc02380490a060cec043808b00ae05fc31f83c3048b3ea40f0c47508d6)))) (q (q (ReplayFast.packedGroup 6 0xbac144865e8337086c0cd89db0386287c56f8aa315862634173848b05a605040af86430ca2195c3248e630d6206cc07f82fc8b3716c41f981d483370b6410d8a6304fe2ed44ec8a1d05ea2a84169819b12ce0c047328c0683370b4c0cd81050b3525ce17a8be08b3725cc2cd8c2688b7116c7e7421f85d2087a53cc37f013126e614490cc92cf29e44dc8aab12ce0ba45384b3f986e1822538c48b1869298e0e1821a851b17e414682c494ab398c3a68b3e92ff170424181471d2d065e1698197185e25fa4d1c3e3078d17361668b5a8437086c2e647979cfe39dc09c8c2c8b9b29544d182cd1452298a10dca710436276c5518adf059a09e417e86b10c92122c321898c8437186c56e8a7104f20b641118bb505461abc4ec82cd15422fec10681fb040a083c66c8db71b52380c0e4805b0a5a00bc2828f010cde3b0473887091f721554144825701061a8c2e68797043530e66118e930c7d30de16d8b4e986b2eac3214c3394522b723a9c1630ea530be0a08e7e985330a43574b6b961214ec582419b94022a14555897316d60504332864903352ebe29e84fa94e32ebc52782ef14e130b62da8e6697772eec32d42d993b229145e682d88ea70bbc2e887530a7530a673187fc984f05043284c259d12432c17e4a6394aa230417e86b10c92298a611c2d3090a05240cf4c1f8916052484e4c1b8d622d8260bc2db091619243a08c16967f0bd459f473785da1cda60bc2451d221802609c167093e0a8484681b69823171c27d4c0d862e0c442084c098202331a603c98b16d62c222cdca0112e6057c55545958b2a166a602c3cf067e0f8a0a9c00d02a5300600b800d019d2fbe25082f5036d1ff617a87fc97d33d7c77f4be1860239945b54bdd8f622ed25e6c57b15f12d962558b648b0f145c2c347b18f622b7210fcb4f0c1102ae10f80aa8b3b0e6479645978b2e167427d4bc98b1642a2344c689177d2f061f98476977f0b2c1814bbb8ca6060a5cfc5cb086d1ab65cf81e682b7127c21e815a87531ab41d441e785d20c0a0f2c1e703ca42625dcc07302dd095e175874d0d3a095c3514bb79cfa0c0a5dac61b1b952ece73e8e76975f0bac1798ac2975b195c1798e6310d12eae32c830097530f8c6f84ba5843a09fc11e4ba1890a2e825d1c485059a2e860a1819e973f39944344b9b85b6065a5cccb191fa12e5616d8e7e82b70f9c0ad42718b3e09c25a3c2f509422d1c8544b91878610ca3f7c06d0fdd2e3e0bd8cb8971b07040398e68971336ac696825b1b8906f658c81bc970f116c22f83ce970701b40b74b7f867e12ac1e24b7d807e02625bdc00f01e9002e1fe800a96ef127c17a853b02ce2d1a328c2db0ca239fa5bac69d0cad1bee03681748437086c37d4b73819208ea5b7c15f05412dae2508ef096d3121c1d0860096cb3d842174b6185c60c025afcf1b0b85181616785fe88ab1154303425784ae1812344c68921590e3619f838c96bb02c46884b5b9f5e065a5aac5cb1ee51c76166819680cb019438e4b518096104a5a7c75f0ead2d2e19f83c8968f39840db4b438c9209ec3b34b4185d23a1a59fd0a91d6e1ff259ece930489243e2cf890e90d312844344b35943a036c5374b219f5e39fa58cc0ef1e7d0aae58582fc853f122c30042578556095c14f4b1185e206e2078c0f11f6127e624582db1622067a076c0ed13f11d0e06d82f10e852c467498e7694c7268c0cb8a62961f3cbc0068f2a961739940d94a3b9cca06e251bc175038128a613c8a6e93f3039c013499983823a0c0ba47f78fea1fdc27d46558caa1ada4a1c8a1114a13ea489c7b115f20aa4522490f85f203cc75847278bba36ba38fc04701821c9a16cc2d909161c7c74986008c5f18bc35b48ef835623bc0d648f385ce0b8c4fc48c185ca2302477c047019d238e0d681ab008e3caa465c27b0551230e7798d111b7a03f469648c185c6293a45ac1071a2122ce17c8eaa915f121c43e486981b606e240ac7a31de1202673282fc900f012c76947f1896218423f7c06b02b108861438dca814f029c11047b184f6291230bc4b505f6185a2cdc59b09f51e9613c8eee8b5312442d4476f85c63a1a3afc6b906011d6673b81390b6a105a291c3230a451d0e24f81b88e27035c73442a9859e3bb4389874b055239b239bc167093e06da393c621004d1c7e24590b68e2b16dc398470b89560f2a381c33f0865037e1b480de8e0314b47ba46eb8322431a367c2cf219d1b0e1b38f688d7f00f480846bd8a56408235dc3631f591a4e1a88fc28cf714040eb408f8a1e023a33cc2790fe119b602e8b188c8b128483d464385a641e2320c05b206900ee01d90148c4b012c7bb418f831e189204fc18f013d16ce16b85b28ab312842ac453b85de14ea122c2db048918fe24190948c730b74836462183261baa06ec51d01b90e1e1c38fdc8c3f01f43a1461380a23c7a2f6c2f51cc61d342508559036e172c0ae84308b67122486945a9835606b40508eac8b13053c0d7455985ea181a2a7c48302860b6c0cf453b893a41d20cbc489032d11d624c84ba88e3057c260446b892e120425d446396ba2d6c23b415b82b606da005c09d0066002a1bec49f02c206da19ec43f097d0c8625980e31cd10af625d82659d52181a12fc4b505f6184a12cc62d0979091624581a083c3186425385dd0c21) (q (ReplayFast.packedGroup 6 0x5fc3134baf84122faa11ac5fb0bf20c4c5d74049809208d4716c1131e5538666398c5b192a150c6c24e1786d640f270acc690aa137162ef842c9b7b36f41a8835b18b536f6639836718a936be6d68c7e9b0b17ec2fc81cf0622148427d4d7d8a5614b46154d7b9862311c7ce8b8a98d3140c2808c689a8708a47804d3f80c2093403749198af62462037c52d00dd34ee1d58f2c9a670b9c164828905fa13c4357462d88ea18b45b04bbb82862eec5d04d2f85ce126c7744671845219c2696c013065d34a60358098805700ac7d24d15805e021a684c5391e39338617d81c0979b2f3484b4cc7891a104265cca3f0af62bca657ccaf122a0f4c48c4caf87b20f5c5724443930a262c221897c84cb126413241538032054a651c15f05da301a650c48f035d327e2468e66993b2e5478881b68ea70a243a94c9987ba3bda64bc499059e324e174875f897a1d163af86f88e1718b425f46c58c7e17043a242bf8e160f22159c6b90545023e01c808e81d70b4c86240ab81d602aa120c2bf000615c4159824080d301a43624ac9894242ea4b5cc93159211144b54c938892110c4b74c79859a31e2146c1950519322e24c8ed50975321e17482e505c6294a5dccce106c633da5dbcbb71a76350c1278d3e976f2ee45db8e1498fb0b5c0d04c799756068263bc49909362362627c2e706f92c4606d8b10966b12ac217446588ca2cd2619c07b051d198e33184bc9827126c32b86491cc61bbc0dc810309792b6656c8c13195e0414684470b8e160a3a45ccc4f117130266048c33195e042c6974c6d89323ba2635c35b066d319e26f828e979b2f343aa426584ca12f2631c2cb1dd1317e00f8011019d31761d18d1498a7073c6294c5988d211cc1e24c5781060612488c36b1c6522e648888b898a7074c11e4c5188fa11ec56741e7859e079a627c449088622ea626c44515c5312e48d83d3122d1a4e02e8692916f22dc2228908989316cc330874b1dd9239647289069397120423e847b1395301624c82e9059e3b9a15ec499057922d660288b4988b0b3c86d4c438a9210b20dac49b0c6206d2620c32f002613ea61fc2e7060530ee022832e982303346084c33981203fc0818ccc801f003c00680f4985f12c430b82fb08560702616c0970251309e7218e4d06be33c2612c5190655201e28c8806982703fc07d8caa800f2c740034c119822304c68a80f91999304e07e81011955198e33181b6982334bc6848107195d30266968c091b79301e24d90bd036d30166028d15020a3332602c109021632aa45acdbd116a331a275c28f09d60fd2472c8f104ea23925f0c3eb1e5a0eac2174bdd84a609346d94bcd8daa12f25dcc253049a38625dbc25b1c592ed61678bb70c092dee3a08eec96d7126c0dc4b5b89360b9c25e866303712cd623683ce9223111448843758892020c1ec837493b7124431c44f185e2063427845c58b8a304234dc5b30cb22efa28bc0e30e9d0a7e16d86490e82091414f80ad0d3513c6731869d0d4606cc12a829c88ab145c278857e826704cc22a817718651fc617689da8ce302243388f008f6312440d6453780d62dec04c413388aa05dc099417180e605c20cbc0791d6904ce22a8133032e2cd429b8ac101ee372469684b104c618446bf905b053636aa0cbc45502ee065a29bc4550bba04cc5608b0516b6059c50e4197826611540cb81fb040a083c10680f7050e088c560898b166a1ec429b83c304c61fc40af8a1c8fe335ec6c28cbb1b1235f46c085290a0a020c79b45379a6e34ac6948d33195e14dc01785050106403a3d8c5dd16d5098e5618bb8832f11543f8813308aa172c2ee8aa1158228745558b048267115417d84b503821d3c0cb80d504be06442fb8bb518661ec413182dd02660b125dac45505f612d40e08bb504bd2dce0ee8b72976b05745adc5cb16b52dbe17d826f02e92dae2e5898b15822c140b18b5b95822b741678add15422b7e1718c2495b3344466380f91a592b0e00f801901e916be28e85c8826704cc2d781d495570a241768c12954739bc29d4a4f859e18fc434ce7d05fd162624882dd0192162238fc2f310d115be12d8e1688ab2c2456e8455032e15bc5508ac105922d8435786b10e9a1d045b5863f16020fac38f8a1d122712ac2f6471f954218fc58084910592229445084af17ba0b7457c84870c0217fc2b885b51d16399c0a6871e8adf2b742b784548d5b16d4527456f84fe244a22acadd14522ed456e8a29032e0a8c35786b10e821ab43a682e903222a845378ac1059218fc1448b6b160212bc1f58491041e095c2e585f5085a16d42e385c5068a3bf44a18571073215ac2b742578e9a115412b46ad94520ba45508a6f143a0b243564a63859e1802527c5cb0be90fc62ed83f10859287e2488f2c8b5b092414e45478a8e16b2500c1472169276e33386a10d0d1c9e10b82d10c751a1e1448b6e85b312ac602870a8463003c00f815683c71a1c31d82910461066e5e68a44832f0b640cd819713b6167c0f1872711e60b3c18086af1cc6287456087371609078e13f8a8514022aac2cf82ed05120be43938e9515b2078c39b81670cce1a8414e49db85b2066c487819793b22a846198196931b008400d80f492cf17747b64197832e192435889671cb62b724b3ca4f1dde2aaa34dc571047d194634d86428437) (ReplayFast.packedGroup 6 0x38417b821d050209b2441c2c90601215e180847d04b11f3e139826c8f9b1e2443387cd0f9e215a210c4af084121ee1668b969067035c419486d803a22b22b7cd410ade38c2422cdb51c12096c69b483397ba2e22415c0c704751f7624c888a8eeb19c43ba47cf85ea0df211ec2c104791e3e7478eec8f17120c1f381470d89021604288a48eeb21b4222878a89e7202462740d38452034a210c0e1084113b61cf839d1a310c5e6e78c5d1bd908f60f4823c8127162c04984f309da16840e18085114a0c4c18a882b09321f743aa866b0daa0c5c23e84bb097a0f443ba80e516b212ac1e34317810a229424c8313062e1f3c17a81b702ba2cd443d837d0f1d20ae04988ac8fbb42a43ee47758eea0f5c441479d89223032049c085003a2292012c0e10e9d0076049879d05f612d4012801d146d1e76012801d02de311c3ee849b0f3a2184422882b10660b2473186af16c1316e6278e6521b521be437878a98ab0b345dd4c4786260c5c25685dd086d20f623f8ca290673bc441e82e7106521be21f886e907b3bc41be883c984712041668d2e97e711fc1678d2e97b32dbc67046db85f609ba202cc230db610125e1c5f71f2d2ef62e08d629763057c6a34b938e4a356a1a9c35319a1196632c819e93f30b3c5b049438dde1d0431f489987ae3ba2445c3d70979130e84b85cb0985221e24c9096910b0edc2674697883e360a338c671110e0d6c44283110d2e374a443c311110a0c4c6e648858ce20d3c1b383130d2e378243cc4a910e7123c26548258a561542338c6710d2e37ca3ddc7bb1be519c618886710f770d446e847598a4e39ea338c3131bbd198e256847689870c4c18b9006812712b4049449589360bb4331442185ee39a2042c3f9010a123c3dd40859dee0f7443983130622125426180850841130e1898bdf06a21a5c5f544218ce2130c18986970841130e18a83170986131423b4671892a0c4c6f3834f1bf912563388313062212521fcc75906220c4c6e683f90d2e374c1ad8dd08eb30fe434b8759069e0d446f9475987f20c4c34b8de106ce377a34bc3130d2e17cc6f346978d2e0d3c2f98dfc8d2f0c442f98dda892b37341aa8dd0839b050c6ad41cb8396073431d43f9892a0fe434b8887187220921fcc69717622e4c3ac887907f2222a43ccde9098a37f23accbb10eb20fe45f38be5094a3a023acc88b0d2f1a5c24a894281270c4c18b8092892b1d645d884950dde19243a0824507461f8224acb93091612f424c8497092a0c4c18b8899085a177445647599726122c3ac84bd092a22123accbb106221bbc4fc875910f12ec65c988730ce22ec41ef8943177a220a442c313062e12f424b849910f6024c4424bbd89161dd45cd80b30cba192436986ef074e114c25e4baf816641ba338cbaf0ce20c4426184c517b22f5c7404bb197262ebe1888dce97272e4c4394ba78cb61b642014b9785d20c025c9c3d106220c4c5c0c5610715250e27984ed09ca13dc4a14b71874237525acc899087e1e7259ec2db0c921d045b482448eb319243a08759172927e63248741172a100473b469786220c5c2468697082616d409c89f88d2f0c4418b8cc687f72cf43f043f987f20fec4fc46718622376a285c50b0ce1187602b810106e2021a02ec05d005e1872336c39f0d2d10863368df31bd20d5c6ef441f883e36042108de4883f107c20e8d888e4b1c946aa83f91ac51c961fe83fb1bad1c56209908b08291c462858d428cdb19b46f5835b1bb919b61b683551bc1189e01e831e8bf30b6c74387e08acf132430d45478a5a042c2a3406f80b601ba2a6c24f0275147e082805b20490ffe0318fb4875314ac33643958e223e720f4c1f503d10b0e7f2808a84933f2438241e9979e07a41038b1683d307a473887070cfa3a8c5d782c3049217e428f85c907ee0e54281836b1f0d0e5662d83730e490b0e2ab834b1d8509262968e1483d3016c5d7820503d20dcc1b5835f188e3dbc70c41e9975e07a416182490e490b0e018854c83d32ebc1618627049207a45f9424980b608145d782c317aa1c1c7b78f9d18ca2e041e18feb18a907a65d782c30c4e1c247518c690a5a07241848f870e2a08145d782c317aa189c3878637006207a408587091d46016c6348f8707fe1bd4015813b04923dbc2b983950752159a313cc691de9153628185f90a3e17241fb831f1d363bd2161c20517aa016c5d782091ede189c5ac8c8902160b0a2a3c5531f3e07a2161c05b1ede3e745c98521062214b47dc85fb08e60b0c2348461039e1534654854718f63f94015808b16ce07c465287010e0e3c0c6848163178601cc5b8454d80b63dbc7ce8b931b0a172c7ad854d178601dc5b88b671fca00aa5b8c05b03e202846528ed10e0204bc3878bb10c6e00b40434b59975e155c5d7805b0c4e3f246c285410a863e745c28c7f18de3d6c0858bbd1fca01cc02d802b010e2d5c01680a120c22e9a313c05b1ede2ebc7ce8d850c4e1c1c387863700562d642a18b71076e2e125b8cbaf00b63f243134b598a422d9c8198feb18f5189e02d8f6f1b0a14841888baf041208142fd8473058611a423081cf0c4e15042a38c7b192a1c142f28ca68c4f1c047ce8d850a4217ec5ac85430c4e15fc7024b599b0a2d642a646278cf63614028805b0a9a3b3c1db83f7172e103c5b88d7b170a))) (q (q (ReplayFast.packedGroup 6 0x111c6e84b2785ee0072591c48f21412c6e2f686ae9633036c0ae81b2962f2d941e4815d0b162d1a589c51713f51e7e26584a909461e7a586c3d7156d29c65bd86ee946f10fc25d44b3896622ce7348b8d0a1111ae21f846a915b12942198431076611742634899859e423c181487385ca2b144878a5081630b340588b4318f921be19f8b34862308741338e8b062208ea436c3b30859219e5288aad043a09b417b89fb02060b3c250847d1925218637c86b9172d214e2cf88b28cab0b3432c887a882319243a08796874b10541d28410815312440544187830e1954180484784f22b1417482cf090e211c56084991131211e562831313f60c1c05688471f1118be1ea862e908f0f7455883d1155a09e44b4862f8106079c317810e8c0728bc55b8eed0e961ae4556827b03cd02a61f58191108217bc2f48e670822180c56285f7095a11dc218842d00f611cc75980a90e9d180e1f58191059e210430182e90c360c0425185a90d5e10c42f6807b13f611cc7c486eb06ee19c40028faa90330fac7a94611895a18423cfc9fb12d22af40b0879e8fc70ba40f7c2c914e103c601380f103dd00762548f49003a07023e6c1c314a11efe1ee84ce8f5b128c439479f89420bd40db8e630d5e0b3c180479d955a1e261678c5a8e3f0ba415e46ff891e429a202c485029210120adc16102b516662cc859308d11bde7b08f528afb00c41b2805b0af91b160508047003919c673482af0359190601c85531f461c240a390048677015c19d46278b56101c2e445c59bde34dc0808cd68b7711ec25d45a989463f1a286c50d061200a40ed85bb0ae9045608a8f2a803b00747354597803a31022cac01d0b89159e00e8b988aa300742cb4529803a16520dec01d037903c600e80f08a37007458c40ed803a03b2284c01d0b5113ee00e90c288e700747564469803a13ea013c01d004d118e2828fc4846f08dc716425d80b6097402a4461808a0dec19742c382023c220ecc10b0585075e24186c4824f011419640bb825e01040934009945a15ec54a40058f7e02ec002827303d2146c004807f0429015602d8d14801302ec00285670a362ffc004862700aa08f41d9878880ab07a42f785e90f5a189c11e805516da30f43ce8c2080ab0ecc3d6827305820aec13481e90a52154438480551d82075c60140558a520b0413982b503d208ec03887ad07661c243838ec11ce23e740ec850900aa11848248f0116ce00047b74461839207a460c8c1d049e15942d187e30e6107660f487ed03b240741da8b78847b01c426141d988e611a4230846f08c60d9c5a9405583d2305482484c316c5002600280bb04e6159c5ff805503b217bc3d680091b7a35f40f48045047a302c61585510e121c1c7608e7120923e745ab8b85023a3caa11ecdbd008a35f413981e908e611a4230846f06b6303c2a887090e0e3b0473890491af6118c035871e83b308f46de4055800a02ec2b3851b17fe17bc2f487ad0f3e1c1c78180551b5e30f202ac62703d21e7c38487071d8239c402a8c0b185641247ce8b57170a047401f8d2880ab3c0c02a8feb186101560f4841d1efa342402a8c030986075e8248b4c81770014139856717fe07a42f481ff0176075c58d8b3b164e141429480091e8e2cb4383841d1e063c1a0ebc567000a09cc05d81d903ad02ee16082bb0175075e5ff85e903d22f2c5fc8bdf17ce14147a18f7103ad00260048b2683b30dcc1af8c7280130d6c596400597aa2ffc2b386710f9a17bc2f48819108e00241068004801314b41b9835f005e31cc1d98c95001219041da8b8a801319f47388ec10e0e3c0473d822309c23242002c52d0bf62ce459d8b2d0b460d6c1b38b2716460ecc59b80051d821c2473d86f71665001629681c7011e2c4c02786ff166607642b28e7b161a1c24383811f0e6239c4440800500121dcc205909b03d5211e29685550e121c1c3878ec11ce218dc423820d162d211e02d802f02763454205824701ee3b6240cc1fb179d1f362f787ac8acf159c5ff47bf8a362faa393c7270d61159e23484610bee159a3d7c02f1e011eb60f485050a0230723cfcef50aaa14a461e479da09214b4804478983d22f2c5f88beb1d962d12284c1e90f12142460a47898452089c5b1423d83d20b0415a823b0d5608f23bac22309c11c7e08880988ce307a45e5462784e607a410a451b8be62ffa284c22b169113de01e8ea31d82189c2e081da89cb3dc438244c3823a2df2211c0fb02950fe60208efe826304c474182af03550f1617382cd090206843248c130ecd0c560d78413082a012c845419d82860672189c7a51cca1c7a0a5c22702950c4600e851b0a11024e0088f5c810b108c6ef401d810a0fe4338809306261ebc00e83110f7d0c4e18a879d0126218400e879f0eea0c4623f856106260c441c583d1192d0c562da819109ca13dc2e48491003a024c23f86050e7e1d243a5874d0daa1ae44fc83150932211a18ac09310c219c41898311097a0f4418a8b8110dd0c562618314812721841fc87890f5a111400e885310ce1e7424c88190b6a0b5423f85ff0e7e1d2473186d5012612f218acbc31159024e0498313062a0f443e683c490c321b443047cd895612cc3e6486d946e21b2385c9f907ae1c2a51bc2e908fe0b3c452c74508e9224623f8c048f3f1e7c22288909117) (ReplayFast.packedGroup 6 0xc022cbc1930b2d1e461668bab17451e366808d9902f235da3c2c7f504ea203a3bfc2e705c61f1a3bec139193d0cce0e881d305ee0cca3bcc2c905961f9a3bbc823107e1e5447987d70592220c1448c5b02be25cc3578893114e17742788f73101d1db66a58d97052a36322ddc4450b751a2623f8bb48b2f17dc17d8e8c8487165c12187908b2f1a242cb881e8da7217442987708d6b20443fc827510b9191e24d8b108adf162c2b78253049e34f22bfc7f9099315ec43f433381c2099a121c77f02921de2066c0cd06661db483f8785102e139c009802309f217240ab8243109d0cce26480cd066513262738013004613e40a884c90b921b4c413857f028e165e0a087b28aff006c0118d630b821f4c30c888d02de20dc5d887d08993033424690a120fe1da43ad875d0fc61dda199c48f1eb21dc2121c147177904362478c98819b033425481931232186407b833309921e8c08680050c320ccc27a84ef09ce13e42cb878d1a761df2086c0f70026006c3d180cd0952246430c833309920f4427a84ef09ce008c27c80210b2e1e340ba8fd70382035c15782e1021a23bc3e1410d89ea139c2bf81d3039e314c1218273015a043432386b51db621723e1c15112cd1e8e48c861919320cce273801306661234247889a8f1b004c011802102ae2aec39581ab05ba033a3bed0770bc616a2066c4e7002603341998c99019a139c69640cd90ba246430c87990efa03dc3c680130046008406680cf091e0b740d581570bde41da3c6c7c30f451df648c861901ee004c00d8023094a2c340c8848f0e560c1c8348c991dee0ad404c801b004605bc5f0878d0efa02d46558d171a1e05f43cc477d8efa1f9c3e187ea8f1b212c3c687c310392c3648c86190026008c0a8889b12cf17bc20b489b8046004c0a884e709f21724369889b12cd246607b8919094a123c83981910026008c27c907102ae1cac1fa81ab056a0b747728476923324644238abb8046004c0a884e709f2172436989671da6226a4b3c84f0fa6207a48cc4a720e21b4c27384f90b92008c0098151039e3b4c44d8f4d103d226e3448b928da71b4c3c8488d8036008c2548bd890e713d4273886d85ba219e2bf8c5290a709ec3fc4847894a41c241dc29f1835208617182e510051f4e3d987e311191f3630c86da8f870b243e187d3113625cc41d47c38592316c3ec47a3902e1f0c3c488208f430a2460f479f85d21e7631f87399cfa220a369c77f18721de2344c143028e1e9a334c4a507ba131a32ec227080518461698c348c0710b421785cb02ba1ce222bc4ad12cd100e3f3877d02821e821d3c0f919b108ae1158da5044e370a115c22f0456367a188c91911d1005e00b800d01990ac63d181b6855312240598c78833b12240a1819d0636197432d86d30db20e9c22b8402851b0b9413a869a84db0b9c13c88091621077617b8f48830f186425385dd0c224284267845d10d902fe17482e5158a009452840a9815229ea055c2531a7102a64b48aad0156294417280a91202180c56088830d6e1b5405f8abb08f6111425d847509362c4c56240bf830e02fc3d84187955a02ac52882e511061ac43a082dd145e3bb455b40ab8152240455681c301ca27ec17380ab055e0ac453d828304da167c5628a5501e31abc44140ab94f602a448080e5155a070c4fd82e7050602ac0788ac512d2316c8588abc81e302fc3018ac1155a03c403f8097156225a42248883030e1adc09c86d5035e11e423a40f1817e048a055caad059229ea054c0bf155a2104054827304f209ec5288a2f05ba02ac3cf89fa8157087411d81dd015603cc17b826d06220a3407840a9955a180c560866913f62adc15483d7145e02a417488728153180c560847f155a0b3c1818eeb1dd21adc55e84990daa2b1425f82fb12d2180c5608aad088a2aec054826e8cd32ab43018ac1059e214c55b463982c210fc60343c981c63f4205fc0bf13f61f3455683c904f209d448080c7145d0f2655b8aad05ca02b41e48901018e28bc2bd868887932adc55682e5017e27ec056860315820f5c1e4874f01ae043432386b51db50f263018ac107ae11f455682e5158a211c24c8c63145d02fe056860315822ab424d80bf0792240413c80db162219a43238b0d02190f2605f8aad0c062b040638a2f156e09d423e82e70af6226205fc6031582126c52880bf08f2124455b8abb079224040638a2f09c215ec7768e070e92186c36a90b1097610e455e43c9955a0b3c3018ac107ae1e74697827b145d02fe05f82dd145e2ab43018ac105ce2adc2bd86ce817f294431c886712022adc05f8a2f03562ce45628a710c062b0423e849b097612f41e883d31562167c0728b4307912ce63018ac1156e11f405f81ab09362ce41e883d31562039459d84bb16862c5c55e843f12d12d0e3018ac110820cfc1a08abd08e610e455d4b3b81ca2ab417386f90d722efc1398c2c9673180c5608ab708fa2ab424d82e7097a1be435c8b37910629ea433cab7145e2ab413d82cb0c062b04429c3d708fa34ba31cc63912021e7e55b879d8c062b0423e83d714a2126c55682e717e612f45ad82730dda035c429874d158a18242c588668c072ab4420848f214a24045918ac512d21e7c64c8ab1156e180c16e8307108e030406481ab14a22c9c4fd879d157a02a455d832d0636)) (q (ReplayFast.packedGroup 6 0xf435a8de5049a018401a81031bde0ecc70485331ede19f433f8ec10e421c440148e050446025470080151bf5025628985630b0500d612680351bde1aec700809501360464014409b844608a409d40958d6a379407f8cd7070201c429e806101ae382415f8399012a088c114871b1c0900d607f8cd7006a347401f80610d6a37941d9811d1c1214cc7b7867d1d8200a411180cf01361d8a01ac0610a221ad46f2822720ce03ec04e866f006a39c41cf8f6f09a503fe1bc8dd90f66182c70083791bb21444017805b0d6a379407f8d37076a37bc085860d0afa288c704839d044604ee3648e0481ff03fc09d460b86f23764288802f00b61ad46f2836b0e52151c269c7a71c110de602d86b51bca0de4700852d09a63dbc7ce8e09078634da269c02f0cfa39c4760877920921c441a584639a3a1aac7024379805e016c35a8de506f2118c3058d37049a0cec31a86331d8239c438881eb1c0a134c355901d1a39182e35a8de5076a0f0c6f7860d1c11118e6fd836f0eea37ba09dc24d0d6a37943d4871100523814111813b0c16380209dc52d06d6118c09d460b8d92382430587b386d237ea3d4c05b0cde19dc73886371ede0cec70483650f4f0ecc6f747758d6a37941da8d37205e34743ba8797876638223bac533203d1ad635a877519ae0d746fd47758d6a1dd46ec834f1bf51dd61c387968d6b1dd435a8cd68eeb00bc3d38def0eea34740828f848f4f00bc3ccc10b1f091dd60178797205e37642888feb0cde1c4478087751c091e5e7008b1f1c020d6c6fd47798a0a1c1c2a946b584262c7c70046a380e20262343c3b504d51976038860f86f60262306c10b0c17015478a87e48117149c0e8810b06e240dc2a980590e1e362431b86c5011635942fcc17f1bf512c60bf817d1aca1b146c44467802200340ba43ff85d2126459f419f859a1abc3588e630c9213040bd819e8773119c1dc43fb8592316a11ec37f047900ae02d802a87b7123483b430586ae0ffa168c0a91375078e16881e2858f0b6c3cb41e58392079214dcb8d1331095e175825684d30b2456f4255859226e208bc2ed0d0d04063a284ba8047008c08b885d0202204413c8770820309cc0e781d304a204043db82c7104e0954172848b186a1e6212ac273039e074c12887b704aa200a130c0b307f5008e42e811704c209cc01182af05c2314c2b885f880470984139848b004615c43f08749060a209c32187988047074c0e88269033203340098023039e08fc0568151104e0914330874b1cee16d48578f4c84c313d4273827310da1eda12dc2f905890956166883a84a30b74415411784e6094207ac7fd04a642a205ec2f90ef1006e0e88db7059e006c05e824f04b6372c7778d390d62044c08d87411a3e37c45b4887e80370c840e88db705ca091c0e787d9003609cc35a824d10e603343db88a10cba2daa00dc7d901ea12c41a481d11b6e073c6d48bfb05ca0b3c1238dcb1dde1abc3588e630e82006c69c82550d4621fc24386050522209a00dc3b70036044c6f88b691a3d03d60e88db7048e13d427785a11152382c127825b18523bba00dc1b103a236dc00d802101ae0edc1e180f5037237c46f380f7022e126c1ed835919b102f605e8e0b017a07446d9801b0046132417d860b1c12210414d816f1b0d02f605e860d099102f605e8e03041e0abc27a84e710ce073c6d48dcb09ea139c2c08e070452094612187ea817b073c6d482af09ea139c05e8dcb0202160470382290ff1040627a84e710cd02f60e78da903a236dc27a84ef04c2168417d860f1c22083466c802f017a094407b8287131a088c69c840b020219bc6f88feb0766379a128c1cf1b52141402d802f017a094404340bd86be0dc46f383b31be100d601a80bd1e011e164198b891a6a093c695477d891231e207ec2cd05ce126c611830301fa28ea3bcc59f04d11dde43f85cd0f6d0ee623683b908591da61748c6c8def0cfc37b475d905e0bac402475b84e60a143ad885d0fb21dc433d8bf28eb71ddc42c467b87ae21fa26ec5bf0b72137233acb910c2d197e2da877c8cbb0b343328e63053e1abc13983028b9322143a745a58b963d4a292c5dd103113de167876f0bfd1326066861a880715c45314333894e161216fc0130042032c3d4876b16ba1fa2121c1d10026006c01181cf0042132419980cb02a20b7c2f785e90be6090c10a80990696100c6b18d5d1a9e3594685850f0a4a408a201c40304f61d6c3b481410eb90b7e011801302a2073c6d48dcb1ace197468f42439b8e1324011801302a2354c12183f708062f4c0e78d9f17a22f543bc850f052a023c3d386750e5e170c46285a505be370c1158e8d044a0914170865e89930744009801b0046073c2e483330da6372c6d58dc71b3e17a42f9850f1b9208546e08099069619ec384870709ee39c46dc8f5b190a35fc0348dba8667132406688230fea1de441f877705120ccc3c2880f0efe2d845e887268eff0b8c172877f0666200a264c7f909921b3c17180bf0efd0a9e3ce82a712fd1afe144897e8b93139c27c85c907ee004c0e780210bde17c43d980cf0d7d1ece0e881cf042a139c00980970f660474088832f1b6e380c6e58ddb1be21aec69c47b389ce13e42e483f7039e1afe7ca840f1b52347c7018dcb1bfa376c11386be8f4711fc30247959766) (ReplayFast.packedGroup 6 0x3b040ed840b1d46024437a80151b9214b40e4807f06121b5c2ba83a30a1a37bc1f4828b0b4e0484325810f1229014e0158ffd1bb100d60378052805f00ac6ec831d073a0e7c70281f11a3900b66da8e09108a40aa015c02b19ae00b4700802f040636d2017c02d1c0200ac66b82110416372400a8da6805b01546d3802b19ae00d41c28def1bf60d2c0178de50a5600b402c87071e0610341828d891a6e01ac6da81d103fa1b146e486c11a39016602a8da70a0a00d41a5802f1e8e379202ac02d00b200d41a5802f1bca14ac6fd80551b12139420640558056335c02a81f71b6901560158cd7006a00b409780551c1a1404036834b005e01a46f24055881e3af2017c02b19ae03141bd80351c0100ae0158e01005e014e1048da6805f00bc016802b1c02145402783c1065e37941c18def00a636d429c8107012a34da029c02b04023802015c02d006a0d2c0158db500fa379429580dd1c1a37ec02a8da7027e1c140be87071b123c0c03c80531dad015601581f51b6900ae043805b006a0d2c03f802d0056369c02a808906ee37ec6f280dd04923832044cdef00d61712015c035069608146e4802b1a3a073c01681f11c0a13fc01a834b040a372469f8d370d8a362438087071e0614b46fd84b1081a044a043c52d006a0d2c044802c80fb01f404340898c6e03743878fe31c19021e067803506ee37bc0438dfb0a960d2c13981d903a200b4027817d1b1204bc851802703e63ad40768578810f00d41bb8def1bf6152c1a5802d03f637240ec817d1b12428c1df81f320b639a202cc0dd1c1901460fb8da6806b00b473a8e0d0a0200d46d381cf20760fdc102820703ea37ec6e48cd71b6a0dcc02d8ef50e521c1c386870f1c1239c475c86371f3a00ac69b8d1d07861b14258841f089500d60288db503fe335c01781fb1b9200d40168bf717f237ec0438d8900b205f4347850b08c5021e0e8804f025e428c03c8175004e12bc311839b0811014601a802d1cea38342808bf50a5a00546e4820d19ae00bc02d8dfb1dea07b438487070e1e3b0473886370816076c0f5808905220a4c175821702fa3fe201ac0511b6a00546e4820d006901460ff8035823a335a016c02d1b92014407f8e01005a37240438dfb006a335c1b98d650a0a042c7de8db4821700b4067c1fb1b91021e296807583f636d2028c2051b4d00d601a802d805a01d4019c2071b4d00b60198d3701fe38046b28cd7005a04440288de5023a0ed466b8db500b638046f7810b010e18cc738854d0139014666b81111b6a03fc7008d65005a0d7c02887991bdd014607f8e0106be01446b2802d01fe38045988dfa80a303fc70080331a6e01d46d38d65005a04446da80511c12148427f80ce80a314b402d8051049e1ca428f84ff1a3a381411c8114822301d40fa8da680eb00cc69b80ff1c02359401c80150a0a36d40888cd70276381428c80750e123b04824840b1a3a088c02581151d3237bc0458e0880eb335c700811900ea379208cccd71c0204641e181f88277335c00a8db51c0200e43888ec10e1201d46f281191ffe149c82d8e0882330dc41da8dee80eb0d7c03a41119c0204447608709027604640a58de48233381470083c3023104ee28285190fda37bc35e84611bc90446824840b20023472019c0ff1c0200cc6d38505022204ec66b837b070a37946f783051ee21af209dc111069600cc6d380ff1c02359401c833b027618d431b8e051d821c3c28c840b04463a640fccfa71c1104460198da7002a36d40888e0503fe04ec66b414b8a0a209209dc0ff1c0200cc6d38d6500721c4433b8637067604761b98dfa822300cc6d380151b6a03fc7008d65007204441298e090a8a091c28c832f001a3ad2088c4231a3a1aac0888e051bca1c4411486731d821a54384827d020637bc1d981198eb23822088c52b0a0a1aac70290090e2100ce07f8e011aca14840888033005a347466b81f71b6a3e7434086cd023237941828def070a3e4a088c11119ae07dc0888cd701fe38046da8f9d0d021b3408c8de5060a37bc1c28ec282331484230411181fe38046b285f91d860d2c08881139bca0ddc0ec8dee82233b0c1a590650c663c0c02b8fb4820f0d6416140ff9bf601bc6d3810701fe3792083c051078103fe0378da70416335c0fc8db51aca05fc016805b06ba3dfa037c06f040236d2067cfa11c090286096864c812b01ac700806f802a083c6e4406b819e34740378cd7012a01ac00a8dc90226012c29685050aa61c1c7f5860f1bc901be0678d1d002a372408980a10c4a3814296850517ea016c01783710e0201bc38487070e1e3b0473886370816076c7dc8089045a089414482eb055a1a8473c817d1bf5033e06b801517ea033c66b805b06e2041c3b2825c819f005401ac20d1b91005635a8de501fe335c00a8dd9018a380401a8d370786382412780cf01ee04440a58d1c819f00546ec80ff19ae1ad46f2809b808a197204ac36d1bf500d607f8cd70d6a379400a8dd9018a380401a8def06f609347ce8423020619fc68e86950d5609f41148e04806b03fc66b86b51bca00546ec80c51c0214b42828035072a34da00ac015012a37ba00ac0151a6e1ad46f2809d002a34dc07f8cd70a66026c3368d1d2006084c700409d8786382204dc3611bf5025600a8d37006b1ad41da8de4802b))))) (q (q (q (ReplayFast.packedGroup 6 0x2c8c08688710f7207443b9909100f301e445587db094206f203cc17509520724246810d0b0a0f441f08773024221c43dc81c31026426c3fd858905ba1e6c79381ab088201e405d816d112d05d625481c9021a16140e9887102ea1e6a0e4c10d039221c2044c2dd060e03040d580c90111074e1f087728393074c08681c9091e1e6c0ba8f590ee505d607b83090616020c6678dd102ea377a0e9c889021a21c4223879a83a30f5409041c983921ee20e7c32d0656003463341c98f36043c44441bd831a0c3c186848708b231120bac0450d4505461668faf0c8504361ee810c829704ec0e0413f82c609a209dc48f05ba0c1c04881aa821f0c24187848502862e9c5d1410d821e04344448c3910510436246810d1e4a1f6a098c2e9059e195432f8794824b12a424784cc82430c24186871d09122eba086c10d0f7d047608580d70372191433585cb0eaa2f241ee8119867e1a445bf410d8f36186408e84a1093e04343de886505ce04643c8888e823b1e6c30c810f031a0c3c186848b05b61a9c35286570d5e1cfc3328b95174217fc09c85b5023a058486d8851193e215208ecbef036e0b9c432411985b61e5418085b50d6219245ca8139193e225a08ac5dd1ea5044e13c85cc82233bb43fd410f9932123c3dc410b867e2c5a083c4af210903d6731874d01e903fe3218b751cf10376014849103220cfc06e40ed805212ac248819107d610b47a980dd868e001479683990736004a069c30d061e1a9202cc4450c7e075c3a484510daa16ea018c0590061033e0c8813108ed033613c8ee8819711f43ee40c595de1b3c56640bb804605440ab80c10f61028616e81ac813b0274050892b029225e2050c141028e271a04ec9ab12b6050c5454015852a2d7c0ed40138026005204ac0130965024600986c48117004c2cc408980262c9a00ec0130039021e00988b280ff004c11a407d8026165203cc0130acd01d6009855080df004c294406b802606f2034c0130a35015600980ec80a7004c2844051802613ea01fc01308e5009e00984688047004c013402187fa00e4050401b8bba185a009c013003621cc121885c80271edc42e8013059a006c0e7802106061ac414f801b0485008600d80230446090a009c03f0036004c171877f05be214c3b540138036014c00980210fd61eac41782ed05de1f24431802500a21b4c0658b5c80a720843ae4051803613d42738013039e008401287610da6032c2c0822b1a2100fe42e801b0f6e088c0e78023053e1ac4151403189da344a00dc03f00620a0c42e801b102100fe01882850062014c02a8051007e217202ad0a50c3500fe018806900aa15fc139806b007e2262035c6190991014e018805300d3038c066805b8e9e186a029c031050a00c402d80cd0c360144029405b806209cc25b861b00a221fc42e80550f6e1a6c3fc405181ca014202cc31709da2dc202ac2e505ce1f02029c4f509de139c27c88590fee21f4407828d0f6901460e881d305f209c2024ce5b02be2c2a023c15f055500fe23f88ae807b0f5c3b44035893609b2018c031059e2172018c031019a2282018c85d0ee209cc01a84b7007a22a401f8bf31dd61f6444a82fb038609bc14380310eed00fe33d8770807b11fc33d8768806b0b8c420403382ba2e7a018c2dd0c36165c3ad402f88fe2262016c1df174900562ca8014805734e41d38d1e80530fac25583451b89005624884731ccd000601a8e010056376400083671bf5000601a802d005600041c9800119ae00ac6ec80351c02140c00a86330c6e3c0c38783a900a900560008cd7005a00d4700802b1bb200541da833f068237ec69b80570d86385c6b2817d1dae362200ac02b1bb2000466b803500d23802000c0351c0200ac6ec80291b6a37ec342802d000237bc1bf8de500523fb46da4001800238141068dc9005236d400a8da7006a3804296802b1bb2049435d8d1d1a6e08e47b14001806a38040148db50a5a08346e4802d0056376428185531a7e1c243838d371d463fac6f2837f1bde1b5c0008729013900a61068dc9005a00d4700802b1bb200bc2958de506fe37bc0148e05073a034c0284029806a38040178dfb0a4e38240158dd90ad2155c3848ea31d8207dc6d3803d005210d411185871c1900be0158dd9006a380401885030aa600cc6f781251a3a1c247518ec1005a37ec01d8d65005e369c0148223007e3fec04b8c5e806700ac6ec80351c02140c3848ea3063e0fdc3838f03005a0dfc6fd8de5007610346b28d89017604bc75e8da6806300ac6ec803d00a100b601a8e010aae01ac6f2802b1bb200cc66b8031006a380428187090e1e3a8c31b80591a3a00b46f786d70c3a381469b83c31c12149c0238dc90a8e022c6da40478056376401a8e010a06014c02482371c2e369c02386411ac900b60198cd70e0e39c40358de500b6372402983b5076607ec016405b8e1e18dc0358de50056016c6ec4059806a38040158dd90066335c3848ea30e1e18dc0358de51ece3edc02c8dee80d700ac6ec803319ae00d43498e0080d31a4c6f240558aaa01546f2405b8066335c018833b00b30ed469b4055806a3804293879680a7016c03a4033806607fc6da4033806600d470080550e12014a02ac02b1bb200f401a8e011d82102c111805509c2381202ac0351c0200ac6ec8503007a) (q (ReplayFast.packedGroup 6 0x8ee37c86b9110627d20f9c23b056627c415982c3057e27cc12387dd0dda1d3444386f90d721bbc3a083d70e6a106c2978a630f4627e42b985b703e50afe16187dd0df21ae43d289ea85670b0c17484990592220c35b81010daa111415f423b858624dc49a87dd0dde1d0431f8932846f280c026c309046e0a8c0268a9b152e258453e84450e15013615182dd0566087402a80c9034e013411d42b3990e1e74581423786120a8c16e841b046e03240d3804d0566070c01e42b385ba088c0ef821d047709fc11d42378612015411b80550546106c01ec47f061a0acc525803d151d0ace1748499088a16ec38f8c8b0dde1be429787410d721e941598a48861b257401e894a86170b3c3b442b3859e17fc30089f90b7a16dc2b9880104a508de151822303bf0b24174849908fe077c18688771566298427b81a9043e16fc2dc823683bf0b24174849905660c2c0ef8964861b0ba43ee86f90d72220a185c44502010c261848a8680ab12bc17b8e69038205ac02a430985460b7a182c499019612ec567844512d90b7e4ba80a90d7e2b5a161c47b08fa283215fc0cb14190aee4a184bc807b0b3c13c803c856718fc37087dc855b0cfc1c742a385ba1244050807703550a7e24d86310c8d006600c800d02ad008e06480228527070c50d406f8bb201ba148c147030507ce0f98590845b0ba411642378b1e16341218f90835b06b411b428d88fe29c425e428b8bce157c141c08b0c2d09f65d68b9a80930b9c0244047808e2622138c52f0b4608e2124c5650a5e168c2bb82398b221c8411c422785d20b8c55f40fd8b861cbc113404795b6092404a804702ee0b3c58380fd143109a617482e7143509762d182538bae1ba411342498386011a044c48f0111090e38c82388407080c198407980f213720f2c07903c9002e03c800a847301e4354423780f21b9a11ac0790e61089e03c86e4835b01e4314404795b6248404a804715ee232c5204047808e248457b810714d5011e49081ad059e286453582f101b609e402382d0835b248411389d5091e0b740d680ad19322bdc5358b0715da09e431742278c32275417d85f70952123c092829b075e1d3a018c031062d067605983d5088e0672108c17d1b15078e82686231dc5074e2458642812b025458241098e82298c2fe844f03c50256490821115b6025449088cb15ed025656d82270212025407982f7059e11fc11a8a41160e08740e98734846b243c5204095859e248423f809514d62c1c13c8768845b0b94536409585f629ac52082e505ba2a743ce809484570bac73c4227844e2622114c2b30df1089e08481c314d624844ea8adb08fe0b9413c8151153908963248a9d01d6275204ac09515f908461eb8af682132c1450c849b15b60b9c1678989102a2af207ec973157900d6167803481f70f1407e80fb02122d6a107c6650cce18ec35085ac84171fc4778420380220fd20e9c7690b161f3a0bbc61902ed043e13a8eee811b01e425082f505920c0c357874d0c12181c2978689005e16e42df86fc80f3080c455807910be27e442140798f3601e40e986b70daa11ac44b84d909b6074c03c86b70daa11ac10184d7021e0fdc35886490902190c3a08e770b861cb404685d50bba0002087c6b10c9201e416d810f10a22e843c3410f9112043c3cd42098a2a022a102c51d0655080e0e9849900f21204187830d1cbe1bbc25e83d103163fcc3a882030f0e11ac2248855109220c417781188407074c03c830f061a397c358887a838b177c2ed8026821f074c03c8445021d06961f5891282270b9c63c410785ca044a03bc1a5029e06fc048805300ee041a069c4af00a2071203cc07901a6228a0d4c73914c5044633a815881a7034c3dc40f181da03747aa8b3481a704440d480d30f36111444440d381a61e6c224843f01e2225c25a80a50bba0fac100c1c9085903c643a80a51139034e23f830f061a034c3ef8865105a063424d82e70d4e03c2069c20108fe0c3c1868205031a126c35380d30d5e199410187930e6e1e02102c77b087e1f52101c43f188a2152100c5dd01d906a608881a9112e10fc3cd41df8b8213da0d4c1110f3611240d484451072077c42841198c0e18242e5858b0231077e222844910d6126423f830f06160c344fc86af0d4e0cfc5ed41a9893211fc187830d0352063417a86a50ea2077a0d4c1a905de0ba43e580a5106907ee1448602835312640d486af0e9a077e0f586068353077c052881b11062122052c4af07d612440c881fb1cce06ac20981a90b8e0abc15a83250c4e0704052805083f712bc1f5814d029e06fc375805100460d0c08341bf895e0fac2488191037e39a4338805105763eaa0efc7c511061f2a088c11103be074a0fcc2dd2105077e23f8499061e0c340ef41f38e46175a0f5c5cb01d906f61718100822322ac42f80790222228c0f581bd0fb504464408079114607ac1eb84bf0dde1be43a086b90f4a1f6c409890f022107c6776827510d107ae24d81ea83db0b740d341eb831a0c34187847f1fe5077e5f18ff283b700fc7ca406b8272053c0a6818302ba01aa0ecc3bd1f0601a20ebc61b0265074e03c88a283a30d1c04c407980f2217a0e4c74f078630ba0dec5170ee505d63a08649172a197c73b413189463db2090c00508ed01e603c8880821b122c098407980f2) (ReplayFast.packedGroup 6 0x257c61c892e85ff137c2b642d9888a2baa15fcb931bf210046e842998f76377a131c5371169096e2b78716848735cc67881791b2508262b585a084030fac15f41fb88de166c16241d190de074459a41ed87ae29920cbcea50bce14fc0cb843283570a240a08298832b0dcc1b38cde82d305ac0ea408d811a380a09ac4bf0dde19244e18ad70a9e25d2081c2e305ca23aa07dc2e905c627f207cc27905fd02ee24080fa811b0d446f3407b89322f32039d03b047d019e13c8a6880c70f5c14f404d9bba37ac1a8835f1b9e0114666401f808a3d9200bc01707d6106c00f802306960cfc7a98dfd1bce013419c8dad1e0e018c6db85311a72416c705404d8d9a1c3c2f585e51c061c147074023896e019a00fc01707d612dc00f81150c35007e25b84ab002e01340118073003d013622b861a803f12dc0268caf07d612ac0ae861b1eae42c4216847f003e0c7c24d84bd0dda398c0db84c10175007e03d84b707c63d7c131816f0132007c608407387d6186c2ee820080cf32bc5d4405d80ba019c1a8835280cf37841b58cca80bb37346e9835f199100f60ca8bc0807736ec19b8dc0802f008c25b815500ba005c07c402b9272111450a4017804612dc0d5833f00ba186c6f381551ace37f41a582230836005c6c5812d02f6019c19c86cb0c9e05a424d8103011a090a00bc023096e124c0d5833f00ba186c6f38bfd17fe37f425583f10696106c00b802b02de0fcc21684770732071401384fd066e380a015c023096e124c0d5833f00ba186c6f38bfd17fe05546b3834b0956106c0e1803d005638442a484291b6e11dc6d6839907361b1c0e280511d4613f4193803b1bb500ae29a8f070d8e1b2c75186e9026a175200bc01700e601b4015403d8446106c0e1803d03bf2b5c2228974826b13542d1803b1c1e16bc6ed40f981a2186c6b3405d83560cfc1a5802302aa12dc25582230bba42c43818f530d220fc409a81b50e9e1bdc16c816f07a2164c045806d004e13f40ef80f9208e03446a78d5700ba32c20dac2630c2e01a41db859301160c9c013838a81f3272c2ee87031ea604d40ae833f09560fc434890b102aa12dc3a782d902de164c045801700da009c0f681df208e14740da89f503f63d2c07c8d30836b06d424a80db14a107ee4fa8f4b02fe24e2068c0d1118e22ec0a088fa83db07b469341ab804606aa07cc0f91a2d07b665880f91a1506ae25b8155195e0f8c6ac809d1bd212dc224844281bf17dc10e825a81930cfc5bf838d04120e4205dc2f111d9013625b83e3195e37a2011c04d0046115c2ee84ad07d610b403d84910b120b74064814d0175032616e81aa804701342ee84ad096e07ec186830507c632bc011807b03da032482680991ab237a466680df1b9d07b602681fb061a0c140f6402385ba10b40d383f31ec201cc0114305896e0c1403d81c91d650c162ee84ad085a0c1404883e31ec10c362ee831683f701342ee84ad08660c34218834707e60c3a0f9c27912a902961eb8ad2809b013405281f3121a246c48b82cf07a622fc22484bf0df21ae45b0890283e70294026847f03e60c6c0fd831d01e20c7e469844911610c7616782e9114907ee23f81fa86370a8c026847f03e602940fdc2cf05d2126445c810083e71264052804d08fe241448383d3097a1bbc3a0831b03e603c446841f3809a126423f8907014a24141e984bd0dde1d04151831a814b01340f981fb121a22fc16780a518ee236417382b102be240a0fdc1f30b12124402682dd063a3c9c0d580bb068612641f584ab01e2234446788cd05d207ea18ec0a503e701340f9831d117e111448f431d862e01340f988b705d2126416785cb169e181a0f9c4b703e50c6e484863f11f10c5e15f8f52861f008c050430d88ba405a182c45d01410306060830486130f641eb8ae6804f156c2ae802680b3051c02c430581920142129c21d04fe094a0efc691071e268a01ec1df00790b0e1dd843684a70b745b940cd8592033206ec2c916c1032e1f580dd1669008e0608022809b01340658253060a263c23f849b01da0b0c2e584bd07ae2a5c1058ab8860b01340658253093611fc4c782370b7612f41eb8af485870b9c24d86ed0df2398c35c8ef1110629f2081c47f13062584081898684a7126c4bb8ad507ae11f425e86ed1cc63bc455740cb809a032c078c3eb01e1032e026825304460afc25582f5093602342f686af0dda220c06585bb151d0afe16e845d07e602840d580c902ad023623f831305660f5c046895c856711fc1594253809a094c23f82bf0cd61d540f58558857f1ff406b82bf07a20f641eb810b158d0afe24d84bd034a1bb2129c04d18a20c143768e630e9a2fbc2ac85cb057d090e62883050dda1d34854858b0ab214bc2e58e6317de05743fe80d70de61b4437787410836090c12942bf82ba12dc21981f3067e25aa15dc07114f1094e541895915023f0419f833514fe0c6c1ba424385aa18fc2ff860112de2b3c42685070b7215cc0af825282070f5c15d408d85ea090c0818689011a170443b42438ffa1914332866b0e821d543d18a630c7e42a42d185bf0aca3e4443b852f04850ace24d8247897a08de37c86b9188907ce30d8dfc809b08dc0268a2103e60fac17484991272091c4f8847f059e220c35781010e9a112444385a5140d091e174847d0fba))) (q (q (ReplayFast.packedGroup 6 0x294062823b00b200bc184847f04122bec0658449088a281c0788ae28197106c23a8c8b057a1bbc37c852f0e821ae4448860514c627e428385a30aca175c39983cd046a3e4413a880a805f016405280c50476082401d802f07a20c24065849902321d543ab86d50d7216ec441824101e227c2120cc451419032e50982cf0936205455c4059807603141848263000a004c23f833900b1004e0c8849101960c54193816d0736004a02cc02f018a00ec11d826300b20294104833508e9016612080e30186016211dc02f07a202940628309049e032411d43398892313211dc47f142208ec19c844915c90ce624d833083730c0410f86b10b16116c12c403b814a031401d823b061211fc4e78611152900ee184847f014a031401d874f04c62bec0dc8ae484c700bc01d874f07a2098a184c0c5130109061848c4a833f12040cf41b588da090202dc1b501ee016a18ac191143d06ae16981aa856710f43c540fb85ce03ea158c017008d00de07b803684bb0bbc301425985b61042123c4ab17c1091617382b08483117c18a41b988922adc4e782cd0c5900ee06280a501c6005c14381b90076372a11dc2e505ce27a20dcc05b11c9031601780a5037203141e9897d048a28241e9849b059e205455840c5837211f401783d3014a12dc4be8caf14be0b94558851715e2031416782df074218b451c877d088a27244ed8aea837300bc05283d10476032412383d104c6035c120849b0372398c33586af0eaa220c08c8aa48483288424c8119059e2d3a11dc3d707a209042ee823b01c61bda120c3d707a2098c071801711ea23a41208925021e126411086ae848f0b9417482e713d9091617282e713d5090617282e911ed08ee00b88f505be23a205fc2e3017d08863a6811884130b941748a6683bf2cf435840a595a600bc05283d31599029601783d1014a032425b861b1bfa06b650181df21722b82064c4ab067e0fc42ee81150e061a441f98b8301910296017824f014904d60a08c9c81eb1fcc64580d7067102960528ad3095e0f441e98acd1216038c19f820916960f1c2a083b8805f00bc20d825901ea088423f8135035a126c17384bd0dda1bbc37c8e630e821ae4778888304761cd403d852f0ffe292453186050ae615dc12e423b88fe126c25e86ed1cc63bc452941ad88fe27b41748499097a1be435c888313cd04d64ab89310932091a05bc6f90d7221ea057ce770b4609143f080b7015e15cc2bb81ac81eb11fc09a82e5005e0acc24c84bd0dda08ec07a82408477126411d84bc856704d412c802f05ca288424d84bd0df21ae44418aa4853f0b3486d413584b200bc09a848108fa31444ff8ad501e226fa09ac377005e096450284bd0dda04d407a829f096e2b4c30d890b051a0acc519437784b22b82159c2851b95096612c82b304410cd637c86b911062a5212cc02f13d60884017825885bf0b941bb425992720b9411d84bf0892111450485251429088609a847f093612f43768e6312ea3bc45564135805e280a081c3df169502ae4c9864313dd00be09a80ab005e0964110810311ee12641c0402f826a0b940558017044219e4188802e84b302ac01d86da815704d4055847f0a2e29cc528849904b227e2055c1350a2e0b7c23f80e3096e186c19a87350156090219acac513f21adc36a84bf089211145788b0307be00a410442df8a2e11fc09a82cf05ca263c24c875e826b04d452b416f851a3bb42bd84530e8d04d609a8017049e05bc24c82df051a088448342df826a005c11088e084b725b41468940826b145c09a84b70c3628cc56984e10af6381a09ac51701c611fc09a89db05be2a1a09acaad05d612dc30d813507d60cd4570828504b504d60ef813482df05bc4864381802e088446d88f10596215a1bfc275128d0de61658b6086ef09d42bd802e86eb27e41684341859a2d8207ec5a301f90c2e0a18a8284ef2614527895e80a301440e041f1859e07c2131c2090bbe1bda127c6db0a2e00ea061c491095e06fc0618670848311fc1854221802e00ec12081b50441090600b803b00b608820daca5704ee28ca0b7ca59146a426c56a405b8cf209ec512404d8786006c30d403b89560d0402683f10696090400b841b096e186c2ee81150e060fcc0da874f08ca05bc5c185930116300401384fd15b2203401d404d8682090402d8017096e0f8c657824f04c6005c27084b70c3603a47bd80510956106c02683f10515016e02d8341048212ac00b84b707c632bc1278f6118122fa4217405b896e016a1a9c5e908650d0e2f4869086830d041da833f0482005c25b8caf0c36093c0e48263961e098a1a0c33f096e0f8c1208347067e005c657824f18122df44614331859e0402127c4e1101a0c4471440138052004a026cdeb1bda3774026824e8483005c14341fb83f60c92001c0030662090219dc44512390cd62558ea5066a2cd219cc58b16950cd67528c42864f17ec2ce4209867e3fc4104431b8e4a0c9a104c33f09562d2c18d8f610411093e27f833680cb4124293824f00c900de0018037066315c458e431787d60c5c7a943279b7e36c46ef86831bed0c962fb8662863f0fac192831f01310c96022804108250c7e03680712109016602c8af486370cfc7e54059952e01644c143178bc61052187c4ab038205ac034430d925e11144e94305930a) (ReplayFast.packedGroup 6 0x16240ec815902ba124452b80a9150e0bac14485cf05aa0a740c2818300d617fc3008081027a06bc2df8573013e079208cc47d087e0f5c24b84b90dda1a7452b8a87021602a206bc0f70562125c21f847d07ae035c25c40ab81562a1a085c1630455040e00b801301ee00bc501843f02c203ee0b98d8281eb11f407a4017802e11f40098adb01eb125c21f84bb0dde1d047768a3281c3190c00487e0802f00a423e801301c20b7456d8497087e12ec3788653002e23fc47c816319460a44468890905f612d4043401781d6424c00b40eb818e0b747bd89db08ce098a070c47d15b6125c21f84bb01af1bbc32480d6802f11f4501801714ad035e54380eb138501664cb864313e900a60148059002603dc02383d7067a1be435c80d7016b06641ba405981ae02d4014847d002601640708497087e12ec37686f91cc61ae462780f5038627941bc89fc81eb321c08540e194860b2c07a8227157e0c043578e6308e20a4a02cc10305c20b8c64380fb1206087414080e1018e099c02c81ac820711f4081810b892e10fc198410392422a7c4ed82a715fd03d616f8a6c81af02d4014801308fa035c24b843f09761bbc32480f505c60c244de40f589761be435c888302020b344d840d7844e2a7c30889d681971e3c44340b5805202d400980f70196011a05ac029002602d4065c43f08fa0c7205ac2e908fa248405a8a9d03521e7c2bd8afd13b6290205ac9d50fc62a7204fc0ad072e086406c809e81570acc56b407b8ba21b7a017c013008d00a65708029087e125c23e84bb0dda1d3429d8aac8053004c56d402393aa3124520401785e218e2009c01300462602009c02f2162008c05a80d7059e004c23f801709322bea00bc101088a2bca009c02300f602d40658017015613840c8849101da00a419380130bd6071403e81e90a46001206bc2e905c62ae2065c02f2162008c03d80b5005e1084055c0cb059e0c043578e6301562842065c2e905ce284a055c49b015502de17182e713ed02c623f8ca3154d01ee05a80b7004602c400b807b005e032c0e189948197126c1738815136902c601180b7016a00bc06b81c30902005c46a89e101620b8c4fb40b78046273c0178023016e42c457d40b7816a032c01780e10046126424082cd016e12f41e885bb05d206e457940cb816a00bc01180cb01ea42c44e840f581ae42c450940d7859a120424d82e7033e0402065c023139e02d42408023016e11d40cf8a10816b008c56940a58c862a0203dc2cb059a267203aca7701d626d2019c9950c8627c2011c02f038600cc011893880bf00a403e405983ee048a019c023006600ec0524033804600cc02f807b00b200ca02fc02f07a60c544be4059a12600ba019c02308fa00cc01d801700b100ce011898f004601d4019894712ea0b2c4304033804601d43768e630ffa035c017874d2152162c140826b0ab22fbc02f803303ea06b2057ca6312e9029600b807b893611f425e86ef0e8203c203ac49b08fa00bc25e83d107a625f4072810a80b3126c25e823704b500ce3768e6317de1bbc3a086490a5e08dc494878312c60594057402b87ae0a32011c023216200ba011c02b004600cc1eb88d68067008c01580170066279405a88d8806700ac00b847d093212f437787410475008e015847d00460f441eb8925195e0bd485c833b01e9008e24d802b002e11f425e86ed0dde398c3a080231dda126c7788a308047126c23e84bd0dda00ac25b861b0066008a015c059005e02940658119216211f407284ab005601d41e883d3141202a45108103067e12642c58f6104ba0a9410f40758bb6172c25f807b088a082450b8103067e0f7c03a85eb06460e2a08cc0cb014a016401790b10dda1d3407d816f07a20f4c5048a21093204620b7c6ef0e82088437c86b90dde1d04127849902dd088623e82dd018e0a042018e8a835b0874128416f93f20a344ef402b81da090401540cb9406029602c847d005e126c06584bb097a0f440548ef102be0bb433386a1035a205415282a10b960292065c49b00b21bb473180ab9de202a2052c0e501da1bdc0654059805e02ac0b78a03014a42c4120847d097612f422483d11442016450482e9044105be23e849b06720b9c14f84bb097a11240cf83d1216205ba14fc6f90d720a7c1864339893611f419c84bb035b112485881ac8673270c37786490b6628ca19aceed133502ae0178335015642c450180e5144212644cb82cd01f611f401584bd14420f440dc40ab805e42c419a80ab0df21ae451080b713f22642055c6ef066a11f40554335805e42c424d847d066a12ec25e844907a206b4173819f02df05bc4ee41ad835a2b3219ac281066902ae32480aa866b126c37686ef0df2398c35c8ef1066a03ec441829f134d0cd610e8aaf136629541578c16833f0b340cf90da862b167c081430d85ce220c4d7410381ca040a015c47d005612ea09ac15f05da04d2184c64314f90b6646f88dd0d7e239a15ec3d711e90886110865682df272407a90b9061902d605a847d02dd098e79881a6849f3bb44f242418932288211dceed13c508d652680eb134900ce19f8032841324ec2248a0a81e33bb44a340cb896e110c22482d880671d3473184ab15922fbc2ac846d0065031646485b311d10296377864900b3278c2d9899680770f5c45e402f8076)) (q (ReplayFast.packedGroup 6 0xbc53940298052018c4c0402f82b200a401a81c3005d00d6017851712ea02a401a88bd03e608a401d82b1019100ee2408497007612f201ac0a9125d00be00c802f092e11fc054803511ae265c0f48a10806b00d47b985cb12ea02a406e80bb016d037624b82c903aa240201ac975015224e445e8035035902a600c802901520654077894711962602054c195056200a423f8497007612f437c86b901ba02a2077c0291179039e48e827b147d0326497894712aa25a4169818b2182085c10d40b785a2265c55589ae80b7016c18580b18282051c4e0408187ce02c200bc939002e284200cc02912ea056400c849b059206c40ea802912d100660148939038600a44ba8517005207dc05b8019036212dc30d802903420b2424b895505ca03246e58ee70102061200cc0b713b6006205bc029127200a4073895f005225d405b80291302060c01481c4816f243c014892f1116162c0de80b701de1cd44c740e7805207dc0148975037a004c014892f131200a424b80e7130203be4b481df01b9039e0148955097a0b940fa40b787fe260a00cc01303f2006476b83c88103276c0ca82730052020405b80ef03e225244a080e7127d03be4c1896d01ce259205bc029016e255a065c1c3127102de0148951002600a44a7893d016e032a040c0130052254c4b88945010208b410b857b04ea03ba0fbc165126507d6169874480f7127403d41ed8906427a01dc03b00a5008e2418022837b00a40de41a188fe014a09bc137034100e625582c2802b00e400a41e987ae3a845cd406388fa018a0edc6570e7e0b1a073c2c901cd076629d8e5d01b907560b38244838b31244a341b1802606c20dec48108fa24b20dcc3591c8d06ce27184df0bc106c6014898881af0af406b41ad8176249a0d2ca2d1dda2a520d0c5b103a905960b28a86833f162c00d4195805225d20c2c43f087226120b2c1850a2e05920c2c09f12bd060e014892e82df17441324165805222f44aa896903e60bac0178eeb007700ec4c041598052257a0a8c18d02be083c0d9824d04961a7a0a5c2e709e5052624581508207048c081413581aa179c30b412382460654035412386c20db41b78ce2823337d4669817f1abd04366ad8d4702fa32c2084ccf3184e0d6c6744103977233c2080c17f198903d6244861081e310f45dd40d38736034a077c2cf02121d9a073c2e9154503861ee833f00ab13447a7403f87d61234254862103ba039c02a803f16a2076a06fc61901a903261bf897480a312bc02840b7929a17444a940b18b821012057c2e505121c9c08740ab9b7e37041b38db880d738d4726836919e5016e494896f02922562029c98b1302014c4ba805b00d6145c49c406b80d625a4167876f00b6421c4978487015e18142da80ab01ba257a055c6190362121c16786af0d62398c3248b3d0e6e06844c483a302ea17741f08e390bea032430a406b928e13842bd806a80b7016c4c0408785ba021a019c61901aa1f342478032814b18642ee88ad03c102860c882dd01bd016e45e89691196251c25380a112720bec0528955020e016c49740a585c6232c4a38089055224ba050c2e3059e18640bb89550f4a036c13686af093e398c4c481b30bba07840ae88ac812b186415b406b8c32381a02dc14b1e91014e4c7805b130225d44c582cf091e02a404a88bd1196251c16e806b12720224050895503e603e4357874d0a76011c0608fd704ee03bc029406b92ea0b3c5a0806b12be037431f86af034a261204ac2cf210e2d04078407582ba04c202dc98f12ea262c497896905d2016c4c48c370a7501ae5bb898880b725d4497810d060900ce25a82fb0bee1d3c1de829a8053004c03a8029008e10fc24b809f002e00cc02d8a77150211fc16781bc80b7011c55b816300b6037435b86d50149016e023843f092e11fc070890705aa016c24886ed0dde1bc436e87410ca617fc62b81830b6a2b1c09c8417082a0c8c1f283ed084a172c14140298052005c03a809f002612dc04a847f00b61bbc37c86490d7201ac3a780f3015501d60198517013d005628780148067004c00b8033087e03d403a80b7016103d653b883d13e102c621f8497059211fc0804075816227fa019cab5141e2a4416a815f093609145684029802e004c23f8029087e016c37786490066328c03a4029956a27345078029152103865688a8105662b3a06bc1ed11e102ae54a888305ca2992052c47f00b5027e00b8afb08fe004c00b8af700b61bb43a6853b156d02060098af680f714ec0b1807a80d702944df4029893604d2011c5c11401005e014847d002601ac00b86b70daa016c28b8046802f005c05a802280d7008c0cc801708fa004c0358497087e12ec37c86b906e901ae05a86af1432398c2388abc80b7125c51b405980b62032011c059002e11f400982cf004601ac24b843f09761bbc37c87410d722d8419a406b859e267c776874b0d722d844db402380b211f4009802308d61bbc324874101c10166014801700d611f424b843f09761bbc37c86b913f21bb47318c4f0c920164487823505ca2cda035c0130052005c0239093044a1ac453582e511062a7200bc013002e03dc02380f50052005c08180d705ba243c23e80f7056210fc1eb849709721bc432986ef0e821bb434e86f9096a0bec0c985f70232172c30b80ab0922) (ReplayFast.packedGroup 6 0x38e00981c3030600640eb81ee8187293413c81ac805f00ac017801901c6004c016816f017e1afc07a80290186060a07cc2cd0cb203e207dc0db06ae33da06dc09501ae0db41aa8cec81af0dc41b781b8812b0424613837306ba391203ecda3002a357201fc2e7007d0126086804902f205fc6c14049999e05ec65d403f859e2c82019c45f1fb100ae569802d01f602bc0248a65007e2bdc06b807d139e004c164802b142200cc57d8753156d0126024803f15ee1e2400940498386284201fc0d7007e2bec024809514c9012607d80af04f2035c03e89cf02ca00fc57d81751422036c0098049156d05d60c883eb091e0c9417d8f89075e3d2201fc16500fa273c06b82e902ea284401f802d14ca2adc164888305121abc0f5825682eb05941f580d709462c6c622416595e6056600982a7005904ce3cf802c80fb05640cc801301ae00b43f18afb00fa04ca0acc01315ee05640b28a11189e199432481d30059056600980d70c3205620b2c01302ca05660ac8afa82cb2bdc009825f156e172c1718163005a122c07f40fb81f62bec00980d7214a273c0acc7e3005903ee06b83e101ae03ec1998af2820705d435840fb81ae186407d86ff139d03ee00980fb1422035c55b815f059a2eec223810315c903ee07d87cd01ad03ee00980d715ee2adc0b1815915e603ec01989cf059e03c207dc01315ee10f455b816301f5056606b81378c32129c838413398722bca06ac02d028e274a057c90b01aa235c01781330d621d04016863f123a04dc4648159124200fc151890111ea016414388e917a202ba0acc90b005e035446b84a902661ac43a0802d0c7e247405a892503b2240209bc1330d6200b432481d3117904ce01780d511ae12a409989250c320bec2e483488267242c1678b9681ab22f401680d512420fec48540d581aa242a092c3eb07e6055a06ac0d5120104760a880a481ab00b40af828905aa00bc4b98b61124a1abc04a84f111e9031613c8a6914a21e844d24073984a01ca05ac61920e101ee51780b513c629040c580c5134221e4519861900f6291a062ca2f016a278c520818b018a195c3a680d50c3214ec52340d5945e062c2549071147e1e8401640c5947a2e540cc8b9b018a035451f8143128d035683f818a816b02d44a380d5005902d65198a41128e0b9c1be8e630d5e02d203ec3eb0946123430c85dd03c209bc22b85a90a860ae41d2856b00f903560c589a101aa268451f87a1145d035624690a1148e1f8c51940cf87ba0472052c15f1a65028609c81ec813f0b5c0d1823280eb05840b189fa805b2a1c53d809f005a123403a8a9d21422a9403dc53b1cba27e2016c075153a2a640168aa507ce257c21e807b14f500b601689f5013e186406a82fb0bee257c03a8a9d087a12a47bd8b8d16de04bc05081cd135d0286254848f024a0eb40674075813e01d40528a87014226bc53d895f05c61e42050c0a100eb027c30c809f005a27d403a89af150e29ec2478f4f095227e43588741034a0c1c10080c1085e0ed47eb4075954a29ec1778a8712be027c1a0879102661ac2016c02d013e01d40b28a9d0c3204da052c68b153101d602988fd005a26bc54381db013e077c54e8a87005a26bc0528aa500ea056454c40a5950e014c47e81df153a0b9c04f8095014a2c6452641df83be1cdc53d41df950e014c47e802d135e076e33286490e3a2a52029d081013d004e00980528337004c0cd41d7802623020eac013113d07160098ae8837b004c58241b780262b2a0d8c013152506b60098a848343004c4c54195802625ea0c5c0131489061600989ac8307004c4ec416f80262b020adc0131519017e02f8e66826f2a945bb8a7a805b00b4552895f150e0b3c4b98a7a8143004c3d68aa0805b004c550848f0c3200b475388fc805b004c5508a8712be29ec0af82cf05ce00b454e8095149a09e406d82aa805b004c0168a9915422a1c4af8619059e0b9c015815b149a172c077402d80262a84543895f059e123c0b78a9d029600ac13d8a4d145a028403782dd026e4344016416f80262a842538619091e131c2fb81910bba115c76485a880eb0bd425081750ea219942ac81b70b9601d20b2c0131542128c4d78a870c322a940ac8a99091a0fac2f681da82b326bc173879112bd04ce0ba8a98823b128408e412399b208446fe401d89523d24375801c820b0b347d78ba282070f74787406f8c3201bc077c2f920ad01be03790aa81bb01c414740d780262be2042c41f010a0002066c01303ad017e193805e8197375c6ff83671bf1032666a8dc7020a346a035c1030246032403583651c7503261b889108177004c51440b7802604ca054c0131611027e0098aa080c7004c50e403b802629ba017c013124500ae13c82e510121d0a014c013160100660098adc802f0fac1d28fbe802700bc04f801900761264009894700562602009c01901ee0ac401d801312d22ddc0654013805e027c4aa802f013e005c00c80a902ca11fc07b8013008e0bcc24c802903b2018c1eb8964805303dc009804712da00a44b14019803222f2054c02f013e00ea031c2e50199005e00c8016807700bc4c7402987ae05ba00bc029002d00d616480f88053126c0c680ef0052293406b847f05aa12f437787410bfe18042df85b9006a0bd41328717039614bc2b28238806b)))) (q (q (ReplayFast.packedGroup 6 0x31542428447003a158400d802c8117111c00e4087908e0062042c0850d2d020e041801c80f3101c1024077848601dc0bd817f197901de6b98d4902fa32ca035c06b07260072018c0310055017603883ab01c60a3a029c01d011a376a028c141028628aa00dc01b0d5a03fa01dc39100a20072014c05d0039009614482e70592047200ecacd003a2bc400c813700a60064014861914be00ec57687cd0dfe009201dc02900322c8c5758ab113920b3401d897c80c70f8400c4053805200e60bb801880532bc400ec029003a28e2014c02900ed0076016801d12fa0a9c50482c900c600640298aea803b018c00e804703b22ac200ec00503260b241748019003a01e44e4848f01122ac41838201002627e414486bf01821abc52e8fd704ae172c01c40798916184461c8978803b001400c84a90326018c174848d07d611dc00e89c9091618444be401d85ba16240da8f27003a06fa029c2e911061abc3a684a107f61564029824480ef02bc031c01907c225f41678063141225cc5584063803212a42c2813315d500762478157024a007403b82af060e238a029c15d0b9604c4023403b82c603c201ac04900250096558861905ca0b3c0098025006a28240a8828900a500d630c8013094e41c406240258026272417284a70312041405a8aea803719440d54019805a06840b780350076006c0578019004a02a43a984210379009601a803b003602bc012801980c601e40168019059206840b78973015101e601a803b005a006416481a12162316c0de401b806a00ec0168019059205bc17181a111061abc34e801b00c625cc08b8b550151006e00c801b031600a6465802a803700d401d82f700320684016816f05c6006c0de8753015212d40f786bf0306021c0144035805a00640b781a100f2018c01a809080f300b4164816f05c60684144811c806b025400c803504f202bc0b782e3034200b40f7808a806b006404a801b044600b4164816f05c6068414481d5037a058c04e80af006a04fc12a86b10d661adc2e785d30d32194c0a482b3030600a416e84910056121c0d484f70a0e15cc03c862b014204e409e8145035e07940568219072e03640c740a1852e1ebc0c0409d82de0b8c01681a101d605240c14095803205bc01681a1031609d40528063012a0bec25a82e3021e1abc346869d014206f408585cb0c2e162c04e40a18d5e1a3400c816f005a06840c58275014a018c04a82fb096a0b8c0cf809d8e263d1204ac01902de00b40d08275014a018c048c0a90ea6006c0de408b830605bc06389db05ba069c050802880b71d04776802a80a3025406d80d701f633aa026d07102a9010e2998fba8013006c0048b87095e0f3c1a190728013006c00481bb005f2cd422e835320f90026004830f001212bc06983ce804f016c05889a8801300340e1801b095e07047a480e1064200bc0138043027621e427085ef0011010e00d80e10642070c0214027895e0704190802f004e006c07083f9001a2df477180450026084c02a8050804f006c25780e1064200bc20d808b004e21e42f285eb00260174761804f0099022e00d80e1064200bc20d80130be601740f1804f01e90026009804302760164143808b083202446e18311001232e42e080c88117370c0048d53028e32e2017c02f056a006c0c980e31e920ebc7a8407d87b6013c64f402f803600bc7a44055805a050406a405180a235a46b883671add01460288d75069e35b2028c35b011500be00d805507ba0f8431e816b00a20b042578193083603a40798069075e028c071802f004e01f404e8155002617942f5805d1d860136068804c813b03cc021407d8086084c02280c3041a02aa017c19300360b041d780e307c203a4051816b00d203cc1ee816d095e106c2628477085200bc75a819709be13a417f832b014e010c02e81fd0175010e0098aeb122a033456389c514b6122c0a180f8805f0f741f0802f07ba0f841fc8045013a010c02280130002084c2f782990196111c2d1807d06b60d9c6e6409d95d608342f7831a805f03dc0098155013a00bc6ab8d610d06031207bc01302aa17cc07ac0f501a3020c0688d5706ba0d7c6ba40f58be6017476185ef0099038e2468f2c80ab015400d40cd93922b340838a5e818b2ac44e48acd15d60b8c08240c3802602bc06180c50059030e4e1802b033a2b5a05dcb7d202502de75d8d0c80a3014462c801b07ba0012051c48f027623ba045c3511ad501460c982c5095e07041f88168809b330c6678cd5199633442878c6a805f36c40808d50804f3c34265401b804e00bc06681c9018600bc07b80cd2162013400d85dd02220ee4257842d08ba014416e8287003202ec270819b1b85009e061802f019a006c2c990b1003202ec2ee804d01ee12bc20d834b067e1c0c08a83f10d221174045802709fa014416e84e103360a1c71783371c4d014617d819303f606bc06080a2809b00bc02682fb0199013601784af00a20104027804d067e0ab41f880b70aba186c0458134809b0134071819502b606dc15381c4809b01440278041009a01ac07a805c809b042401780b7009a4142084c02f016e12bc1f8828b019903d625783b51cd10146071823100a1038e06184af029e0534034849100ee19c2061c02f0386038c0c28a4d035a030c16d82e505fa1ac4324871d0361) (q (ReplayFast.packedGroup 6 0x3439e8f2d0756043200acbed012233945998cf900e633d400a8d070043081406d83ab080d005667c807319ea028c5998bed002a38141d8842b197e3b0c66e83ab01ae073c2048047196e02c401040d7875610ac07180c78c4600d200ac5a319f201cc67a8b3317da3b0c66e80c707ee005465b80c981b60eac20440c79d86337467c8623196e0ff400a40919baa004c048809517da324472780c70756038c3118118818f32445f680db0756073c2048118817f020c05740a381b602fc031801b0216028a05fc063017e0202061c32b0e760cbc01a80e108cd01f606180e91caa031c71f4041803203ea00fc2bb098600440204001826e000400f807d01ae034c2f381170191035e03e813700020bfc07f806d013200442338b8303863d04004407d80fa04dc000801f05fe0ed406e8135011b01c420c83b30bde08340ff80d9017a1e14534407d8002043400f808c800317cc000807c81ab33ec67e8cff19b632d429781c70a0a0a5407e407d80d604cc61240018bd200042f785f3026e0bfc00280f900fa035c83580a5814a035404a80c71ba103566f9801d1ba501f62b8802901aa309403e8047017637cc20e8de0817702ec04a80ab1bbd035e01a803f1866035c0708c24826f018c09b80bf817e02362f9808c826f012c7b241358212041418f4133820a043208bc433166a179c22e81168047008c05080c51ae1008e6b680a71ad100660118018813f027c00c408d811a0062070c0e1003100be017801880bb017400c40d181a20062020c041003104c6794801880fb01f400c404d809a0062071c0e3003104be7878018819f033c00c40df81be0062019c033003104ae0f18018823f04ec00c411d83ba006208dc3db0031045e8398018822b41c400c4111a1420062087c6e30031043677b80188217161400c410989460062082c48d0031040e254801882030f7400c40ff8c32006207dc4cb003103e6262801881ef02d472940eb8f1a03ac5c78cc081d705fc0be8d4c817b0ecc34340898032421c16e8089091e094c05e80f7170601b40978099194219a41ee833f01d62e044039047174903de00c80bd04a6421c0e8812501ed02f600c8253210e123c05e82bb1ded02f600c8089210e05cc023821d04fe02f412982dd091e081c5d280f91f4206cc04240f9803209ac64c8d2881ef006416e908880530e3c01440f599320062079c2151d4a00ea077c73d001a3f6a025c01b008a012a075c491062d01ee03d80ae81d3025400e8e40818703bc6804027804e030c64180951651030e05a8073165d009e0138b2a81830edc1da80088097012c095409f80da123404c831f08cd0206267801880f7030c015403f9d9230ca011c4c50241006e00c84a507c21614011801b007e2b6a00dc07b0026008c01f809f0036008c01f8afd007e01ec0118269013e004c13982cf06061ac43248ba113a9016e04880b90c2a394a01fc03f050a28cc04f89c3189200aa01fc019214a0b3c03d8025003209cc02d803f091a020461f82590d610206510810303cd00fe02d8285002601ec139802b1892278c51f8143007d016e14282cf00f609cc4d08997187e016c3584027990202446464023813e09cc00980810032009c1f084a50b0a008c4e14027859e052a011c013004e058424f8c9d172a0bd4176865b01821b640118aa88183004c14289a9144e2a2416b80e914ea2a0c7788f1117410206040807b013e265a040c07b01822854009843d010200b2074c137003103560148f6501a9035e5f28bd7003a029206ac0d501ae029c0558cf881af33bc04a8e4881ab340c72980a91c95030683f8018817f3d6400c40b9818202d471e409fa14a006203dc01300320f8401580d7003212a4139858500f6027c05f869a813f035c01580b90912070c1398a5715ae035410b809e80f7035c0e1828504e601ec5198a3f004a321c08240d7850a035c4d080e90032123c7a7807a81af035c4e181c3134a07c401540d7803203a47c440d5850a28cc2bd802a80a301444d040bb999e029c66540a599a203ac66740a3a09a049c095408d81aa131406b808c813b028c0528dd3013a3782052c0bb014a3732066c48f0031028e6ee8dcf014637aa065c0cd0196028c0628e2281e3348465680951a4503be68280c519cd03ae0628cc880cf019c56b405d808a0cbc09384df00b902366e9808d1be503a600c848f0952047c08d867081c3128c24684cb0bde327a06dc4a50031027e0a1809e81b31c9415f40d381a637846f980a11ba5035e06b80bb018a37a206bcdd100e6373a046c08d1bd503566fe8ddb018a380a069c0d3014e03146e640d39bbe028c6e840d1891a1c52066ce211c4a028471540cb9c3e029c70e40c9810a011a00ec3690039031e1b5801c818b0d9c00e40c387aa0072060c365003902ee1b1801c816b0dbc00e40b188820072056c43b003902ae1af801c81530d7400e40a786b60072052c3570039028e1a8801c81430d3c00e409d869a007204ac373003902461b8801c80e70db400e4061a09a01ca021c061008501062478ee300821caa00dca19004a275455e801b15b502361b0801c80df2b5c0168c39138500960c3801880370064253801b016a009200dc0190c32057c17680ef00de172c2af802d003611341054025811a29a4012802c811b006430c815f05da) (ReplayFast.packedGroup 5 0x424012801300820cac030827f00f63cf403b83cb0156047c0458055007a007a005c01b002e0084013806b0066004c020904d0c463094005807b00d6184c0848da101e201dc117842700ae00fa020c105000a3cb2019c017006500fe00d82d900a200f60418cb2803f006c02088ba802f005c00f842b0039007e00f8021002e17d403e851d0185007e01080170bea0d1c1068207047a07fc05e801b083204d400f8455047e016401580af00fe02da00bc01b076a00842f485ef01f2001400b803d0136023200bc0ed002d00f608483ab007a004c1a280a50256013476e8055173a00fa026cfbf018d008602e801b042617cc01080470026020c0588d00804304242af82130be617c400980830042046c07d80cd009a0154658405d803602ba025c2f5019d006e051806300363a7404b80a28037018c09780a301b6042c0258ed300360dec087813101ca3cf200dc0630096036c0858ed30a2a411c00d812901ca03ca00ec0950102021c02e801d041a081c0ff8053076601c42618e031b6e372c6d48e0b00ca347a04ac21300b9021e02e8045010e0cb2010c109004101760918012803b02e46ca81011b3200746ce80b91b2a2f145e380c5014e02546c78d9100ba330200ec0b91b2a00741c483871b1e366405080b51b21007605c8d95020233045e28bc71b3200740548d8f1b2218540778105048d02e61e88080816b018c6cc80b50136363c06282131b3902d66cc8cc1003a02546c78d9d20c603ac00940ab814601ec6f440938b56147423b8407040502466478b2d015631ca047c091011e029c0558b2a8123323459780a918e9023e638809516490126069808700260cb4022804f0126012203fc055002501ce0a9841880bf1024311405b817633446f980a91bc1010602088c680af03347574043826a049a020c909123e1f8c47d400d890e0c4c5318605168e092484b40078266049a001c3ab00c6004400684eb051e010426f84e9000e000c2c1400b801637d2010c1150655002e0058cd30152378a005c00b19a600746fa400b802a002c64d8c610a2a01fa005c073002a2fb402d83ab1baa0084021834501c6002c30a80d7007e03e42fa404397da008476183b50766187c0e780ef0192010a005cbed00423b0c1da83ab01c6413431186151ca634946bc8e131a8a39646cd812d02fe071c02b82950015016e02d8073017238da02dc073002a2fb402f808f01c6185472880b500b5017e039801500be023e07780908087384c6a28e571c3639646bc80431ce6023a02fc45f00e600545f6805f012303dc728405f8c2a418c02f4073802a2fb46728d0316661454195832f020a))) (q (q (ReplayFast.packedGroup 4 0x3a002c01b000200840028009001f34a402280d2801300840008005001e040c048808f00520ebc02f8001004200a40478091000a003c08183af00f20024008832d07de0342004c0210002001400783b701be03041d78103011e00a400a832b09c60fd400c80090be9005601480690652030a007c01b0122023c014800f1586036c1d7832d020a3cb4204817100690016002800280133cf400481b2800b006c00280010042081c10681ff176e036c00983ad015e00b401b80d3008a049c0218c3b0132027c023851d1e7a1fbc2fb807508121db2002c0050025002e000802101a5001600180010042001408280f9024e014a002c0210002000c08880d30036011404c806d14ae00b45288a731fa20b244b989ea80070004010805a8003006c0058021002e000405282bb0022000c37d801c8007006c0388419002e0aec106800b0002036c2f780f9082e000a000c01b002602fc00d800b039e04141fb8047002602c400b83b30756036c761800501360c640108b151a0233dc67d8093019217a400080150aca035200bc01b002e002c0098047016201ec05f8cf0802f006c00f400b8036005c005801f813601c4040801b16fa0004018400b8066005c084802100d6009c005804f024a0484066810502a9002e0058017004200cc00d802700d6) (ReplayFast.packedGroup 3 0xba4154802a800b01744e18ae1000a280a005c105019a01bc0e18159001301740158105019a2b5c534810713a5001e07a8000800b09f402e82611736216c5708a030ae615dc32b866109420bd43a6874b0c12181c1388e76800701745f7866b0eaa19943a084a105ce06340e5800c8003008400080030076001c04e4003803600040108005000608340ff80130162022c0238135001e032c0058008801f006c0018005002602c402180468017032c00d80b1008e04d40458ad701ce022403980550045002603380ae800b0004010805b0036008400080050012002c022809900da00bc02380850bd20122004c11d0036)) (q (ReplayFast.packedGroup 1 0x4046fe8047015a0022000c05d005611e4066800b000a000400189dd144202cc0894003803600ac066800d132e0b3c0258003008e059c168400d80ba) (ReplayFast.packedGroup 0 0x3801b000204bc07f80250072))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24573 : (runProg 6 (evenMask 217) (s24573,get4 s24573 0) p24573).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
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
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h56 h62 h64 h80 h84 h92 h102 h103 h108 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u28 := (R u92 Z1413 92)
  have u91 := (R u124 (R u92 (R u84 Z1448 84) 92) 124)
  have u90 := (R u124 (R u92 (R u84 Z1454 84) 92) 124)
  have u96 := (R u124 (R u92 (R u84 Z1457 84) 92) 124)
  have u76 := (R u124 (R u92 (R u84 Z1459 84) 92) 124)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s24573 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4373 u91 91),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u92 (R u84 Z1024 84) 92),(R Z5263 u96 96),(R u92 (R u84 Z1024 84) 92),(R u92 (R u84 Z1024 84) 92)⟩,⟨Z2156,Z6350,Z2156,Z2156⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R Z7477 u16 16) u80 80),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨Z152,(R (R (R Z4607 u56 56) u102 102) u120 120),Z152,Z152⟩,⟨Z1230,(R (R (R Z5599 u90 90) u96 96) u102 102),Z1230,Z1230⟩,⟨(R u45 Z2333 45),(R Z6602 u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3505⟩,⟨⟨Z360,(R (R (R Z4845 u56 56) u91 91) u120 120),Z360,Z360⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R Z5843 u56 56) u120 120),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2524 49),(R (R Z6868 u64 64) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3771⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R (R (R Z5025 u56 56) u76 76) u102 102) u120 120),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1854,Z6132,Z1854,Z1854⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z7298 u16 16) u80 80),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩,(R (R Z4075 u76 76) u91 91)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4446 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1091,(R (R Z5309 u56 56) u120 120),Z1091,Z1091⟩,⟨Z2199,Z6396,Z2199,Z2199⟩,⟨Z3319,Z7646,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4694 u56 56) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1383 u28 28),(R (R (R Z5643 u56 56) u90 90) u120 120),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2398 45),Z6666,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3575⟩,⟨⟨Z398,(R (R Z4890 u56 56) u120 120),Z398,Z398⟩,⟨Z1737,Z5990,Z1737,Z1737⟩,⟨(R u113 Z2558 113),(R Z7009 u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3821⟩,⟨⟨(R Z695 u16 16),(R (R Z5098 u56 56) u120 120),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1940,Z6182,Z1940,Z1940⟩,⟨(R Z2835 u120 120),(R (R Z7403 u16 16) u80 80),(R Z2835 u120 120),(R Z2835 u120 120)⟩,Z4130⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4498 u56 56) u91 91) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1145,(R (R Z5495 u56 56) u120 120),Z1145,Z1145⟩,⟨Z2251,Z6458,Z2251,Z2251⟩,⟨Z3375,(R Z7758 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z281,Z4753,Z281,Z281⟩,⟨(R u93 Z1497 93),(R (R (R Z5698 u56 56) u91 91) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6778 u64 64),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3639⟩,⟨⟨Z471,(R (R Z4955 u76 76) u96 96),Z471,Z471⟩,⟨(R u103 Z1798 103),Z6038,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2612 113),(R Z7117 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3874⟩,⟨⟨(R Z773 u80 80),(R Z5141 u96 96),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u103 Z2021 103),Z6270,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u62 Z2965 62),(R (R Z7428 u16 16) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩,Z4198⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4540 u56 56) u96 96) u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1183,(R Z5552 u102 102),Z1183,Z1183⟩,⟨(R u109 Z2316 109),Z6552,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3458⟩,⟨⟨Z334,(R Z4802 u96 96),Z334,Z334⟩,⟨Z1553,(R (R (R Z5749 u56 56) u96 96) u120 120),Z1553,Z1553⟩,⟨(R u113 Z2507 113),(R Z6841 u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3722⟩,⟨⟨Z519,(R (R Z4990 u76 76) u90 90),Z519,Z519⟩,⟨Z1829,Z6082,Z1829,Z1829⟩,⟨(R u124 (R u84 Z2674 84) 124),(R (R Z7198 u16 16) u80 80),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩,Z3990⟩,⟨⟨(R Z934 u90 90),(R Z5213 u102 102),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u103 Z2065 103),(R (R Z6318 u16 16) u80 80),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R Z3051 u91 91),(R (R Z7455 u16 16) u80 80),(R Z3051 u91 91),(R Z3051 u91 91)⟩,Z4314⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4384,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u92 (R u84 Z1030 84) 92),(R (R Z5273 u56 56) u120 120),(R u92 (R u84 Z1030 84) 92),(R u92 (R u84 Z1030 84) 92)⟩,⟨Z2171,Z6366,Z2171,Z2171⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7484 u16 16) u80 80),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R Z165 u20 20),(R (R Z4659 u56 56) u120 120),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u29 Z1255 29),(R (R Z5607 u90 90) u96 96),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2338 45),Z6616,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3531⟩,⟨⟨Z369,(R Z4852 u96 96),Z369,Z369⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5865 u56 56) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2528 49),(R (R Z6886 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3794⟩,⟨⟨Z618,(R (R (R Z5043 u56 56) u76 76) u120 120),Z618,Z618⟩,⟨Z1863,(R Z6142 u108 108),Z1863,Z1863⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R Z7305 u16 16) u80 80),(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩,(R (R Z4080 u76 76) u96 96)⟩⟩,⟨⟨⟨Z35,(R (R (R Z4455 u56 56) u90 90) u120 120),Z35,Z35⟩,⟨Z1108,(R (R Z5434 u90 90) u102 102),Z1108,Z1108⟩,⟨Z2231,Z6414,Z2231,Z2231⟩,⟨Z3325,Z7662,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4718 u56 56) u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1474 29),(R (R Z5656 u91 91) u96 96),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2412 109),Z6696,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3594⟩,⟨⟨(R Z404 u80 80),(R (R Z4910 u76 76) u96 96),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1758,Z5998,Z1758,Z1758⟩,⟨(R u49 Z2577 49),(R (R Z7068 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3830⟩,⟨⟨(R Z719 u80 80),(R (R Z5116 u90 90) u96 96),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1948,Z6202,Z1948,Z1948⟩,⟨(R u113 Z2921 113),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R Z4142 u91 91)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4515 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1149,(R (R Z5512 u90 90) u102 102),Z1149,Z1149⟩,⟨Z2260,Z6470,Z2260,Z2260⟩,⟨Z3397,(R Z7777 u108 108),Z3397,Z3397⟩⟩,⟨⟨Z290,(R (R Z4764 u56 56) u120 120),Z290,Z290⟩,⟨(R u29 Z1501 29),(R Z5710 u96 96),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z6783 u16 16) u80 80),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3645⟩,⟨⟨Z478,(R Z4965 u76 76),Z478,Z478⟩,⟨Z1815,Z6048,Z1815,Z1815⟩,⟨(R u113 Z2616 113),Z7180,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3878⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5153 u56 56) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u103 Z2026 103),(R (R Z6294 u16 16) u80 80),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R (R Z2997 u90 90) u126 126),(R (R Z7432 u16 16) u80 80),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩,(R Z4210 u96 96)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4556 u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1196,(R (R Z5568 u56 56) u120 120),Z1196,Z1196⟩,⟨(R u109 Z2320 109),Z6560,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3464⟩,⟨⟨(R u103 Z341 103),(R (R Z4809 u56 56) u120 120),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u29 Z1557 29),Z5769,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2511 113),Z6848,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3741⟩,⟨⟨Z534,(R (R (R (R Z4998 u56 56) u76 76) u91 91) u120 120),Z534,Z534⟩,⟨Z1833,Z6090,Z1833,Z1833⟩,⟨(R u113 Z2708 113),Z7248,(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R Z3998 u90 90)⟩,⟨⟨(R Z957 u20 20),(R Z5226 u102 102),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u45 Z2089 45),(R (R Z6326 u16 16) u80 80),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u124 (R u92 Z3085 92) 124),(R (R (R Z7461 u16 16) u80 80) u108 108),(R u124 (R u92 Z3085 92) 124),(R u124 (R u92 Z3085 92) 124)⟩,(R Z4322 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4406 u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1034 84),(R (R (R Z5281 u56 56) u102 102) u120 120),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R Z2183 u108 108),Z6378,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3258,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3258,Z3258⟩⟩,⟨⟨(R u84 Z177 84),Z4672,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1316,(R (R Z5619 u90 90) u102 102),Z1316,Z1316⟩,⟨(R u109 Z2362 109),(R Z6636 u108 108),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3545⟩,⟨⟨Z380,Z4861,Z380,Z380⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5962,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2532 49),(R (R Z6934 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3800⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5061 u91 91),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1869 u108 108),Z6154,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R Z2810 u39 39) u56 56),(R Z7369 u64 64),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩,(R Z4094 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4471 u91 91) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1117,(R Z5453 u91 91),Z1117,Z1117⟩,⟨(R Z2238 u108 108),(R Z6424 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3339,(R Z7684 u64 64),Z3339,Z3339⟩⟩,⟨⟨Z261,(R Z4734 u76 76),Z261,Z261⟩,⟨(R u93 Z1486 93),(R (R (R Z5668 u56 56) u91 91) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z6749 u16 16) u80 80),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3615⟩,⟨⟨(R u65 Z441 65),(R Z4923 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1762,Z6010,Z1762,Z1762⟩,⟨(R u49 Z2587 49),(R (R (R Z7075 u16 16) u80 80) u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3850⟩,⟨⟨Z724,(R Z5126 u90 90),Z724,Z724⟩,⟨(R u103 Z2008 103),Z6220,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u113 Z2939 113),(R (R (R Z7416 u16 16) u80 80) u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩,(R Z4156 u102 102)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4527 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1157,(R (R (R Z5528 u56 56) u91 91) u120 120),Z1157,Z1157⟩,⟨(R u45 Z2302 45),Z6486,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3433,Z7803,Z3433,Z3433⟩⟩,⟨⟨(R Z297 u102 102),(R Z4773 u96 96),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u29 Z1505 29),(R (R Z5719 u96 96) u102 102),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z6787 u16 16) u80 80),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3656⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4970 u76 76) u102 102),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1821,Z6062,Z1821,Z1821⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R Z7189 u16 16) u80 80),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,Z3882⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5164 u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2030,(R (R Z6301 u16 16) u80 80),Z2030,Z2030⟩,⟨Z3018,(R (R (R Z7446 u16 16) u80 80) u108 108),Z3018,Z3018⟩,Z4226⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4575 u56 56) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1200,Z5580,Z1200,Z1200⟩,⟨(R u109 Z2324 109),(R Z6574 u108 108),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3489⟩,⟨⟨(R u103 Z345 103),(R Z4817 u102 102),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u29 Z1567 29),(R (R Z5785 u56 56) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2515 113),(R Z6856 u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3760⟩,⟨⟨(R Z560 u76 76),(R (R Z5006 u76 76) u96 96),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1837,Z6104,Z1837,Z1837⟩,⟨Z2734,Z7259,Z2734,Z2734⟩,(R (R Z4034 u56 56) u120 120)⟩,⟨⟨(R u84 Z972 84),(R (R Z5238 u90 90) u102 102),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u109 Z2121 109),(R (R Z6336 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 (R u92 Z3093 92) 124),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩,(R Z4334 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4428 u90 90) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u29 Z1056 29),(R (R Z5299 u56 56) u120 120),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z2188 u108 108),Z6388,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3296 124),(R Z7614 u108 108),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R Z189 u76 76),(R (R Z4680 u56 56) u120 120),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1330 u28 28),(R (R (R Z5634 u56 56) u90 90) u120 120),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u45 Z2385 45),Z6654,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3564⟩,⟨⟨Z386,(R (R (R Z4872 u56 56) u102 102) u120 120),Z386,Z386⟩,⟨Z1712,Z5974,Z1712,Z1712⟩,⟨(R u113 Z2554 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3813⟩,⟨⟨Z671,(R Z5089 u90 90),Z671,Z671⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6162,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u103 Z2830 103),(R (R Z7382 u64 64) u108 108),(R u103 Z2830 103),(R u103 Z2830 103)⟩,(R (R (R Z4106 u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4487 u91 91),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1140,(R (R Z5469 u56 56) u120 120),Z1140,Z1140⟩,⟨Z2243,Z6438,Z2243,Z2243⟩,⟨Z3359,(R Z7747 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z267,(R Z4741 u76 76),Z267,Z267⟩,⟨(R u93 Z1491 93),(R (R Z5679 u91 91) u102 102),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2457 u16 16),(R Z6763 u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3619⟩,⟨⟨Z459,(R (R (R Z4933 u56 56) u76 76) u120 120),Z459,Z459⟩,⟨(R Z1787 u39 39),Z6020,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2591 49),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3861⟩,⟨⟨(R Z748 u16 16),(R Z5133 u91 91),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u103 Z2015 103),Z6254,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u62 Z2953 62),(R (R Z7424 u16 16) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩,(R (R Z4175 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4534 u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1165,(R Z5541 u96 96),Z1165,Z1165⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6542 u108 108),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3452,Z7834,Z3452,Z3452⟩⟩,⟨⟨Z303,Z4783,Z303,Z303⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5738 u96 96),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2497 49),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3710⟩,⟨⟨(R Z510 u90 90),(R (R (R Z4980 u76 76) u90 90) u96 96),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1825,Z6070,Z1825,Z1825⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R Z7194 u16 16) u80 80),(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩,(R Z3922 u90 90)⟩,⟨⟨(R Z906 u20 20),(R (R Z5183 u56 56) u120 120),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z2048,(R (R Z6312 u16 16) u80 80),Z2048,Z2048⟩,⟨(R u124 Z3026 124),(R (R Z7451 u16 16) u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩,(R (R Z4238 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4596 u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1209,(R (R Z5593 u90 90) u91 91),Z1209,Z1209⟩,⟨Z2329,Z6586,Z2329,Z2329⟩,Z3496⟩,⟨⟨Z354,(R (R Z4827 u90 90) u96 96),Z354,Z354⟩,⟨(R u93 Z1594 93),(R (R (R Z5807 u56 56) u102 102) u120 120),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2519 113),(R Z6864 u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3764⟩,⟨⟨Z567,(R Z5014 u76 76),Z567,Z567⟩,⟨Z1847,Z6116,Z1847,Z1847⟩,⟨Z2753,Z7278,Z2753,Z2753⟩,(R Z4050 u76 76)⟩,⟨⟨(R u84 Z1019 84),(R Z5253 u91 91),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z2150,(R (R Z6344 u16 16) u80 80),Z2150,Z2150⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7471 u16 16) u80 80) u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩,(R (R Z4354 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4374 u91 91),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1025 84),(R (R (R Z5264 u56 56) u96 96) u120 120),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z2158,Z6352,Z2158,Z2158⟩,⟨Z3211,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3211,Z3211⟩⟩,⟨⟨Z159,(R (R (R Z4608 u56 56) u102 102) u120 120),Z159,Z159⟩,⟨(R u84 Z1233 84),(R (R Z5601 u90 90) u96 96),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6606,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3506⟩,⟨⟨Z363,(R Z4848 u91 91),Z363,Z363⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z5849 u56 56) u120 120),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2525 49),Z6869,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3773⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R Z5028 u76 76) u102 102),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1856,Z6134,Z1856,Z1856⟩,⟨(R (R Z2783 u102 102) u120 120),(R (R (R Z7300 u16 16) u80 80) u108 108),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩,(R (R Z4077 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4450 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1095,(R Z5422 u102 102),Z1095,Z1095⟩,⟨Z2209,(R Z6398 u64 64),Z2209,Z2209⟩,⟨Z3320,(R Z7653 u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4695 u56 56) u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1468 29),(R Z5646 u90 90),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2409 109),Z6674,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3589⟩,⟨⟨(R Z400 u80 80),(R (R Z4894 u56 56) u120 120),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1752,Z5992,Z1752,Z1752⟩,⟨Z2574,Z7010,Z2574,Z2574⟩,Z3822⟩,⟨⟨Z696,Z5110,Z696,Z696⟩,⟨Z1943,Z6194,Z1943,Z1943⟩,⟨(R u49 Z2895 49),(R (R Z7405 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4132⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4499 u56 56) u91 91) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1146,Z5498,Z1146,Z1146⟩,⟨Z2253,Z6462,Z2253,Z2253⟩,⟨Z3382,(R Z7769 u108 108),Z3382,Z3382⟩⟩,⟨⟨Z284,(R Z4755 u90 90),Z284,Z284⟩,⟨(R u93 Z1498 93),(R Z5701 u91 91),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2469,(R (R Z6779 u16 16) u80 80),Z2469,Z2469⟩,Z3641⟩,⟨⟨Z472,(R (R Z4957 u76 76) u102 102),Z472,Z472⟩,⟨Z1800,(R (R Z6042 u16 16) u80 80),Z1800,Z1800⟩,⟨(R u113 Z2613 113),(R Z7154 u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3875⟩,⟨⟨(R Z774 u80 80),(R (R (R Z5144 u56 56) u96 96) u120 120),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u103 Z2022 103),Z6280,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z2970 u60 60),(R (R Z7429 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩,(R Z4202 u90 90)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4550 u96 96),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1190,(R Z5554 u102 102),Z1190,Z1190⟩,⟨(R u109 Z2317 109),Z6554,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3460⟩,⟨⟨(R u103 Z335 103),Z4803,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u29 Z1554 29),(R Z5754 u102 102),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2508 113),Z6842,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3729⟩,⟨⟨Z522,(R (R (R Z4991 u76 76) u91 91) u96 96),Z522,Z522⟩,⟨Z1830,Z6084,Z1830,Z1830⟩,⟨Z2681,(R (R Z7199 u16 16) u80 80),Z2681,Z2681⟩,Z3991⟩,⟨⟨Z936,(R (R Z5218 u56 56) u120 120),Z936,Z936⟩,⟨(R (R Z2082 u102 102) u120 120),(R (R (R Z6321 u16 16) u80 80) u108 108),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u124 Z3079 124),(R (R Z7456 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩,Z4315⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4385 u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1031 84),Z5276,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z2179,Z6368,Z2179,Z2179⟩,⟨Z3244,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3244,Z3244⟩⟩,⟨⟨(R Z166 u20 20),(R (R Z4660 u56 56) u120 120),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u29 Z1261 29),(R Z5610 u90 90),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6618,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3533⟩,⟨⟨Z372,(R (R (R Z4855 u56 56) u96 96) u120 120),Z372,Z372⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5954,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2529 49),(R (R Z6902 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3795⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z5047 u56 56) u76 76) u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1865 u108 108),(R Z6144 u108 108),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2787,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2787,Z2787⟩,(R Z4084 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4456 u56 56) u90 90) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1111,(R Z5436 u90 90),Z1111,Z1111⟩,⟨Z2235,Z6416,Z2235,Z2235⟩,⟨Z3328,(R Z7667 u108 108),Z3328,Z3328⟩⟩,⟨⟨Z244,(R (R Z4719 u56 56) u120 120),Z244,Z244⟩,⟨(R u29 Z1477 29),(R (R Z5658 u91 91) u96 96),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6716 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3595⟩,⟨⟨(R Z405 u80 80),(R Z4911 u76 76),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R Z1759 u102 102),(R Z6002 u108 108),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2578 49),(R (R Z7069 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3841⟩,⟨⟨(R Z720 u80 80),(R Z5117 u90 90),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u103 Z2004 103),(R Z6206 u108 108),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u113 Z2927 113),(R (R Z7411 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩,(R Z4146 u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4518 u96 96) u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1151,(R Z5514 u90 90),Z1151,Z1151⟩,⟨(R Z2266 u60 60),Z6474,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3399,Z7782,Z3399,Z3399⟩⟩,⟨⟨Z294,Z4770,Z294,Z294⟩,⟨(R u29 Z1502 29),(R Z5712 u96 96),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z6784 u16 16) u80 80),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3647⟩,⟨⟨Z483,(R (R Z4966 u76 76) u90 90),Z483,Z483⟩,⟨Z1818,Z6050,Z1818,Z1818⟩,⟨(R u113 Z2617 113),(R Z7181 u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3879⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5158 u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u103 Z2027 103),(R (R Z6296 u16 16) u80 80),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2999,(R (R (R Z7433 u16 16) u64 64) u80 80),Z2999,Z2999⟩,(R Z4211 u96 96)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4563,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1197,(R (R Z5573 u56 56) u120 120),Z1197,Z1197⟩,⟨(R u109 Z2321 109),Z6562,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3465⟩,⟨⟨(R u103 Z342 103),(R Z4814 u91 91),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u29 Z1564 29),(R (R Z5770 u56 56) u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2512 113),(R Z6849 u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3756⟩,⟨⟨Z551,(R (R Z5002 u76 76) u96 96),Z551,Z551⟩,⟨Z1834,Z6094,Z1834,Z1834⟩,⟨(R u113 Z2719 113),(R Z7250 u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩,(R Z4002 u91 91)⟩,⟨⟨(R Z959 u20 20),(R (R Z5231 u56 56) u120 120),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u109 Z2110 109),(R (R Z6328 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 (R u92 Z3087 92) 124),(R (R Z7462 u16 16) u80 80),(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩,(R Z4326 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4407 u56 56) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u92 (R u84 Z1035 84) 92),(R Z5284 u102 102),(R u92 (R u84 Z1035 84) 92),(R u92 (R u84 Z1035 84) 92)⟩,⟨(R Z2184 u108 108),Z6382,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3260,Z7552,Z3260,Z3260⟩⟩,⟨⟨(R u84 Z179 84),Z4674,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1325,(R (R Z5620 u90 90) u102 102),Z1325,Z1325⟩,⟨(R (R Z2381 u102 102) u126 126),(R Z6638 u108 108),(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,Z3546⟩,⟨⟨Z382,Z4862,Z382,Z382⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5964,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2549 113),(R (R Z6936 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3808⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5062 u96 96),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1870 u108 108),Z6156,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u103 Z2827 103),(R Z7370 u108 108),(R u103 Z2827 103),(R u103 Z2827 103)⟩,(R Z4099 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4472 u91 91) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1119,(R (R (R Z5460 u56 56) u96 96) u120 120),Z1119,Z1119⟩,⟨(R Z2239 u108 108),Z6426,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3351,(R Z7741 u108 108),Z3351,Z3351⟩⟩,⟨⟨Z262,(R Z4737 u76 76),Z262,Z262⟩,⟨(R u93 Z1487 93),(R (R Z5673 u91 91) u102 102),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6756,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3616⟩,⟨⟨(R u65 Z446 65),(R (R Z4924 u76 76) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1763 u102 102),Z6012,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2588 49),(R (R Z7076 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3852⟩,⟨⟨(R Z745 u16 16),(R (R Z5127 u91 91) u96 96),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u103 Z2009 103),Z6238,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2942,(R (R Z7419 u16 16) u80 80),Z2942,Z2942⟩,Z4162⟩⟩,⟨⟨⟨Z87,(R Z4528 u96 96),Z87,Z87⟩,⟨Z1158,(R Z5531 u91 91),Z1158,Z1158⟩,⟨(R u45 Z2303 45),Z6534,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3434,(R Z7818 u108 108),Z3434,Z3434⟩⟩,⟨⟨(R Z298 u102 102),Z4774,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u29 Z1506 29),(R (R (R (R Z5721 u56 56) u96 96) u102 102) u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2490 49),(R (R Z6788 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3675⟩,⟨⟨(R Z507 u76 76),(R Z4973 u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1822,Z6064,Z1822,Z1822⟩,⟨(R (R Z2651 u20 20) u56 56),(R (R Z7190 u16 16) u80 80),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,Z3883⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5174 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2041,(R (R Z6302 u16 16) u80 80),Z2041,Z2041⟩,⟨Z3019,(R (R Z7447 u16 16) u80 80),Z3019,Z3019⟩,Z4230⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4576 u56 56) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1201,(R (R Z5583 u56 56) u120 120),Z1201,Z1201⟩,⟨(R u109 Z2325 109),(R Z6576 u108 108),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3491⟩,⟨⟨(R u103 Z346 103),Z4820,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u29 Z1568 29),(R (R (R Z5798 u56 56) u102 102) u120 120),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2516 113),Z6857,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3761⟩,⟨⟨(R (R Z561 u76 76) u91 91),(R (R Z5007 u76 76) u96 96),(R (R Z561 u76 76) u91 91),(R (R Z561 u76 76) u91 91)⟩,⟨Z1838,Z6106,Z1838,Z1838⟩,⟨(R u62 Z2742 62),(R Z7265 u108 108),(R u62 Z2742 62),(R u62 Z2742 62)⟩,(R (R Z4035 u56 56) u120 120)⟩,⟨⟨(R Z988 u91 91),(R Z5240 u90 90),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R u109 Z2122 109),(R (R Z6340 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 (R u92 Z3096 92) 124),(R (R (R Z7468 u16 16) u80 80) u108 108),(R u124 (R u92 Z3096 92) 124),(R u124 (R u92 Z3096 92) 124)⟩,(R Z4336 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4431 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u29 Z1057 29),Z5302,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z2189,Z6390,Z2189,Z2189⟩,⟨(R (R (R Z3314 u96 96) u120 120) u126 126),Z7618,(R (R (R Z3314 u96 96) u120 120) u126 126),(R (R (R Z3314 u96 96) u120 120) u126 126)⟩⟩,⟨⟨Z194,Z4690,Z194,Z194⟩,⟨Z1380,(R Z5637 u90 90),Z1380,Z1380⟩,⟨(R u45 Z2386 45),Z6656,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3566⟩,⟨⟨Z389,(R Z4875 u102 102),Z389,Z389⟩,⟨Z1723,Z5976,Z1723,Z1723⟩,⟨(R u113 Z2555 113),(R (R Z6943 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3816⟩,⟨⟨(R Z692 u16 16),(R Z5090 u91 91),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6170,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2831,Z7383,Z2831,Z2831⟩,(R (R (R Z4107 u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4490 u91 91),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1142,(R Z5474 u102 102),Z1142,Z1142⟩,⟨Z2244,Z6442,Z2244,Z2244⟩,⟨Z3368,(R Z7748 u108 108),Z3368,Z3368⟩⟩,⟨⟨Z268,(R Z4744 u76 76),Z268,Z268⟩,⟨(R u93 Z1492 93),(R (R (R Z5689 u56 56) u91 91) u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6764 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3620⟩,⟨⟨Z460,(R Z4936 u76 76),Z460,Z460⟩,⟨(R Z1788 u39 39),Z6024,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2602 113),(R Z7100 u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3866⟩,⟨⟨Z767,(R (R (R Z5134 u56 56) u91 91) u120 120),Z767,Z767⟩,⟨(R u103 Z2016 103),Z6258,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2956,(R (R Z7425 u16 16) u80 80),Z2956,Z2956⟩,(R (R Z4176 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4537 u56 56) u96 96) u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1167,(R Z5542 u102 102),Z1167,Z1167⟩,⟨(R u109 Z2313 109),(R Z6544 u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3454⟩,⟨⟨Z308,Z4799,Z308,Z308⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R (R Z5739 u56 56) u96 96) u120 120),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2502 49),(R Z6799 u108 108),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3715⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z4981 u76 76) u90 90),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1826,(R Z6074 u108 108),Z1826,Z1826⟩,⟨(R u124 Z2662 124),(R (R (R Z7195 u16 16) u80 80) u108 108),(R u124 Z2662 124),(R u124 Z2662 124)⟩,(R Z3974 u76 76)⟩,⟨⟨(R Z907 u20 20),Z5186,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z2052 u39 39),(R (R Z6313 u16 16) u80 80),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u124 Z3028 124),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩,(R (R Z4239 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4600 u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1215,(R (R (R (R Z5594 u56 56) u90 90) u91 91) u120 120),Z1215,Z1215⟩,⟨(R u45 Z2330 45),Z6588,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3498⟩,⟨⟨Z356,(R Z4831 u90 90),Z356,Z356⟩,⟨(R u93 Z1595 93),(R (R (R Z5813 u56 56) u102 102) u120 120),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2521 113),(R Z6865 u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3765⟩,⟨⟨Z569,(R Z5016 u76 76),Z569,Z569⟩,⟨Z1848,Z6118,Z1848,Z1848⟩,⟨(R u62 Z2754 62),(R (R Z7293 u16 16) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩,(R Z4055 u76 76)⟩,⟨⟨(R u92 (R u84 Z1020 84) 92),(R (R (R Z5254 u56 56) u91 91) u120 120),(R u92 (R u84 Z1020 84) 92),(R u92 (R u84 Z1020 84) 92)⟩,⟨Z2151,(R (R (R Z6345 u16 16) u64 64) u80 80),Z2151,Z2151⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7472 u16 16) u80 80) u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩,(R (R Z4355 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4378 u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u92 (R u84 Z1026 84) 92),(R Z5267 u96 96),(R u92 (R u84 Z1026 84) 92),(R u92 (R u84 Z1026 84) 92)⟩,⟨Z2159,Z6354,Z2159,Z2159⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7481 u16 16) u80 80),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z162 u20 20),(R Z4620 u102 102),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1239 84),(R (R Z5603 u90 90) u96 96),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u45 Z2336 45),Z6610,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3527⟩,⟨⟨Z365,(R Z4849 u96 96),Z365,Z365⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R Z5853 u56 56) u120 120),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2526 49),(R Z6873 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3774⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R (R Z5038 u56 56) u76 76) u120 120),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1857,Z6136,Z1857,Z1857⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R Z7301 u16 16) u80 80),(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩,(R (R Z4078 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4452 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1102,(R (R Z5427 u56 56) u120 120),Z1102,Z1102⟩,⟨Z2212,Z6402,Z2212,Z2212⟩,⟨Z3323,Z7654,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4696 u56 56) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1469 29),(R (R (R Z5649 u56 56) u90 90) u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6676,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3591⟩,⟨⟨Z402,(R (R Z4900 u56 56) u120 120),Z402,Z402⟩,⟨Z1753,Z5994,Z1753,Z1753⟩,⟨Z2575,Z7022,Z2575,Z2575⟩,Z3823⟩,⟨⟨Z714,(R (R Z5111 u56 56) u120 120),Z714,Z714⟩,⟨Z1944,Z6198,Z1944,Z1944⟩,⟨(R u49 Z2902 49),(R (R Z7406 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩,Z4136⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4500 u56 56) u91 91) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1147,(R (R Z5499 u56 56) u120 120),Z1147,Z1147⟩,⟨Z2255,(R Z6466 u108 108),Z2255,Z2255⟩,⟨Z3385,Z7770,Z3385,Z3385⟩⟩,⟨⟨Z285,Z4758,Z285,Z285⟩,⟨(R u93 Z1499 93),(R (R (R Z5704 u56 56) u91 91) u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2475,(R (R Z6780 u16 16) u80 80),Z2475,Z2475⟩,Z3642⟩,⟨⟨Z473,(R Z4960 u76 76),Z473,Z473⟩,⟨(R u103 Z1808 103),(R (R Z6044 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2614 113),Z7158,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3876⟩,⟨⟨Z776,(R Z5148 u102 102),Z776,Z776⟩,⟨(R u103 Z2024 103),(R Z6290 u64 64),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u124 Z2975 124),(R (R Z7430 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩,(R Z4203 u90 90)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4551 u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1193,(R (R (R Z5555 u56 56) u102 102) u120 120),Z1193,Z1193⟩,⟨(R u109 Z2318 109),Z6556,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3462⟩,⟨⟨(R u103 Z336 103),(R Z4804 u102 102),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u29 Z1555 29),(R (R (R Z5757 u56 56) u102 102) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2509 113),Z6843,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3733⟩,⟨⟨Z524,(R (R (R Z4993 u76 76) u91 91) u102 102),Z524,Z524⟩,⟨Z1831,Z6086,Z1831,Z1831⟩,⟨(R u49 Z2682 49),(R (R Z7200 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3992⟩,⟨⟨Z953,Z5221,Z953,Z953⟩,⟨Z2083,(R (R (R Z6322 u16 16) u80 80) u108 108),Z2083,Z2083⟩,⟨(R u124 (R u92 Z3082 92) 124),(R (R Z7459 u16 16) u80 80),(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩,Z4316⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4388 u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u92 (R u84 Z1032 84) 92),(R Z5278 u102 102),(R u92 (R u84 Z1032 84) 92),(R u92 (R u84 Z1032 84) 92)⟩,⟨Z2180,(R Z6374 u108 108),Z2180,Z2180⟩,⟨Z3246,(R (R Z7486 u16 16) u80 80),Z3246,Z3246⟩⟩,⟨⟨(R Z167 u20 20),Z4670,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u93 Z1299 93),(R Z5612 u90 90),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2356 109),(R Z6630 u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3536⟩,⟨⟨(R Z377 u16 16),(R Z4858 u96 96),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5956,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2530 49),Z6905,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3797⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5050 u76 76),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1866 u108 108),Z6146,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2802,(R Z7313 u108 108),Z2802,Z2802⟩,(R (R Z4086 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4467 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1113,(R (R (R Z5439 u56 56) u90 90) u120 120),Z1113,Z1113⟩,⟨(R Z2236 u108 108),Z6418,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3333,(R Z7669 u108 108),Z3333,Z3333⟩⟩,⟨⟨Z247,(R (R Z4720 u56 56) u120 120),Z247,Z247⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R (R (R Z5659 u56 56) u91 91) u96 96) u120 120),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2420 109),Z6723,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3613⟩,⟨⟨(R u1 Z408 1),(R (R Z4912 u76 76) u102 102),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1760 u102 102),(R Z6004 u108 108),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2579 49),(R (R Z7070 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3842⟩,⟨⟨(R Z721 u80 80),(R Z5122 u90 90),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u103 Z2006 103),Z6210,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u113 Z2933 113),(R (R Z7414 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩,(R Z4148 u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4525 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1154,(R (R (R Z5517 u56 56) u90 90) u120 120),Z1154,Z1154⟩,⟨(R u45 Z2297 45),Z6478,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3417,(R Z7797 u108 108),Z3417,Z3417⟩⟩,⟨⟨(R Z295 u102 102),(R Z4771 u90 90),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u29 Z1503 29),(R (R (R Z5713 u56 56) u96 96) u120 120),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R Z2485 u80 80),(R (R Z6785 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3649⟩,⟨⟨Z492,(R (R Z4967 u76 76) u91 91),Z492,Z492⟩,⟨Z1819,Z6052,Z1819,Z1819⟩,⟨Z2626,(R Z7187 u64 64),Z2626,Z2626⟩,Z3880⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5159 u102 102),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u103 Z2028 103),(R (R Z6298 u16 16) u80 80),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z3012,(R (R Z7444 u16 16) u80 80),Z3012,Z3012⟩,(R Z4212 u96 96)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4564,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1198,Z5576,Z1198,Z1198⟩,⟨(R u109 Z2322 109),Z6570,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3467⟩,⟨⟨Z343,(R Z4815 u96 96),Z343,Z343⟩,⟨(R u29 Z1565 29),(R (R Z5775 u56 56) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2513 113),Z6850,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3758⟩,⟨⟨Z556,(R (R (R Z5003 u76 76) u96 96) u102 102),Z556,Z556⟩,⟨Z1835,Z6096,Z1835,Z1835⟩,⟨(R u113 Z2720 113),Z7251,(R u113 Z2720 113),(R u113 Z2720 113)⟩,(R Z4006 u96 96)⟩,⟨⟨(R Z960 u20 20),Z5234,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u109 Z2115 109),(R (R Z6330 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3089 124),(R (R Z7463 u16 16) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩,Z4330⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4408 u56 56) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1038 84),(R (R Z5294 u56 56) u120 120),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R Z2185 u108 108),Z6384,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3261,(R Z7571 u108 108),Z3261,Z3261⟩⟩,⟨⟨(R u84 Z183 84),(R (R Z4678 u56 56) u120 120),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1327,(R (R (R (R Z5621 u56 56) u90 90) u102 102) u120 120),Z1327,Z1327⟩,⟨Z2382,(R Z6640 u108 108),Z2382,Z2382⟩,Z3547⟩,⟨⟨Z383,(R (R Z4864 u56 56) u120 120),Z383,Z383⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5970 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2551 113),(R (R Z6938 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3810⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5064 u102 102),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u45 Z1879 45),Z6158,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2828,(R Z7376 u64 64),Z2828,Z2828⟩,(R Z4102 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4475 u91 91),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1133,(R Z5463 u96 96),Z1133,Z1133⟩,⟨(R Z2240 u108 108),Z6430,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3352,Z7742,Z3352,Z3352⟩⟩,⟨⟨Z263,(R (R Z4738 u76 76) u90 90),Z263,Z263⟩,⟨(R u93 Z1488 93),(R (R Z5674 u91 91) u102 102),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2424 109),(R Z6757 u108 108),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3617⟩,⟨⟨(R u65 Z447 65),(R (R Z4928 u76 76) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1765,Z6014,Z1765,Z1765⟩,⟨(R u49 Z2589 49),(R (R Z7078 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3854⟩,⟨⟨(R Z746 u16 16),(R (R Z5129 u91 91) u102 102),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u103 Z2010 103),Z6242,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2946,(R (R Z7421 u16 16) u80 80),Z2946,Z2946⟩,Z4170⟩⟩,⟨⟨⟨Z88,(R Z4531 u96 96),Z88,Z88⟩,⟨Z1160,(R Z5537 u96 96),Z1160,Z1160⟩,⟨(R u45 Z2305 45),Z6536,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3437,(R (R Z7822 u64 64) u108 108),Z3437,Z3437⟩⟩,⟨⟨(R Z299 u102 102),(R Z4775 u102 102),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z5724 u96 96) u102 102),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u49 Z2492 49),(R (R Z6790 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3677⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R (R Z4975 u56 56) u76 76) u120 120),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1823,Z6066,Z1823,Z1823⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z7192 u16 16) u80 80),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,Z3885⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5179 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2043,(R (R Z6304 u16 16) u80 80),Z2043,Z2043⟩,⟨(R Z3020 u60 60),(R (R Z7448 u16 16) u80 80),(R Z3020 u60 60),(R Z3020 u60 60)⟩,Z4231⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4587,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1203,(R (R (R Z5587 u90 90) u91 91) u96 96),Z1203,Z1203⟩,⟨(R u109 Z2326 109),Z6578,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3493⟩,⟨⟨Z347,(R (R Z4822 u56 56) u120 120),Z347,Z347⟩,⟨(R u29 Z1569 29),(R Z5801 u102 102),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2517 113),Z6858,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3762⟩,⟨⟨(R (R Z562 u76 76) u91 91),(R (R (R (R Z5008 u56 56) u76 76) u96 96) u120 120),(R (R Z562 u76 76) u91 91),(R (R Z562 u76 76) u91 91)⟩,⟨Z1840,(R (R Z6110 u16 16) u80 80),Z1840,Z1840⟩,⟨Z2744,(R Z7272 u108 108),Z2744,Z2744⟩,(R (R Z4036 u56 56) u120 120)⟩,⟨⟨(R u92 (R u84 Z1017 84) 92),(R (R (R Z5243 u56 56) u90 90) u120 120),(R u92 (R u84 Z1017 84) 92),(R u92 (R u84 Z1017 84) 92)⟩,⟨Z2133,(R (R Z6341 u16 16) u80 80),Z2133,Z2133⟩,⟨(R u124 (R Z3099 u108 108) 124),(R (R (R Z7469 u16 16) u80 80) u108 108),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩,Z4350⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4434 u90 90) u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1070 93),(R (R Z5303 u56 56) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2197,Z6392,Z2197,Z2197⟩,⟨Z3317,Z7643,Z3317,Z3317⟩⟩,⟨⟨(R u1 Z195 1),Z4691,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1381 u28 28),(R (R (R Z5639 u56 56) u90 90) u120 120),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u45 Z2394 45),Z6658,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3572⟩,⟨⟨Z392,(R (R Z4885 u56 56) u120 120),Z392,Z392⟩,⟨Z1735,Z5978,Z1735,Z1735⟩,⟨(R u113 Z2556 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3818⟩,⟨⟨(R Z693 u16 16),(R Z5093 u102 102),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1936,(R (R Z6174 u16 16) u80 80),Z1936,Z1936⟩,⟨(R u103 Z2832 103),(R Z7387 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩,(R (R (R Z4108 u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4492 u91 91),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1143,(R (R (R Z5477 u56 56) u102 102) u120 120),Z1143,Z1143⟩,⟨Z2246,Z6444,Z2246,Z2246⟩,⟨Z3370,(R Z7749 u108 108),Z3370,Z3370⟩⟩,⟨⟨Z270,(R (R (R Z4747 u56 56) u76 76) u120 120),Z270,Z270⟩,⟨(R u93 Z1494 93),(R (R (R Z5694 u56 56) u91 91) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6771,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3633⟩,⟨⟨Z462,(R Z4952 u76 76),Z462,Z462⟩,⟨Z1789,Z6030,Z1789,Z1789⟩,⟨(R u113 Z2604 113),(R Z7106 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3868⟩,⟨⟨(R Z771 u80 80),(R Z5137 u91 91),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u103 Z2019 103),Z6260,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u62 Z2963 62),(R (R Z7426 u16 16) u80 80),(R u62 Z2963 62),(R u62 Z2963 62)⟩,Z4187⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4538 u56 56) u96 96) u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1172,Z5544,Z1172,Z1172⟩,⟨(R u109 Z2314 109),Z6546,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3455⟩,⟨⟨Z321,(R Z4800 u90 90),Z321,Z321⟩,⟨(R u93 Z1534 93),(R (R (R Z5743 u56 56) u96 96) u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2505 49),Z6801,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3716⟩,⟨⟨Z512,(R (R (R Z4982 u76 76) u90 90) u102 102),Z512,Z512⟩,⟨Z1827,(R Z6076 u108 108),Z1827,Z1827⟩,⟨(R u124 Z2668 124),(R (R Z7196 u16 16) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3978⟩,⟨⟨(R u84 Z921 84),(R (R Z5189 u56 56) u120 120),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u103 Z2061 103),(R (R Z6314 u16 16) u80 80),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u124 Z3031 124),(R (R Z7453 u16 16) u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩,(R (R Z4240 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4602 u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1224 u20 20) u56 56),(R (R Z5597 u90 90) u91 91),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R u45 Z2331 45),Z6590,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3500⟩,⟨⟨Z357,(R (R (R Z4834 u56 56) u90 90) u120 120),Z357,Z357⟩,⟨(R (R Z1627 u16 16) u28 28),(R (R Z5839 u56 56) u120 120),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨Z2522,(R Z6866 u108 108),Z2522,Z2522⟩,Z3767⟩,⟨⟨Z574,(R (R (R Z5017 u56 56) u76 76) u120 120),Z574,Z574⟩,⟨Z1850,Z6122,Z1850,Z1850⟩,⟨(R Z2757 u56 56),(R (R Z7294 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩,(R Z4062 u76 76)⟩,⟨⟨(R u84 Z1021 84),(R Z5257 u91 91),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z2152,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2152,Z2152⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩,(R (R Z4356 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4382,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u92 (R u84 Z1029 84) 92),(R Z5268 u102 102),(R u92 (R u84 Z1029 84) 92),(R u92 (R u84 Z1029 84) 92)⟩,⟨Z2170,Z6362,Z2170,Z2170⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R (R Z7482 u16 16) u64 64) u80 80),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z164 u20 20),Z4656,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1251 u96 96) u120 120),(R (R (R (R Z5604 u56 56) u90 90) u96 96) u120 120),(R (R Z1251 u96 96) u120 120),(R (R Z1251 u96 96) u120 120)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6614,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3528⟩,⟨⟨Z366,(R (R Z4850 u96 96) u102 102),Z366,Z366⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R Z5859 u56 56) u120 120),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2527 49),Z6875,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3793⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z5041 u76 76),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1860,Z6138,Z1860,Z1860⟩,⟨(R (R Z2785 u102 102) u126 126),(R (R Z7303 u16 16) u80 80),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩,(R (R Z4079 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4454 u56 56) u90 90) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1107,(R (R Z5432 u90 90) u96 96),Z1107,Z1107⟩,⟨Z2230,Z6410,Z2230,Z2230⟩,⟨Z3324,Z7655,Z3324,Z3324⟩⟩,⟨⟨(R u65 Z232 65),Z4706,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1473 29),(R (R (R Z5654 u91 91) u96 96) u102 102),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2411 109),Z6692,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3593⟩,⟨⟨(R Z403 u80 80),(R Z4907 u76 76),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1754,Z5996,Z1754,Z1754⟩,⟨(R u49 Z2576 49),(R (R Z7038 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3825⟩,⟨⟨(R Z718 u80 80),(R (R Z5115 u90 90) u91 91),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1946,Z6200,Z1946,Z1946⟩,⟨(R Z2916 u61 61),(R (R Z7409 u16 16) u80 80),(R Z2916 u61 61),(R Z2916 u61 61)⟩,(R Z4138 u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4512 u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1148,(R (R Z5505 u56 56) u120 120),Z1148,Z1148⟩,⟨Z2257,(R Z6468 u108 108),Z2257,Z2257⟩,⟨Z3395,(R Z7776 u108 108),Z3395,Z3395⟩⟩,⟨⟨Z287,Z4761,Z287,Z287⟩,⟨Z1500,(R (R Z5708 u96 96) u102 102),Z1500,Z1500⟩,⟨(R Z2482 u108 108),(R (R Z6781 u16 16) u80 80),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3644⟩,⟨⟨Z475,(R (R (R Z4962 u56 56) u76 76) u120 120),Z475,Z475⟩,⟨(R u103 Z1809 103),Z6046,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2615 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3877⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5150,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u103 Z2025 103),(R Z6292 u64 64),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u124 Z2986 124),(R (R Z7431 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩,(R Z4206 u91 91)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4552 u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1195,(R Z5558 u102 102),Z1195,Z1195⟩,⟨(R u109 Z2319 109),Z6558,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3463⟩,⟨⟨Z340,Z4806,Z340,Z340⟩,⟨(R u29 Z1556 29),(R Z5760 u102 102),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2510 113),(R Z6847 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3735⟩,⟨⟨Z531,(R (R Z4997 u76 76) u91 91),Z531,Z531⟩,⟨Z1832,Z6088,Z1832,Z1832⟩,⟨(R Z2705 u61 61),(R (R (R Z7201 u16 16) u64 64) u80 80),(R Z2705 u61 61),(R Z2705 u61 61)⟩,Z3994⟩,⟨⟨Z954,(R Z5222 u90 90),Z954,Z954⟩,⟨(R u45 Z2084 45),(R (R (R Z6324 u16 16) u80 80) u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3083 124),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩,(R Z4318 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4402,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u92 (R u84 Z1033 84) 92),(R Z5279 u102 102),(R u92 (R u84 Z1033 84) 92),(R u92 (R u84 Z1033 84) 92)⟩,⟨Z2182,(R Z6376 u108 108),Z2182,Z2182⟩,⟨Z3255,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3255,Z3255⟩⟩,⟨⟨(R u84 Z173 84),Z4671,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R (R Z1304 u90 90) u91 91),(R (R Z5618 u90 90) u102 102),(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,⟨(R u109 Z2359 109),(R Z6632 u108 108),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3540⟩,⟨⟨(R Z379 u16 16),(R Z4859 u102 102),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5958,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2531 49),(R (R Z6917 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3799⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R (R Z5053 u56 56) u76 76) u120 120),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R Z1868 u108 108),Z6150,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2805,(R Z7361 u64 64),Z2805,Z2805⟩,(R (R Z4088 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4470 u91 91) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1114,(R (R (R Z5450 u56 56) u91 91) u120 120),Z1114,Z1114⟩,⟨(R Z2237 u108 108),(R Z6422 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3337,Z7673,Z3337,Z3337⟩⟩,⟨⟨Z256,(R Z4733 u76 76),Z256,Z256⟩,⟨(R u93 Z1484 93),(R (R Z5662 u91 91) u96 96),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2421 109),(R (R Z6733 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3614⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4917 u56 56) u76 76) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1761 u102 102),Z6006,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2586 49),(R (R Z7074 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3847⟩,⟨⟨Z722,(R (R (R Z5123 u56 56) u90 90) u120 120),Z722,Z722⟩,⟨(R u103 Z2007 103),Z6218,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u113 Z2934 113),(R (R Z7415 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4152⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4526 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1155,(R Z5527 u91 91),Z1155,Z1155⟩,⟨(R u45 Z2301 45),Z6482,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3427,(R Z7798 u108 108),Z3427,Z3427⟩⟩,⟨⟨(R Z296 u102 102),(R Z4772 u91 91),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z5718 u96 96) u102 102),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R (R Z6786 u16 16) u80 80) u108 108),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3651⟩,⟨⟨Z503,(R (R Z4968 u76 76) u96 96),Z503,Z503⟩,⟨Z1820,Z6054,Z1820,Z1820⟩,⟨Z2628,(R (R Z7188 u16 16) u80 80),Z2628,Z2628⟩,Z3881⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5161 u56 56) u102 102) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u103 Z2029 103),(R (R Z6300 u16 16) u80 80),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z3015,(R (R Z7445 u16 16) u80 80),Z3015,Z3015⟩,(R Z4220 u102 102)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4568,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1199,(R (R Z5577 u56 56) u120 120),Z1199,Z1199⟩,⟨(R u109 Z2323 109),Z6572,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3488⟩,⟨⟨(R u103 Z344 103),Z4816,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u29 Z1566 29),(R (R Z5779 u56 56) u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2514 113),Z6851,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3759⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R (R Z5005 u76 76) u96 96),(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨Z1836,Z6102,Z1836,Z1836⟩,⟨Z2731,(R Z7258 u108 108),Z2731,Z2731⟩,(R Z4016 u102 102)⟩,⟨⟨(R u84 Z968 84),(R (R Z5236 u90 90) u96 96),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u109 Z2116 109),(R (R Z6334 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 (R u92 Z3091 92) 124),(R (R Z7466 u16 16) u80 80),(R u124 (R u92 Z3091 92) 124),(R u124 (R u92 Z3091 92) 124)⟩,Z4332⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4426 u90 90) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u29 Z1044 29),Z5297,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z2186 u108 108),Z6386,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3263,(R Z7577 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R u84 Z186 84),(R (R Z4679 u56 56) u120 120),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1328 u28 28),(R (R Z5624 u90 90) u102 102),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u45 Z2383 45),(R (R Z6650 u64 64) u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3550⟩,⟨⟨Z385,Z4867,Z385,Z385⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5972 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2553 113),(R (R (R Z6939 u16 16) u80 80) u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3811⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5069 u56 56) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u45 Z1880 45),Z6160,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u103 Z2829 103),(R Z7380 u108 108),(R u103 Z2829 103),(R u103 Z2829 103)⟩,(R Z4103 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4486 u91 91),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1137,(R Z5464 u102 102),Z1137,Z1137⟩,⟨Z2241,Z6434,Z2241,Z2241⟩,⟨Z3357,Z7743,Z3357,Z3357⟩⟩,⟨⟨Z265,(R (R Z4740 u76 76) u96 96),Z265,Z265⟩,⟨(R u93 Z1490 93),(R (R (R (R Z5676 u56 56) u91 91) u102 102) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2435,Z6759,Z2435,Z2435⟩,Z3618⟩,⟨⟨(R u65 Z452 65),(R Z4930 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1786 u39 39),Z6016,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2590 49),(R (R Z7080 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3855⟩,⟨⟨(R Z747 u16 16),(R Z5132 u91 91),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u103 Z2013 103),Z6246,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u62 Z2952 62),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩,(R (R Z4174 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4532 u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1161,(R (R (R Z5538 u56 56) u96 96) u120 120),Z1161,Z1161⟩,⟨(R u45 Z2306 45),Z6538,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3451,Z7833,Z3451,Z3451⟩⟩,⟨⟨Z300,(R (R Z4780 u56 56) u120 120),Z300,Z300⟩,⟨(R u29 Z1508 29),(R (R (R Z5734 u56 56) u96 96) u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2493 49),(R (R Z6791 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3689⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4978 u76 76),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1824,Z6068,Z1824,Z1824⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R Z7193 u16 16) u80 80),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩,Z3886⟩,⟨⟨Z883,Z5182,Z883,Z883⟩,⟨Z2045,(R (R Z6310 u16 16) u80 80),Z2045,Z2045⟩,⟨(R Z3023 u60 60),(R (R Z7450 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩,Z4234⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4593 u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1204,(R (R (R Z5589 u90 90) u91 91) u102 102),Z1204,Z1204⟩,⟨(R u109 Z2328 109),Z6582,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3495⟩,⟨⟨Z353,Z4825,Z353,Z353⟩,⟨(R u93 Z1593 93),(R (R (R Z5803 u56 56) u102 102) u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2518 113),(R Z6863 u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3763⟩,⟨⟨(R (R Z563 u76 76) u91 91),(R (R Z5011 u76 76) u96 96),(R (R Z563 u76 76) u91 91),(R (R Z563 u76 76) u91 91)⟩,⟨Z1845,Z6114,Z1845,Z1845⟩,⟨(R u62 Z2751 62),(R (R Z7277 u64 64) u108 108),(R u62 Z2751 62),(R u62 Z2751 62)⟩,Z4046⟩,⟨⟨(R u84 Z1018 84),(R (R Z5249 u91 91) u102 102),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z2136,(R (R Z6342 u16 16) u80 80),Z2136,Z2136⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R (R Z7470 u16 16) u80 80) u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩,Z4352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4442 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1082 93),Z5306,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2198,Z6394,Z2198,Z2198⟩,⟨Z3318,(R Z7645 u108 108),Z3318,Z3318⟩⟩,⟨⟨Z218,(R (R Z4693 u56 56) u120 120),Z218,Z218⟩,⟨(R Z1382 u28 28),(R Z5642 u90 90),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u45 Z2395 45),Z6662,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3574⟩,⟨⟨Z395,Z4888,Z395,Z395⟩,⟨Z1736,Z5982,Z1736,Z1736⟩,⟨(R u113 Z2557 113),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3820⟩,⟨⟨(R Z694 u16 16),Z5096,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1937,Z6178,Z1937,Z1937⟩,⟨(R u103 Z2833 103),(R (R Z7399 u16 16) u80 80),(R u103 Z2833 103),(R u103 Z2833 103)⟩,(R Z4120 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4494 u91 91),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1144,(R (R Z5490 u56 56) u120 120),Z1144,Z1144⟩,⟨Z2249,Z6454,Z2249,Z2249⟩,⟨Z3373,(R (R Z7753 u64 64) u108 108),Z3373,Z3373⟩⟩,⟨⟨Z275,(R Z4750 u76 76),Z275,Z275⟩,⟨(R u93 Z1496 93),(R Z5697 u91 91),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6774,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3635⟩,⟨⟨Z466,(R (R Z4954 u76 76) u91 91),Z466,Z466⟩,⟨(R u103 Z1796 103),Z6034,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2605 113),(R Z7111 u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3873⟩,⟨⟨(R Z772 u80 80),(R (R Z5139 u96 96) u102 102),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u103 Z2020 103),(R Z6266 u108 108),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u62 Z2964 62),(R (R (R Z7427 u16 16) u80 80) u108 108),(R u62 Z2964 62),(R u62 Z2964 62)⟩,Z4188⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z4539 u56 56) u96 96) u120 120),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1180,(R (R Z5547 u56 56) u120 120),Z1180,Z1180⟩,⟨(R u109 Z2315 109),Z6550,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3456⟩,⟨⟨(R Z323 u39 39),(R Z4801 u91 91),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R (R (R Z1552 u90 90) u96 96) u126 126),(R Z5746 u96 96),(R (R (R Z1552 u90 90) u96 96) u126 126),(R (R (R Z1552 u90 90) u96 96) u126 126)⟩,⟨(R u113 Z2506 113),Z6840,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3719⟩,⟨⟨Z518,(R (R (R (R Z4987 u56 56) u76 76) u90 90) u120 120),Z518,Z518⟩,⟨Z1828,Z6078,Z1828,Z1828⟩,⟨(R u124 (R u84 Z2669 84) 124),(R (R Z7197 u16 16) u80 80),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩,Z3980⟩,⟨⟨(R u84 Z922 84),(R Z5210 u91 91),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u103 Z2063 103),(R (R Z6316 u16 16) u80 80),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u124 Z3033 124),(R (R (R Z7454 u16 16) u80 80) u108 108),(R u124 Z3033 124),(R u124 Z3033 124)⟩,Z4251⟩⟩,⟨⟨⟨Z141,(R (R (R Z4606 u56 56) u102 102) u120 120),Z141,Z141⟩,⟨(R u84 Z1228 84),(R (R Z5598 u90 90) u96 96),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6596,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3501⟩,⟨⟨Z359,(R (R Z4838 u91 91) u96 96),Z359,Z359⟩,⟨(R (R Z1628 u28 28) u64 64),Z5842,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u49 Z2523 49),(R Z6867 u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3769⟩,⟨⟨Z580,(R (R Z5024 u76 76) u102 102),Z580,Z580⟩,⟨Z1851,Z6130,Z1851,Z1851⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R Z7295 u16 16) u80 80),(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩,(R (R Z4070 u76 76) u90 90)⟩,⟨⟨(R u92 (R u84 Z1023 84) 92),(R (R Z5259 u96 96) u102 102),(R u92 (R u84 Z1023 84) 92),(R u92 (R u84 Z1023 84) 92)⟩,⟨Z2153,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2153,Z2153⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R Z7476 u16 16) u80 80),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩,(R Z4369 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24573 ok24573)
